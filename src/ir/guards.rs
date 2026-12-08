//! Recognize a sequence of predicates with common true and false successors.
//! Operand preparation can move into a short-circuit expression only if its
//! temporary writes cannot be observed after either edge.
pub(super) mod bindings;
pub(super) mod loop_break;
mod operands;

use super::frames::{AnalyzeFrameFrontier, AnalyzeInitializerFrame, AnalyzeStoreRun};
use super::lowering::{LowerOperandRegion, RegionInput};
use super::{binary, negate, Constant, Expr, Lift, OptimizationLevel, Stmt};
use crate::bytecode::{Arity, Comparison, Exit, Operand, Operation, RegisterValue, Store, Test};
use crate::pass::{Analyze, Transform};
use crate::registers::{range, slot, Registers};
use crate::structure::short_circuit::{GuardReducer, ShortCircuit, MAX_GUARD_TERMS};

pub(super) const MAX_GUARD_SETUP: usize = 32;

struct AnalyzeTestedAssignment;

impl Analyze<(&Lift<'_>, usize)> for AnalyzeTestedAssignment {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, test): (&Lift<'_>, usize)) -> Self::Facts {
    let tested = lift.graph.at(test)?.flow.reads;
    if let Some(field) = field_loaded_before_nil(lift, test, tested) {
      return Some(field);
    }
    let mut inputs = tested;
    let mut setup_end = test;
    if let (Some(join), Some(first_tested)) =
      (lift.plain_jump_target(test + 1), tested.iter().next())
    {
      // The later term can read an assignment made before a chain of
      // direct tests on lower locals. Those tests share its skip target.
      for _ in 0..8 {
        let Some(earlier) = setup_end.checked_sub(2) else {
          break;
        };
        let Some(step) = lift.graph.at(earlier) else {
          break;
        };
        if !matches!(lift.ins(earlier), Some((23..=26, ..)))
          || step.flow.reads & !Registers::below(first_tested) != Registers::EMPTY
          || lift.plain_jump_target(earlier + 1) != Some(join)
        {
          break;
        }
        setup_end = earlier;
      }
    }
    for pc in (setup_end.saturating_sub(MAX_GUARD_SETUP)..setup_end).rev() {
      let instruction = lift.graph.lift(pc).ok()?;
      let Operation::Load { destination, value } = instruction.operation else {
        break;
      };
      if instruction.exit != Exit::Next || !inputs.contains(destination) {
        break;
      }
      if tested.contains(destination) {
        let producer = match value {
          RegisterValue::Copy(source) if destination < source => {
            call_producing_guard_result(lift, pc, source)
          }
          RegisterValue::Field { table, key }
            if destination < table
              && !matches!(key, Operand::Register(key) if key > destination) =>
          {
            // The call's receiver is temporary. The lookup writes
            // directly to the lower local tested by the condition.
            pc.checked_sub(1).filter(|&call| {
              lift.graph.lift(call).is_ok_and(|instruction| {
                instruction.end == pc
                  && matches!(instruction.operation,
                    Operation::Call { callee, results: Arity::Fixed(1), .. } if callee == table)
              })
            })
          }
          RegisterValue::Field {
            table,
            key: Operand::Register(key),
          } if destination < key && key < table => pc.checked_sub(1).filter(|&lookup| {
            // The lookup writes straight into the tested local while
            // borrowing the next slot for its captured receiver.
            matches!(lift.ins(lookup), Some((4, into, ..)) if into == table)
          }),
          RegisterValue::Arithmetic { .. }
            if lift.local_arithmetic_reassignment(pc) == Some(destination) =>
          {
            pc.checked_sub(1)
          }
          _ => None,
        };
        // A join at the test can read the same local on either path.
        // Only the contiguous result writes need a single entry.
        if producer.is_some_and(|start| !lift.has_external_entry(start, test)) {
          return Some(destination);
        }
      }
      // The other comparison operand can be prepared after the assignment.
      // Trace those loads backward without crossing unrelated work.
      inputs = (inputs & !slot(destination)) | lift.graph.at(pc)?.flow.reads;
    }
    None
  }
}

fn field_loaded_before_nil(lift: &Lift<'_>, test: usize, tested: Registers) -> Option<usize> {
  let load = test.checked_sub(2)?;
  let (6, field, receiver, key, _) = lift.ins(load)? else {
    return None;
  };
  let (3, first, last, ..) = lift.ins(load + 1)? else {
    return None;
  };
  // The clear opens a binding above the field. Keep the field local
  // through the comparison so the two initializers stay in order.
  (first == field + 1
    && first == last
    && receiver < field
    && (key < field || key >= 256)
    && tested.contains(field)
    && tested & !Registers::below(first) == Registers::EMPTY
    && lift.plain_jump_target(test + 1).is_some()
    && !lift.has_external_entry(load, test + 1))
  .then_some(field)
}

fn call_producing_guard_result(lift: &Lift<'_>, copy: usize, base: usize) -> Option<usize> {
  // The low temporary is the first result. Lua stores the higher results
  // into their targets in reverse order before copying the first one.
  for (offset, pc) in (0..copy).rev().enumerate() {
    let instruction = lift.graph.lift(pc).ok()?;
    let source = base + offset + 1;
    let stores_next = match instruction.operation {
      Operation::Call {
        callee,
        results: Arity::Fixed(count),
        ..
      } => return (callee == base && count == offset + 1).then_some(pc),
      Operation::Load {
        destination,
        value: RegisterValue::Copy(value),
      } => destination < base && value == source,
      Operation::Store(Store::Field { table, key, value }) => {
        table < base
          && !matches!(key, Operand::Register(key) if key >= base)
          && value == Operand::Register(source)
      }
      Operation::Store(
        Store::Upvalue { source: value, .. } | Store::Global { source: value, .. },
      ) => value == source,
      _ => false,
    };
    if instruction.exit != Exit::Next || !stores_next {
      break;
    }
  }
  None
}

impl Lift<'_> {
  // An elseif ladder is a sequence of sibling arms. The compiler ends each
  // successful arm with a jump to one continuation. Lift them at a common
  // nesting depth, even for an event handler with hundreds of clauses.
  pub(super) fn elseif_chain(
    &mut self,
    first: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<(usize, Stmt)> {
    let next_arm = |this: &Self, test| {
      let next = this.target(test + 1)?;
      if next <= test + 2 || next >= end || this.ins(next - 1)?.0 != 22 {
        return None;
      }
      Some((next, this.target(next - 1)?))
    };
    let (_, join) = next_arm(self, first)?;
    if join > end {
      return None;
    }
    let mut clauses = Vec::new();
    let mut start = first;
    while let Some(test) = self.next_guard_test(start, join) {
      let Some((next, exit)) = next_arm(self, test) else {
        break;
      };
      if next >= join || exit != join || self.crosses_loop_header(start, test + 2) {
        break;
      }
      let Some(cond) = (if test == start {
        self.branch_predicate(test)
      } else {
        self.guard_operand(start, test, depth)
      }) else {
        break;
      };
      let stop = next - 1;
      if let Some(cond) =
        loop_exit.and_then(|exit| self.elseif_break_condition(test, next, exit, depth, &cond))
      {
        clauses.push((cond, stop - 1, stop));
      } else {
        clauses.push((cond, test + 2, stop));
      }
      start = next;
    }
    if clauses.len() < 2 {
      return None;
    }
    let mut arms = Vec::with_capacity(clauses.len());
    for (cond, begin, stop) in clauses {
      arms.push((cond, self.region(begin, stop, depth + 1, loop_exit)?));
    }
    Some((
      join,
      Stmt::ElseIf(arms, self.else_region(start, join, depth + 1, loop_exit)?),
    ))
  }

  fn elseif_break_condition(
    &mut self,
    test: usize,
    next_arm: usize,
    exit: usize,
    depth: usize,
    first_condition: &Expr,
  ) -> Option<Expr> {
    let break_jump = next_arm.checked_sub(2)?;
    if self.optimization != OptimizationLevel::Roundtrip
      || break_jump <= test + 2
      || self.plain_jump_target(break_jump) != Some(exit)
      || self.has_external_entry(test, break_jump + 1)
    {
      return None;
    }
    // Earlier true edges can go directly to the loop exit. The last
    // test keeps the explicit break and its false edge enters the next arm.
    let budget = self.graph_budget;
    let condition = self
      .join_guard_terms(
        test,
        break_jump,
        first_condition.clone(),
        |target| if target == exit { break_jump } else { target },
        next_arm,
        |lift, start, test| lift.guard_operand(start, test, depth),
      )
      .filter(|(last, _)| {
        last + 2 == break_jump && self.plain_jump_target(last + 1) == Some(next_arm)
      })
      .map(|(_, condition)| condition);
    if condition.is_none() {
      self.graph_budget = budget;
    }
    condition
  }

  pub(super) fn predicate(&self, pc: usize) -> Option<Expr> {
    self.predicate_with_base(pc, 0)
  }

  pub(super) fn branch_predicate(&self, pc: usize) -> Option<Expr> {
    let base = self
      .released_comparison_operand(pc)
      .or_else(|| self.released_field_comparison(pc).map(|(_, base)| base))
      .or_else(|| {
        self
          .fallback_updates_local(pc)
          .or_else(|| self.materialized_fallback_binding(pc, self.f.code.len()))
          .or_else(|| self.guard_updates_initialized_local(pc))
          .map(|slot| slot + 1)
          .or_else(|| self.branch_value_base(pc))
          .or_else(|| self.frame_after_control_flow(pc))
      });
    self.predicate_with_base(pc, base.unwrap_or(0))
  }

  fn released_field_comparison(&self, test: usize) -> Option<(usize, usize)> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let base = left.min(right);
    let start = test.checked_sub(3)?;
    let jump = self.plain_jump_target(test + 1)?;
    (left.max(right) == base + 1
      && self.all_captures & range(base, base + 2) != Registers::EMPTY
      && matches!(self.ins(start),Some((4 | 5,dst,..)) if dst == base)
      && matches!(self.ins(start+1),Some((6,dst,src,key,_))
        if dst == base && src == base && key >= 256)
      && matches!(self.ins(start+2),Some((4,dst,..)) if dst == base+1)
      && [test + 2, jump]
        .iter()
        .all(|&pc| matches!(self.ins(pc),Some((4 | 5,dst,..)) if dst == base))
      && self.dead_on_edges(test, range(base, base + 2)))
    .then_some((start, base))
  }

  fn released_comparison_operand(&self, test: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let result = left.max(right);
    let prior = test.checked_sub(1)?;
    let jump = self.plain_jump_target(test + 1)?;
    // Both successors use the highest comparison operand as a fresh slot.
    if result >= 256
      || left == right
      || jump <= test + 2
      || !matches!(self.ins(prior), Some((4, into, ..)) if into == result)
      || !matches!(self.ins(test + 2), Some((6, into, table, ..))
        if into == result && table < result)
      || !self.dead_on_edges(test, slot(result))
    {
      return None;
    }
    let end = self.f.code.len();
    self
      .assignment_reuse_base(jump, end, false)
      .or_else(|| self.prepared_value_base(jump, end))
      .filter(|&base| base == result)
  }

  pub(super) fn guard_updates_initialized_local(&self, test: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (26, local, _, 1, _) = self.ins(test)? else {
      return None;
    };
    let start = test.checked_sub(1)?;
    let join = self.plain_jump_target(test + 1)?;
    let literal = matches!(self.ins(start), Some((1, into, ..)) if into == local)
      && join == test + 3
      && matches!(self.ins(test + 2), Some((1, into, ..)) if into == local);
    let closure = matches!(self.ins(start), Some((0, into, from, ..))
      if into == local && from < local)
      && self.graph.lift(test + 2).is_ok_and(|fallback| {
        matches!(fallback.operation, Operation::Closure { target, .. } if target == local)
          && fallback.end == join
          && self.graph.captures_in(fallback.pc..fallback.end) & !Registers::below(local)
            == Registers::EMPTY
      });
    // The next expression allocates above the slot initialized before
    // the test. Keep the fallback as a write to that local.
    ((literal || closure)
      && self.prepared_value_base(join, self.f.code.len()) == Some(local + 1)
      && !self.has_external_entry(start, join))
    .then_some(local)
  }

  fn fallback_updates_local(&self, test: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (26, dest, ..) = self.ins(test)? else {
      return None;
    };
    if self.ins(test + 1)?.0 != 22 {
      return None;
    }
    let start = test + 2;
    let last = self.target(test + 1)?.checked_sub(1)?;
    if last <= start || last - start >= MAX_GUARD_SETUP {
      return None;
    }
    let inputs = self.write_inputs_above(last, dest);
    if inputs == Registers::EMPTY {
      return None;
    }
    // The fallback prepares operands above the tested slot, then writes
    // the result back into that slot while the old value is still a local.
    let mut prepared = Registers::EMPTY;
    for pc in start..last {
      let result = self.graph.value_destination(pc)?;
      if result <= dest {
        return None;
      }
      prepared |= slot(result);
    }
    (inputs & prepared != Registers::EMPTY).then_some(dest)
  }

  fn frame_after_control_flow(&self, test: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let instruction = self.graph.lift(test).ok()?;
    if !matches!(instruction.operation, Operation::Test(_)) {
      return None;
    }
    let tested = self.graph.at(test)?.flow.reads;
    let lowest = tested.iter().next()?;
    let highest = tested.iter().last()?;
    let (taken, skipped) = instruction.exit.branch()?;
    let target = self.graph.lift(taken).ok()?;
    let dest = target.exit.jump()?;
    if !matches!(target.operation, Operation::Jump) || dest < skipped {
      return None;
    }
    // An allocation inside the fallthrough arm can prove that a tested
    // slot is a local even if the other edge leaves its scope.
    let arm = AnalyzeFrameFrontier {
      reserved: lowest,
      end: dest,
    };
    arm.analyze((self, &[skipped])).or_else(|| {
      (AnalyzeFrameFrontier {
        reserved: highest,
        end: self.f.code.len(),
      })
      .analyze((self, &[skipped, dest]))
    })
  }

  // Expressions prepared for a call, return or store use free slots. If
  // the fallthrough starts above a tested register, it can still be a local.
  pub(super) fn branch_value_base(&self, mut test: usize) -> Option<usize> {
    for _ in 0..8 {
      let start = test + 2;
      let jump = self.target(test + 1)?;
      // An empty arm leaves the next expression as evidence of the free slots.
      if jump == start && self.optimization == OptimizationLevel::Roundtrip {
        return self
          .prepared_value_base(start, self.f.code.len())
          .or_else(|| self.continuing_base_after_stores(test, start));
      }
      // A comparison of existing operands leaves the tested call slot intact.
      if self.optimization == OptimizationLevel::Roundtrip
        && start < jump
        && matches!((self.ins(test), test.checked_sub(1).and_then(|pc| self.ins(pc)), self.ins(start)),
          (Some((26, tested, ..)), Some((28, result, _, 2, _)), Some((23..=25, _, left, right, _)))
            if tested == result && (left < tested || left >= 256) && (right < tested || right >= 256))
        && matches!(self.ins(start + 1), Some((22, ..)))
        && self.target(start + 1) == Some(jump)
      {
        test = start;
        continue;
      }
      let returns_existing_value = matches!(self.ins(start), Some((30, _, count, ..))
        if count == 1 || count > 1 && self.optimization == OptimizationLevel::Roundtrip);
      if jump != start + 1 || !returns_existing_value {
        return self
          .prepared_value_base(start, jump)
          .or_else(|| AnalyzeInitializerFrame { end: jump }.analyze((self, start)))
          .or_else(|| self.reassigned_guard_base(test, start, jump))
          .or_else(|| self.disjunction_value_base(test, start, jump))
          .or_else(|| self.arithmetic_local_before_join_binding(test, jump))
          .or_else(|| self.comparison_base_before_flag(test, start, jump))
          .or_else(|| self.comparison_base_before_choice(test, start, jump))
          .or_else(|| self.comparison_base_before_loop_break(test, start, jump))
          .or_else(|| self.call_base_before_join(test, start, jump))
          .or_else(|| self.comparison_base_after_update(test, start, jump))
          .or_else(|| self.comparison_base_after_reset(test, start, jump))
          .or_else(|| self.branch_base_after_writes(test, start, jump))
          .or_else(|| self.branch_base_after_nested_tests(test, start, jump))
          .or_else(|| self.branch_base_before_field_local(start, jump))
          .or_else(|| self.boolean_choice_base(test, start, jump));
      }

      // A direct return can use values already in registers. Look for the
      // first new allocation on the continuing path.
      match self.ins(jump)? {
        (3, base, ..) => return Some(base),
        (23..=26, ..)
          if self.optimization == OptimizationLevel::Roundtrip
            && matches!(self.ins(jump + 1), Some((22, ..))) =>
        {
          test = jump;
        }
        _ => {
          let end = self.f.code.len();
          return self
            .prepared_value_base(jump, end)
            .or_else(|| AnalyzeInitializerFrame { end }.analyze((self, jump)))
            .or_else(|| self.continuing_base_after_stores(test, jump))
            .or_else(|| self.field_local_before_call(jump));
        }
      }
    }
    None
  }

  fn branch_base_before_field_local(&self, start: usize, end: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    // A separate allocation above a field local reveals the slots
    // occupied when entering the arm.
    match self.ins(start)? {
      (6, base, receiver, key, _) if receiver < base && key >= 256 && start + 1 < end => {
        (self.prepared_value_base(start + 1, end) == Some(base + 1)).then_some(base)
      }
      (4 | 5, base, ..) if start + 2 < end => {
        (matches!(self.ins(start + 1), Some((6, dst, receiver, key, _))
          if dst == base && receiver == base && key >= 256)
          && matches!(self.ins(start + 2), Some((10, table, ..)) if table == base + 1))
        .then_some(base)
      }
      _ => None,
    }
  }

  fn field_local_before_call(&self, start: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (4 | 5, base, ..) = self.ins(start)? else {
      return None;
    };
    // The continuing path loads a field before making a call prepared
    // above it. The field's slot identifies the active locals even when
    // the call reads a different local below the field.
    (matches!(self.ins(start + 1), Some((6, dst, receiver, key, _))
      if dst == base && receiver == base && key >= 256)
      && matches!(self.ins(start + 2), Some((4 | 5, dst, ..)) if dst == base + 1)
      && matches!(self.ins(start + 3), Some((0, dst, arg, ..)) if dst == base + 2 && arg <= base)
      && matches!(self.ins(start + 4), Some((28, dst, 2, 2, _)) if dst == base + 1))
    .then_some(base)
  }

  pub(super) fn inline_guard_before_capture(
    &mut self,
    test: usize,
    start: usize,
    depth: usize,
    body: &mut Vec<Stmt>,
    condition: &mut Expr,
  ) -> Option<()> {
    if let Some((begin, _)) = self.released_field_comparison(test) {
      if begin >= start && body.len() >= 3 && !self.enters_span_after_start(begin, test) {
        let budget = self.graph_budget;
        if let Some((folded, written)) = self.inline_operand(begin, test, condition.clone(), depth)
        {
          if self.dead_on_edges(test, written) {
            *condition = folded;
            body.truncate(body.len() - 3);
            return Some(());
          }
        }
        self.graph_budget = budget;
      }
    }
    if self
      .inline_return_guard_pair(test, start, depth, body, condition)
      .is_some()
    {
      return Some(());
    }
    if self.released_comparison_operand(test).is_some() {
      let prior = test.checked_sub(1)?;
      if prior >= start && !body.is_empty() && !self.has_external_entry(prior, test + 1) {
        let budget = self.graph_budget;
        if let Some((value, written)) = self.inline_operand(prior, test, condition.clone(), depth) {
          if self.dead_on_edges(test, written) {
            *condition = value;
            body.pop();
            return Some(());
          }
        }
        self.graph_budget = budget;
      }
    }
    let prev = test.checked_sub(1)?;
    let (op, result, input, count, _) = self.ins(prev)?;
    let first = test + 2;
    let jump = self.target(test + 1)?;
    let stores = AnalyzeStoreRun { end: jump }.analyze((self, first));
    let prepares_closure = self.optimization == OptimizationLevel::Roundtrip
      && op == 28
      && count == 2
      && stores.reads & !Registers::below(result) == Registers::EMPTY
      && matches!(self.ins(stores.next), Some((36, dst, ..)) if dst == result);
    let closure_store = self.optimization == OptimizationLevel::Roundtrip
      && op == 6
      && self.graph.lift(first).is_ok_and(|closure| {
        matches!(closure.operation, Operation::Closure { target, .. } if target == result)
          && closure.end + 1 == jump
          && matches!(self.ins(closure.end), Some((9, table, key, value, _))
            if table == input && key == count && value == result)
      });
    let reuses_slot = match self.ins(first)? {
      (11, base, ..) => base == result,
      (10, base, ..) => op == 6 && base == result,
      (6, dst, receiver, ..) if op == 28 && dst == result && receiver < result => {
        matches!(self.ins(first + 1), Some((23..=25, _, left, right, _)) if left == result || right == result)
          && matches!(self.ins(jump), Some((4..=6, into, ..)) if into == result)
      }
      (4..=6, dst, ..) if dst == result => {
        matches!(self.ins(first + 1), Some((11, base, receiver, ..))
          if base == result && receiver == result)
      }
      _ => prepares_closure || closure_store,
    };
    if !self.all_captures.contains(result) || !condition.reads().contains(result) {
      return None;
    }
    // A field test can also give up its slot to a table receiver or a
    // call in the next arm. Reuse the same operand frame check as for
    // assignments, then prove the old value is dead on both edges.
    if !reuses_slot
      && !(op == 6
        && self.optimization == OptimizationLevel::Roundtrip
        && self
          .assignment_reuse_base(first, jump, false)
          .or_else(|| self.prepared_value_base(first, jump))
          == Some(result))
    {
      return None;
    }
    let Some(Stmt::Set(to, values)) = body.last() else {
      return None;
    };
    let ([Expr::Reg(dst)], [value]) = (to.as_slice(), values.as_slice()) else {
      return None;
    };
    if *dst != result {
      return None;
    }
    let (begin, receiver, statements) = match (op, value) {
      (6, Expr::Field(..)) => (prev, Some(input), 1),
      (28, Expr::Call(..)) if prepares_closure && input > 0 => {
        let begin = prev.checked_sub(input)?;
        let simple_setup = (begin..prev).enumerate().all(|(offset, pc)| {
          matches!(self.ins(pc), Some((0 | 1 | 4..=6, dst, ..)) if dst == result + offset)
            || matches!(self.ins(pc), Some((2, dst, _, 0, _)) if dst == result + offset)
        });
        if !simple_setup {
          return None;
        }
        (begin, None, input + 1)
      }
      (28, Expr::Method(..)) => {
        if self.enters_span_after_start(prev, test) || !self.dead_on_edges(test, slot(result)) {
          return None;
        }
        let mut branch = Stmt::Return {
          base: None,
          values: vec![condition.clone()],
        };
        if !crate::simplify::substitute(&mut branch, result, value, self.captured_at(test)) {
          return None;
        }
        let Stmt::Return { mut values, .. } = branch else {
          unreachable!()
        };
        *condition = values.pop()?;
        body.pop();
        return Some(());
      }
      (28, Expr::Call(..)) if input == 2 && count == 2 => {
        let method = prev.checked_sub(1)?;
        let (11, base, object, ..) = self.ins(method)? else {
          return None;
        };
        if base != result {
          return None;
        }
        (method, Some(object), 3)
      }
      _ => return None,
    };
    let load = receiver == Some(result)
      && begin > start
      && matches!(self.ins(begin - 1), Some((4 | 5, dst, ..)) if dst == result);
    let begin = begin - usize::from(load);
    let statements = statements + usize::from(load);
    if begin < start || body.len() < statements || self.enters_span_after_start(begin, test) {
      return None;
    }
    // The guard's value is dead on both exits. A later closure can bind
    // that slot to a new local, independently of the guard's temporary.
    let (expression, written) = self.inline_operand(begin, test, condition.clone(), depth)?;
    let overwritten_at_recursive_join = closure_store
      && written == slot(result)
      && !self.captured_at(test).contains(result)
      && !self.live_at(first).contains(result)
      && matches!(self.ins(jump), Some((36, target, ..)) if target == result)
      // A self-capture refers to the closure written into the slot.
      && self.graph.captures_in(jump..jump + 1).contains(result);
    if !overwritten_at_recursive_join && !self.dead_on_edges(test, written) {
      return None;
    }
    *condition = expression;
    body.truncate(body.len() - statements);
    Some(())
  }

  fn inline_return_guard_pair(
    &mut self,
    test: usize,
    start: usize,
    depth: usize,
    body: &mut Vec<Stmt>,
    condition: &mut Expr,
  ) -> Option<()> {
    if self.optimization != OptimizationLevel::Roundtrip
      || !matches!(self.ins(test + 2), Some((30, _, 1, ..)))
    {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let base = left.min(right);
    let begin = test.checked_sub(4)?;
    if left.max(right) != base + 1
      || !self.all_captures.contains(base + 1)
      || begin < start
      || body.len() < 4
      || self.has_external_entry(begin, test + 1)
      || !(0..2).all(|offset| {
        let slot = base + offset;
        let pc = begin + offset * 2;
        matches!(self.ins(pc), Some((4 | 5, into, ..)) if into == slot)
          && matches!(self.ins(pc + 1), Some((6, into, table, key, _))
            if into == slot && table == slot && key >= 256)
      })
    {
      return None;
    }
    let budget = self.graph_budget;
    let folded = self.inline_operand(begin, test, condition.clone(), depth);
    let Some((expression, _)) = folded.filter(|(_, written)| self.dead_on_edges(test, *written))
    else {
      self.graph_budget = budget;
      return None;
    };
    *condition = expression;
    body.truncate(body.len() - 4);
    Some(())
  }

  pub(super) fn boolean_choice_base(
    &self,
    test: usize,
    start: usize,
    jump: usize,
  ) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (op, tested, left, right, _) = self.ins(test)?;
    // The test can jump to either boolean load. The selected expression
    // skips both loads to reach the consumer of their common result slot.
    let fallback = match self.ins(jump)? {
      (2, _, 1, 0, _) => jump.checked_sub(1)?,
      _ => jump,
    };
    if start >= fallback || self.ins(fallback - 1)?.0 != 22 {
      return None;
    }
    let join = self.target(fallback - 1)?;
    let result = match self.ins(join)? {
      (30, result, 2, _, _) if matches!(op, 23..=25) && left.min(right) < result => result,
      // A short-circuit field write can test existing operands below its value slots.
      (9, table, key, result, _)
        if table < result
          && (key < result || key >= 256)
          && (op == 26 && tested < result
            || matches!(op, 23..=25)
              && (left < result || left >= 256)
              && (right < result || right >= 256)) =>
      {
        result
      }
      _ => return None,
    };
    (join == fallback + 2
      && matches!(self.ins(fallback), Some((2, dest, 0, 1, _)) if dest == result)
      && matches!(self.ins(fallback + 1), Some((2, dest, 1, 0, _)) if dest == result)
      && (start..fallback - 1).all(|pc| self.graph.value_destination(pc).is_some()))
    .then_some(result)
  }

  fn reassigned_guard_base(&self, test: usize, start: usize, join: usize) -> Option<usize> {
    let (26, tested, ..) = self.ins(test)? else {
      return None;
    };
    let (28, result, _, 2, _) = self.ins(test.checked_sub(1)?)? else {
      return None;
    };
    if result != tested {
      return None;
    }
    let nested_test = self.next_guard_test(start, join)?;
    let then_start = nested_test + 2;
    let else_start = self.target(nested_test + 1)?;
    if else_start <= then_start || else_start >= join {
      return None;
    }
    let then_end = else_start - 1;
    if !matches!(self.ins(then_end), Some((22, ..))) || self.target(then_end)? != join {
      return None;
    }
    let base = tested + 1;
    let reassigns = |first, end| {
      self.prepared_value_base(first, end) == Some(base)
        && (first + 1..end.min(first + 24)).any(|pc| {
          matches!((self.ins(pc - 1), self.ins(pc)),
            (Some((28, call, _, 2, _)), Some((0, to, from, ..)))
              if to == tested && from == call && call >= base)
        })
    };
    // Both nested arms assign later call results into the tested local.
    (reassigns(then_start, then_end) && reassigns(else_start, join)).then_some(base)
  }

  fn disjunction_value_base(&self, test: usize, next_test: usize, arm: usize) -> Option<usize> {
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let (28, result, _, 2, _) = self.ins(test.checked_sub(1)?)? else {
      return None;
    };
    let (26, other, ..) = self.ins(next_test)? else {
      return None;
    };
    if (result != left && result != right)
      || other >= result
      || arm != next_test + 2
      || !matches!(self.ins(next_test + 1), Some((22, ..)))
    {
      return None;
    }
    // Both true edges enter the same arm. Its first expression uses the
    // free slots after the tests, even when the second test has no setup.
    self
      .prepared_value_base(arm, self.target(next_test + 1)?)
      .filter(|&base| base > result)
  }

  fn call_base_before_join(&self, test: usize, start: usize, join: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip || join != start + 1 {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let (28, result, _, 2, _) = self.ins(test.checked_sub(2)?)? else {
      return None;
    };
    let (6, field, source, key, _) = self.ins(test - 1)? else {
      return None;
    };
    if field != result + 1
      || source >= result
      || key < 256
      || !((left == result && right == field) || (left == field && right == result))
      || !matches!(self.ins(start), Some((1, into, ..)) if into < result)
    {
      return None;
    }
    // The clamp only updates an older binding. The next setup's first
    // slot shows whether the call result stayed below the comparison.
    let end = self.f.code.len();
    self
      .prepared_value_base(join, end)
      .or_else(|| {
        let next_test = self.next_guard_test(join, end)?;
        (matches!(self.ins(join), Some((6, into, ..)) if into == field)
          && self.graph.at(next_test)?.flow.reads.contains(field))
        .then_some(field)
      })
      .filter(|&base| base == field)
  }

  fn comparison_base_after_update(&self, test: usize, start: usize, end: usize) -> Option<usize> {
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let (6, tested, table, key, _) = self.ins(test.checked_sub(1)?)? else {
      return None;
    };
    if table >= tested || key < 256 {
      return None;
    }
    let other = match (left == tested, right == tested) {
      (true, false) => right,
      (false, true) => left,
      _ => return None,
    };
    let (op, dest, source, value, _) = self.ins(start)?;
    if dest >= tested {
      return None;
    }
    if op == 0
      && source < tested
      && other < tested
      && self.optimization == OptimizationLevel::Roundtrip
    {
      // A copy between lower locals leaves the tested field's slot occupied
      // if the next expression starts immediately above it.
      return self
        .prepared_value_base(start + 1, end)
        .filter(|&base| base == tested + 1);
    }
    if other < 256 {
      return None;
    }
    // Updating an older local uses no new slot. Look for the first prepared
    // expression, following the else edge if the update ends the first arm.
    let base = match op {
      12..=17 if source == dest && value >= 256 => self.prepared_value_base(start + 1, end),
      1 | 2
        if self.optimization == OptimizationLevel::Roundtrip
          && (op == 1 || value == 0)
          && start + 2 == end
          && self.ins(start + 1)?.0 == 22 =>
      {
        let join = self.target(start + 1)?;
        if end >= join {
          return None;
        }
        self
          .prepared_value_base(end, join)
          .or_else(|| self.branch_base_before_field_local(end, join))
      }
      _ => None,
    };
    base.filter(|&base| base == tested + 1)
  }

  fn comparison_base_before_choice(&self, test: usize, start: usize, end: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip || start + 3 >= end {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let choice = self.test_set_for_lift(start)?;
    let base = choice.copy.destination;
    if left.max(right) != base || left.min(right) + 1 != base || choice.copy.source >= base {
      return None;
    }
    // The choice reuses the comparison's upper operand. Its following
    // expression starts above that result, leaving the lower operand local.
    let join = start + 3;
    (choice.jump_on_truthy() == Some(true)
      && self.target(start + 1) == Some(join)
      && matches!(self.ins(start + 2), Some((1, dst, ..)) if dst == base)
      && self.prepared_value_base(join, end) == Some(base + 1))
    .then_some(base)
  }

  fn arithmetic_local_before_join_binding(&self, test: usize, join: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip || join <= test + 2 {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let (12..=17, result, ..) = self.ins(test.checked_sub(1)?)? else {
      return None;
    };
    if left != result && right != result {
      return None;
    }
    let (1, base, ..) = self.ins(join)? else {
      return None;
    };
    let (23..=25, _, left, right, _) = self.ins(join + 1)? else {
      return None;
    };
    // The join starts a new initializer. The next guard only reads
    // older operands and its first frame starts above that initializer.
    let lower = |operand| operand < base || operand >= 256;
    let arm_end = self.plain_jump_target(join + 2)?;
    (base == result + 1
      && lower(left)
      && lower(right)
      && self.prepared_value_base(join + 3, arm_end) == Some(base + 1))
    .then_some(base)
  }

  fn comparison_base_before_flag(&self, test: usize, start: usize, end: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let (2, flag, initial @ (0 | 1), 0, _) = self.ins(start)? else {
      return None;
    };
    if flag != left.max(right) + 1 {
      return None;
    }
    let lower = |operand| operand < flag || operand >= 256;
    let tests = start + 1;
    let update = (tests..end.min(tests + 16)).step_by(2).find(|&pc| {
      !matches!(self.ins(pc), Some((23..=25, _, left, right, _)) if lower(left) && lower(right))
    })?;
    // The inner comparisons either change the flag or skip its update.
    // The later test and allocation confirm the flag's original slot.
    (update > tests
      && matches!(self.ins(update), Some((2, dst, value, 0, _)) if dst == flag && value == 1 - initial)
      && matches!(self.ins(update + 1), Some((26, tested, ..)) if tested == flag)
      && self.plain_jump_target(update + 2) == Some(end)
      && (tests..update).step_by(2).all(|pc| {
        matches!(self.plain_jump_target(pc + 1), Some(target) if target == update || target == update + 1)
      })
      && self.prepared_value_base(update + 3, end) == Some(flag + 1))
    .then_some(flag)
  }

  fn comparison_base_before_loop_break(
    &self,
    test: usize,
    start: usize,
    join: usize,
  ) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip || start + 1 != join {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let tested = left.max(right);
    if !matches!(self.ins(test.checked_sub(1)?), Some((1, slot, ..)) if slot == tested)
      || !matches!(self.ins(test.checked_sub(3)?), Some((26, slot, ..)) if slot == tested)
      || self.plain_jump_target(test - 2) != Some(test)
    {
      return None;
    }
    let exit = self.plain_jump_target(start)?;
    let latch = exit.checked_sub(1)?;
    if join >= latch || !matches!(self.ins(latch), Some((31, ..))) {
      return None;
    }
    let (9, receiver, key, value, _) = self.ins(join)? else {
      return None;
    };
    let lower = |operand| operand < tested || operand >= 256;
    // The continuing edge stores only existing operands. Its next field
    // lookup starts above the fallback local used by the comparison.
    (receiver < tested
      && lower(key)
      && lower(value)
      && self.prepared_value_base(join + 1, latch) == Some(tested + 1))
    .then_some(tested + 1)
  }

  fn branch_base_after_writes(&self, test: usize, start: usize, end: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (26, tested, ..) = self.ins(test)? else {
      return None;
    };
    let (28, result, _, 2, _) = self.ins(test.checked_sub(1)?)? else {
      return None;
    };
    if result != tested {
      return None;
    }

    // A direct write below the call result can update an older local before
    // the branch needs expressions again. Look for their allocation base.
    let next = (start..end.min(start + 8)).find(|&pc| match self.ins(pc) {
      Some((1, dest, ..) | (2, dest, _, 0, _) | (3, _, dest, ..)) => dest >= tested,
      _ => true,
    })?;
    if next == start {
      return None;
    }
    self
      .prepared_value_base(next, end)
      .filter(|&base| base > tested)
  }

  fn continuing_base_after_stores(&self, test: usize, start: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (28, tested, _, 2, _) = self.ins(test.checked_sub(1)?)? else {
      return None;
    };
    let uses_result = match self.ins(test)? {
      (26, input, ..) => input == tested,
      (23..=25, _, left, right, _) => left == tested || right == tested,
      _ => false,
    };
    if !uses_result {
      return None;
    }

    // These writes use existing values. The first new allocation can show
    // that the successful guard keeps its result in a local.
    let ready = |operand| operand < tested || operand >= 256;
    let end = self.f.code.len();
    let next = (start..end.min(start + 8)).find(|&pc| match self.ins(pc) {
      Some((7 | 8, source, ..)) => source >= tested,
      Some((9, table, key, value, _)) => table >= tested || !ready(key) || !ready(value),
      _ => true,
    })?;
    if next == start {
      return None;
    }
    self
      .prepared_value_base(next, end)
      .filter(|&base| base == tested + 1)
  }

  fn comparison_base_after_reset(&self, test: usize, start: usize, join: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip || join != start + 1 {
      return None;
    }
    let (23..=25, _, left, right, _) = self.ins(test)? else {
      return None;
    };
    let (op, tested, _, skip, _) = self.ins(start)?;
    if !(op == 1 || op == 2 && skip == 0)
      || !((left == tested && right >= 256) || (right == tested && left >= 256))
      || !matches!(self.ins(test.checked_sub(1)?), Some((6, slot, ..) | (28, slot, _, 2, _)) if slot == tested)
    {
      return None;
    }
    // A clamp can overwrite the tested local. The first statement after
    // the join still allocates its operands above that local.
    self
      .prepared_value_base(join, self.f.code.len())
      .filter(|&base| base == tested + 1)
  }

  fn branch_base_after_nested_tests(
    &self,
    test: usize,
    mut start: usize,
    mut end: usize,
  ) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let result = match self.ins(test.checked_sub(1)?)? {
      (28, result, _, 2, _) | (4..=6, result, ..) => result,
      (1, result, ..) if self.field_choice_ends_before(test, result) => result,
      _ => return None,
    };
    let tests_result = match self.ins(test)? {
      (26, tested, ..) => tested == result,
      (23..=25, _, left, right, _) => left == result || right == result,
      _ => false,
    };
    if !tests_result {
      return None;
    }
    // These tests need no setup and leave the guard result untouched.
    let lower_operand = |operand| operand < result || operand >= 256;
    let direct_test = |pc| {
      self.ins(pc + 1).is_some_and(|(op, ..)| op == 22)
        && match self.ins(pc) {
          Some((26, input, ..)) => input < result,
          Some((23..=25, _, left, right, _)) => lower_operand(left) && lower_operand(right),
          _ => false,
        }
    };
    for _ in 0..8 {
      if !direct_test(start) {
        return None;
      }
      let jump = self.target(start + 1)?;
      start += 2;
      if jump <= start {
        return None;
      }
      // A true edge can skip other direct tests to enter the same arm.
      // All paths to that arm start above the original guard local.
      if jump < end
        && jump - start <= 16
        && (jump - start) % 2 == 0
        && (start..jump).step_by(2).all(|pc| {
          direct_test(pc)
            && matches!(self.target(pc + 1), Some(target) if target == jump || target == end)
        })
        && self.prepared_value_base(jump, end) == Some(result + 1)
      {
        return Some(result + 1);
      }
      if jump > end {
        // The inner false edge can skip an outer else arm. Only use
        // allocations before the outer then arm's jump to that join.
        let exit = end.checked_sub(1)?;
        if self.ins(exit)?.0 != 22 || self.target(exit)? != jump || exit <= start {
          return None;
        }
        end = exit;
      } else {
        end = jump;
      }
      if let Some(base) = self.prepared_value_base(start, end) {
        return (base == result + 1).then_some(base);
      }
    }
    None
  }

  fn field_choice_ends_before(&self, test: usize, result: usize) -> bool {
    let Some(start) = test.checked_sub(6) else {
      return false;
    };
    // A lower local and its field can both skip to a default load.
    // The comparison reads the same result slot on either path.
    matches!((self.ins(start), self.ins(start + 2), self.ins(start + 3)),
      (Some((26, source, _, 0, _)), Some((6, field, receiver, ..)), Some((26, held, _, 1, _)))
        if source < result && source == receiver && field == result && held == result)
      && self.plain_jump_target(start + 1) == Some(test - 1)
      && self.plain_jump_target(start + 4) == Some(test)
  }

  pub(super) fn prepared_value_base(&self, start: usize, end: usize) -> Option<usize> {
    self.prepared_base(start, end, false)
  }

  pub(super) fn prepared_assignment_base(&self, start: usize, end: usize) -> Option<usize> {
    self.prepared_base(start, end, true)
  }

  fn prepared_base(&self, start: usize, end: usize, staged_stores: bool) -> Option<usize> {
    let (first, base, last, ..) = self.ins(start)?;
    self.graph.value_destination(start)?;
    let roundtrip = self.optimization == OptimizationLevel::Roundtrip;
    let computes_value =
      matches!(first, 12..=21) && !self.graph.at(start)?.flow.reads.contains(base);
    let mut constructor_slots = Registers::EMPTY;
    let mut prepared = if staged_stores && first == 3 {
      range(base, last + 1)
    } else {
      Registers::EMPTY
    };
    let mut next_instruction = start + 1;
    for pc in start + 1..end.min(start + 32) {
      if pc < next_instruction {
        continue;
      }
      let (op, dest, count, other, _) = self.ins(pc)?;
      let call = matches!(first, 0 | 4..=6 | 11) && matches!(op, 28 | 29);
      let computed_return = op == 30 && count != 1;
      let store = matches!(op, 7..=9);
      // A comparison or indexed store can use two operands prepared after
      // the guard. Its first temporary still shows where the free slots start.
      let ready = |operand| operand < base || operand >= 256 || prepared.contains(operand);
      let uses_base = (count == base && ready(other)) || (other == base && ready(count));
      let nested_comparison = roundtrip && matches!(op, 23..=25) && uses_base;
      // A value loaded for a test, or arithmetic prepared for a comparison,
      // can start above the local used by an earlier guard.
      let loaded_value = matches!(first, 5 | 6) || roundtrip && first == 4;
      let tested = (loaded_value && op == 26 && dest == base
        || nested_comparison && (loaded_value || computes_value))
        && matches!(self.ins(pc + 1), Some((22, ..)));
      let indexed_store = roundtrip && op == 9 && dest < base && uses_base;
      // TESTSET can pass the prepared operand directly to a lower local.
      let copied_choice = roundtrip
        && matches!(first, 0 | 4..=6)
        && op == 27
        && count == base
        && dest < base
        && self.test_set_for_lift(pc).is_some()
        && self.dead_on_edges(pc, slot(base));
      if tested
        || indexed_store
        || copied_choice
        || dest == base && (call || computed_return || store)
      {
        return Some(base);
      }
      if staged_stores
        && (op == 9 && dest < base && ready(count) && ready(other)
          || matches!(op, 7 | 8) && prepared.contains(dest))
      {
        // A parallel assignment may write another result first.
        // Its last store still consumes the value at the start of the frame.
        continue;
      }
      if roundtrip && op == 28 && self.parallel_field_stores_use_base(pc, end, base, prepared) {
        return Some(base);
      }
      if roundtrip && op == 36 && dest > base && self.graph.captures_in(pc..pc + 1).contains(base) {
        // The prefix reserved a local below the closure's temporary slot.
        return Some(base);
      }
      if roundtrip && op == 36 && self.field_closure_finishes_frame(start, pc, end, base) {
        return Some(base);
      }
      // Stores into fresh table arguments are still part of the setup.
      if constructor_slots.contains(dest) && (op == 9 || op == 34 && count != 0 && other != 0) {
        continue;
      }
      if roundtrip && op == 36 && constructor_slots != Registers::EMPTY {
        let closure = self.graph.lift(pc).ok()?;
        let field = self.graph.lift(closure.end).ok()?;
        if matches!(field.operation, Operation::Store(Store::Field {
          table, value: Operand::Register(value), ..
        }) if constructor_slots.contains(table) && table < dest && value == dest)
        {
          // The closure and its capture descriptors produce a field value
          // within the same constructor argument frame.
          next_instruction = field.end;
          continue;
        }
      }
      // An operand can skip its default load when its current value or
      // a copied lower local is truthy. Both paths keep the frame base.
      let defaults_operand = op == 26 && prepared.contains(dest)
        || op == 27 && count < base && self.test_set_for_lift(pc).is_some();
      if roundtrip
        && defaults_operand
        && other == 1
        && dest > base
        && pc + 2 < end
        && matches!(self.ins(pc + 1), Some((22, ..)))
        && self.target(pc + 1) == Some(pc + 3)
        && matches!(self.ins(pc + 2),
          Some((1 | 4 | 5, fallback, ..) | (2, fallback, _, 0, _)) if fallback == dest)
      {
        next_instruction = pc + 2;
        continue;
      }
      if self
        .graph
        .value_destination(pc)
        .is_none_or(|slot| slot < base)
      {
        break;
      }
      if (op != 28 || other == 2) && (op != 37 || count == 2) {
        prepared |= if staged_stores && op == 3 {
          range(dest, count + 1)
        } else {
          slot(dest)
        };
      }
      // A lower destination can reuse the temporaries above it.
      constructor_slots &= Registers::below(dest);
      if op == 10 && dest > base {
        constructor_slots |= slot(dest);
      }
    }
    None
  }

  fn field_closure_finishes_frame(&self, start: usize, pc: usize, end: usize, base: usize) -> bool {
    let Ok(closure) = self.graph.lift(pc) else {
      return false;
    };
    let Operation::Closure { target, .. } = closure.operation else {
      return false;
    };
    if target != base + 1 || closure.end >= end {
      return false;
    }
    let Ok(store) = self.graph.lift(closure.end) else {
      return false;
    };
    let Operation::Store(Store::Field {
      table,
      key,
      value: Operand::Register(value),
    }) = store.operation
    else {
      return false;
    };
    // The key (or receiver) and then the closure occupy an ordered
    // two-slot frame. Capture descriptors belong to the closure itself.
    let staged = if table == base {
      matches!(key, Operand::Constant(_)) || matches!(key, Operand::Register(slot) if slot < base)
    } else {
      table < base && key == Operand::Register(base)
    };
    let scratch = !Registers::below(base);
    value == target
      && staged
      && (self.live_at(start) | self.live_at(store.end) | self.graph.captures_in(pc..pc + 1))
        & scratch
        == Registers::EMPTY
      && !self.has_external_entry(start, store.end)
  }

  fn parallel_field_stores_use_base(
    &self,
    call: usize,
    end: usize,
    base: usize,
    prepared: Registers,
  ) -> bool {
    let Some((28, result, _, count @ 3.., _)) = self.ins(call) else {
      return false;
    };
    let last_store = call + count - 1;
    // Lua assigns expanded call results from right to left. The last
    // store uses the receiver prepared in the first available slot.
    result > base
      && last_store < end
      && matches!(self.ins(last_store), Some((9, dst, _, _, _)) if dst == base)
      && (call + 1..=last_store).all(|pc| {
        matches!(self.ins(pc), Some((9, dst, key, value, _))
          if dst < result && (dst == base || prepared.contains(dst))
            && key >= 256 && value == result + last_store - pc)
      })
  }

  pub(super) fn predicate_with_base(&self, pc: usize, branch_base: usize) -> Option<Expr> {
    let instruction = self.graph.lift(pc).ok()?;
    // TESTSET already accounts for the short-circuit copy.
    let assigned = (self.optimization == OptimizationLevel::Roundtrip
      && matches!(instruction.operation, Operation::Test(_)))
    .then(|| AnalyzeTestedAssignment.analyze((self, pc)))
    .flatten();
    let register = |register| {
      if Some(register) == assigned
        || (usize::from(self.f.signature[1])..branch_base).contains(&register)
      {
        Expr::RetainedLocal(register)
      } else {
        Expr::Reg(register)
      }
    };
    let expression = |operand| match operand {
      Operand::Register(source) => register(source),
      Operand::Constant(index) => Expr::K(index),
    };
    let (predicate, inverted) = match instruction.operation {
      Operation::Test(Test::Compare {
        operator,
        left,
        right,
        sense,
      }) => {
        if !instruction.has_structured_operands(self.f) {
          return None;
        }
        // At the comparison both operands are already values. Testing the
        // lower slot first often matches the compiler's preparation order.
        let (operator, left, right) = match operator {
          Comparison::Less if left.encoded() > right.encoded() => (">", right, left),
          Comparison::LessEqual if left.encoded() > right.encoded() => (">=", right, left),
          _ => (operator.symbol(), left, right),
        };
        (
          binary(operator, expression(left), expression(right)),
          sense != 0,
        )
      }
      Operation::TestSet(_) => {
        let test = self.test_set_for_lift(pc)?;
        if test.copy.source >= usize::from(self.f.signature[3]) {
          return None;
        }
        let Some(truthy) = test.jump_on_truthy() else {
          return Some(Expr::Bool(false));
        };
        (register(test.copy.source), truthy)
      }
      Operation::Test(Test::Truth {
        register: source,
        jump_on_truthy,
      }) => {
        if !instruction.has_structured_operands(self.f) {
          return None;
        }
        let value = if self.retains_truth_operand(pc, source, jump_on_truthy)
          || self.fallback_copies_into_stored_choice(pc, source)
        {
          Expr::RetainedLocal(source)
        } else {
          register(source)
        };
        (value, jump_on_truthy)
      }
      _ => return None,
    };
    Some(if inverted {
      negate(predicate)
    } else {
      predicate
    })
  }

  fn fallback_copies_into_stored_choice(&self, test: usize, register: usize) -> bool {
    let Some(fallback) = self.test_set_for_lift(test + 3) else {
      return false;
    };
    // The fallback prepares its value above the tested local, then
    // copies it into that local on one edge to the common join.
    fallback.copy.destination == register
      && fallback.copy.source > register
      && self.target(test + 4) == self.target(test + 1)
      && self.graph.value_destination(test + 2) == Some(fallback.copy.source)
      && self.test_reads_stored_choice(test, register)
  }

  fn retains_truth_operand(&self, pc: usize, register: usize, jump_on_truthy: bool) -> bool {
    // Keep copies used by terminal guards and literals whose truth
    // would otherwise be folded before the observed TEST.
    self.optimization == OptimizationLevel::Roundtrip
      && pc.checked_sub(1).is_some_and(|prev| {
        match self.ins(prev) {
          Some((0, dst, src, ..)) if dst == register && src < dst => {
            // The guard's operand is a copy held in its own local.
            self.ins(pc + 1).is_some_and(|i| i.0 == 22)
              && self.ins(pc + 2).is_some_and(|i| i.0 == 30)
          }
          Some((1, dst, _, _, k)) if !jump_on_truthy => {
            dst == register
              && matches!(
                self.f.constants.get(k),
                Some(Constant::Number(_) | Constant::String(_))
              )
          }
          Some((2, dst, 1, 0, _)) if !jump_on_truthy && dst == register => {
            let materialized = matches!(prev.checked_sub(1).and_then(|i| self.ins(i)),
              Some((2, other, 0, 1, _)) if other == register);
            // If the test continues a compound guard, its
            // materialized value can still be a temporary.
            !materialized || !self.continues_guard(pc)
          }
          _ => false,
        }
      })
  }

  // A predicate jumps over its fallthrough arm when it is false. Adjacent
  // groups with a common exit form a short-circuit expression. Reducing a
  // group keeps the two exits of its rightmost test, so an earlier jump can
  // skip an entire parenthesized operand.
  pub(super) fn compound_guard(
    &mut self,
    first: usize,
    end: usize,
    depth: usize,
    local_target: impl Fn(usize) -> usize,
    loop_exit: Option<usize>,
  ) -> Option<(usize, Expr)> {
    // Tests inside a loop arm can share the enclosing loop's exit even
    // when the arm ends at an iterator or an alternate branch.
    let last_target = loop_exit.unwrap_or(end).max(end);
    let local_target = |target| {
      let target = local_target(target);
      if target <= end || Some(target) == loop_exit {
        target
      } else {
        usize::MAX
      }
    };
    self.join_guard_terms(
      first,
      end,
      self.branch_predicate(first)?,
      local_target,
      last_target,
      |lift, start, test| lift.guard_operand(start, test, depth),
    )
  }

  fn join_guard_terms(
    &mut self,
    first: usize,
    end: usize,
    first_condition: Expr,
    local_target: impl Fn(usize) -> usize,
    last_target: usize,
    mut operand: impl FnMut(&mut Self, usize, usize) -> Option<Expr>,
  ) -> Option<(usize, Expr)> {
    let first_jump = local_target(self.target(first + 1)?);
    if first_jump <= first + 2 || first_jump > last_target {
      return None;
    }
    let mut groups = GuardReducer::new();
    groups.push(first + 2, first_jump, first_condition, join_predicates);
    let mut start = first + 2;
    let mut best = None;
    // Long dispatch conditions can share one arm across dozens of tests.
    // Bound the resulting expression's nesting depth.
    for _ in 1..MAX_GUARD_TERMS {
      let Some(test) = self.next_guard_test(start, end) else {
        break;
      };
      let jump = local_target(self.target(test + 1)?);
      let fallthrough = test + 2;
      if jump <= fallthrough || jump > last_target || self.crosses_loop_header(first, fallthrough) {
        break;
      }
      let Some(condition) = operand(self, start, test) else {
        break;
      };
      groups.push(fallthrough, jump, condition, join_predicates);
      if let Some((_, condition)) = groups.reduced() {
        best = Some((test, condition.clone()));
      }
      start = fallthrough;
    }
    best
  }

  pub(super) fn repeat_condition(
    &mut self,
    start: usize,
    restart: usize,
    latch: usize,
    depth: usize,
  ) -> Option<(Expr, Option<usize>)> {
    let exit = latch + 1;
    let first = self.next_guard_test(start, exit)?;
    let (first_condition, written) = self.inline_guard_operand(start, first, depth)?;
    let first_written = |written: Registers| (0..256).find(|&slot| written.contains(slot));
    let mut base = first_written(written);
    let condition = if first + 1 == latch {
      first_condition
    } else {
      // False edges go to the header or to the CLOSE before reentry.
      // During guard reduction they all share a virtual forward exit.
      let false_exit = exit + 1;
      let (last, condition) = self.join_guard_terms(
        first,
        exit,
        first_condition,
        |target| match target {
          target if target == restart => false_exit,
          target if target <= exit => target,
          _ => usize::MAX,
        },
        false_exit,
        |lift, start, test| {
          let (condition, written) = lift.inline_guard_operand(start, test, depth)?;
          if let Some(next_base) = first_written(written) {
            // Each test term starts with the same active locals. Two
            // nested repeat loops can jump to the same bytecode address.
            if base.is_some_and(|base| base != next_base) {
              return None;
            }
            base = Some(next_base);
          }
          Some(condition)
        },
      )?;
      if last + 1 != latch {
        return None;
      }
      condition
    };
    self.finish_repeat_test(condition, base)
  }

  pub(super) fn finish_repeat_test(
    &self,
    mut condition: Expr,
    base: Option<usize>,
  ) -> Option<(Expr, Option<usize>)> {
    if base.is_some_and(|base| condition.reads() & !Registers::below(base) != Registers::EMPTY) {
      return None;
    }
    let base = base.or_else(|| super::retained_repeat_test_base(&condition));
    if let Some(base) = base.filter(|_| self.optimization == OptimizationLevel::Roundtrip) {
      reserve_condition_inputs(&mut condition, base);
    }
    Some((condition, base))
  }

  pub(super) fn terminal_else_break(
    &mut self,
    start: usize,
    end: usize,
    exit: usize,
    depth: usize,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<(usize, Vec<Stmt>)> {
    let jumps_to_exit = |lift: &Self, pc| {
      matches!(lift.ins(pc), Some((22, ..))) && lift.target(pc).map(&local_target) == Some(exit)
    };
    // A break at the start of an else arm absorbs pending false jumps.
    // The jump over that arm remains even when the else break is unreachable.
    // That jump can itself be forwarded by a jump in the enclosing arm.
    for then_end in start..end.saturating_sub(1) {
      let after = then_end + 2;
      if !matches!(self.ins(then_end), Some((22, ..)))
        || !jumps_to_exit(self, then_end + 1)
        || !self
          .target(then_end)
          .is_some_and(|target| self.exit_targets(after).contains(&target))
        || self.cuts_loop(start, after)
        || self.has_external_entry(start, after)
        || self.has_edge(start..then_end, then_end + 1..after)
        || (start..then_end)
          .any(|pc| matches!(self.ins(pc), Some((23..=27, ..))) && jumps_to_exit(self, pc + 1))
      {
        continue;
      }
      let budget = self.graph_budget;
      if let Some(body) = self.region(start, then_end, depth, Some(exit)) {
        return Some((after, body));
      }
      self.graph_budget = budget;
    }
    None
  }

  // A break immediately after an if can absorb its failed test. The
  // break can end an enclosing arm without ending the whole loop body.
  pub(super) fn terminal_shared_break(
    &mut self,
    start: usize,
    end: usize,
    exit: usize,
    depth: usize,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<Vec<Stmt>> {
    let last = end.checked_sub(1)?;
    if start >= last
      || !matches!(self.ins(last), Some((22, ..)))
      || self.target(last).map(local_target) != Some(exit)
      || self.has_external_entry(start, end)
    {
      return None;
    }
    let budget = self.graph_budget;
    let body = self.region(start, last, depth, Some(exit));
    if body.is_none() {
      self.graph_budget = budget;
    }
    body
  }

  pub(super) fn next_guard_test(&self, start: usize, end: usize) -> Option<usize> {
    let stop = end.saturating_sub(1).min(start + MAX_GUARD_SETUP);
    let mut pc = start;
    let mut tables = Registers::EMPTY;
    while pc < stop {
      let (op, dst, _, _, prototype) = self.ins(pc)?;
      if matches!(op, 23..=27) {
        if let Some(call) = (operands::AnalyzeBooleanCallArgument { stop }).analyze((self, pc)) {
          pc = call;
          continue;
        }
        if let Some(comparison) = (operands::AnalyzeComparisonOperand { stop }).analyze((self, pc))
        {
          return Some(comparison);
        }
        return (op != 27 && self.ins(pc + 1)?.0 == 22).then_some(pc);
      }
      if op == 36 {
        // These instructions bind the closure's upvalues. They are part of
        // the operand's allocation, rather than instructions to evaluate.
        tables &= !slot(dst);
        pc += 1 + usize::from(self.f.children.get(prototype)?.signature[0]);
      } else if self.optimization == OptimizationLevel::Roundtrip
        && op == 34
        && tables.contains(dst)
      {
        // A list batch can complete a table argument in a guard setup.
        pc = self.graph.lift(pc).ok()?.end;
      } else if let Some(destination) = self.graph.value_destination(pc) {
        tables &= !slot(destination);
        if op == 10 {
          tables |= slot(destination);
        }
        pc += 1;
      } else {
        break;
      }
    }
    None
  }

  fn continues_guard(&self, test: usize) -> bool {
    let Some(jump) = self.target(test + 1).filter(|&jump| jump > test + 2) else {
      return false;
    };
    self
      .next_guard_test(test + 2, self.f.code.len())
      .is_some_and(|next| {
        self
          .target(next + 1)
          .is_some_and(|target| target > next + 2 && (target == jump || jump == next + 2))
      })
  }

  fn guard_operand(&mut self, start: usize, test: usize, depth: usize) -> Option<Expr> {
    self
      .inline_guard_operand(start, test, depth)
      .map(|(condition, _)| condition)
  }

  pub(super) fn inline_guard_operand(
    &mut self,
    start: usize,
    test: usize,
    depth: usize,
  ) -> Option<(Expr, Registers)> {
    // A later test can use a local introduced inside the preceding arm.
    let predicate = self.branch_predicate(test)?;
    let (cond, written) = if matches!(self.ins(test), Some((23..=25, ..))) {
      let setup = (LowerOperandRegion {
        results: predicate.reads(),
      })
      .apply(RegionInput {
        lift: self,
        start,
        end: test,
        depth: depth + 1,
        loop_exit: None,
      })?;
      if setup.continuation != test {
        return None;
      }
      self.fold_operand_setup(start, test, setup.statements, predicate)?
    } else {
      self.inline_operand(start, test, predicate, depth)?
    };
    self.dead_on_edges(test, written).then_some((cond, written))
  }

  pub(super) fn inline_operand(
    &mut self,
    start: usize,
    end: usize,
    operand: Expr,
    depth: usize,
  ) -> Option<(Expr, Registers)> {
    let setup = self.region(start, end, depth + 1, None)?;
    self.fold_operand_setup(start, end, setup, operand)
  }

  fn fold_operand_setup(
    &self,
    start: usize,
    end: usize,
    setup: Vec<Stmt>,
    operand: Expr,
  ) -> Option<(Expr, Registers)> {
    let mut consumer = Stmt::Return {
      base: None,
      values: vec![operand],
    };
    let mut written = Registers::EMPTY;
    let captured = self.captured_at(start);
    if setup.iter().any(|stmt| {
      matches!(stmt, Stmt::List(..))
        || matches!(stmt, Stmt::Set(to, _) if matches!(to.as_slice(), [Expr::Field(..)]))
    }) {
      return (operands::FoldConstructorOperand {
        instructions: start..end,
        captured,
      })
      .apply((self, setup, consumer));
    }
    for stmt in setup.into_iter().rev() {
      let Stmt::Set(lhs, rhs) = stmt else {
        return None;
      };
      let ([Expr::Reg(r)], [value]) = (&lhs[..], &rhs[..]) else {
        return None;
      };
      if !crate::simplify::substitute(&mut consumer, *r, value, captured) {
        return None;
      }
      // SELF saved the receiver for both lookup and the first argument.
      // Merge that pair before substituting the receiver's producer.
      if matches!(value, Expr::Field(..)) {
        let Stmt::Return { values, .. } = &mut consumer else {
          unreachable!()
        };
        crate::simplify::simplify_expr(&mut values[0], captured, &self.f.constants);
      }
      written |= slot(*r);
    }
    let Stmt::Return { mut values, .. } = consumer else {
      unreachable!()
    };
    Some((values.pop()?, written))
  }
}

pub(super) fn join_predicates(op: ShortCircuit, left: Expr, right: Expr) -> Expr {
  match op {
    ShortCircuit::And => binary("and", left, right),
    ShortCircuit::Or => binary("or", invert_guard(left), right),
  }
}

// Temps in each condition term start above the same locals. Folding a
// producer of one of those locals into the test would shift that frame.
fn reserve_condition_inputs(value: &mut Expr, base: usize) {
  match value {
    Expr::Reg(slot) if *slot < base => *value = Expr::RetainedLocal(*slot),
    Expr::Field(left, right) | Expr::Binary(_, left, right, _) => {
      reserve_condition_inputs(left, base);
      reserve_condition_inputs(right, base);
    }
    Expr::Unary(_, inner) | Expr::Spread(inner) | Expr::SingleResult(inner) => {
      reserve_condition_inputs(inner, base);
    }
    Expr::Call(callee, args, _) | Expr::Method(callee, _, args, _) => {
      reserve_condition_inputs(callee, base);
      for arg in args {
        reserve_condition_inputs(arg, base);
      }
    }
    Expr::Table { fields, .. } => {
      for (key, field) in fields {
        if let Some(key) = key {
          reserve_condition_inputs(key, base);
        }
        reserve_condition_inputs(field, base);
      }
    }
    _ => {}
  }
}

// Only used in truth tests. Push the inversion down to the leaves so a
// grouped pair of comparisons can render as e.g. "a == b and c == d".
pub(crate) fn invert_guard(e: Expr) -> Expr {
  match e {
    Expr::Binary("and", a, b, _) => binary("or", invert_guard(*a), invert_guard(*b)),
    Expr::Binary("or", a, b, _) => binary("and", invert_guard(*a), invert_guard(*b)),
    e => negate(e),
  }
}

//! Lift a single-entry bytecode region into structured statements.

use super::prototype::entry_local_slots;
use super::{
  binary, has_free_break, negate, regs, retain_local_operand, retained_repeat_test_base, rk,
  while_loop, Capture, CloseKind, Expr, Lift, LocalScopeEnd, Stmt, UnaryOp,
};
use crate::bytecode::{fields, Arity, Exit, Operation, Values};
use crate::func::Constant;
use crate::registers::{range, slot, Registers};
use crate::source::OptimizationLevel;
use Expr::{Reg, K};

const FIELDS_PER_SETLIST: usize = 50;

fn field(t: Expr, k: Expr) -> Expr {
  Expr::Field(Box::new(t), Box::new(k))
}

enum FieldArithmetic {
  Temporaries,
  ResultLocal,
}

impl Lift<'_> {
  fn field_arithmetic(&self, pc: usize, start: usize, end: usize) -> Option<FieldArithmetic> {
    let (12..=17, base, left, right, _) = self.ins(pc)? else {
      return None;
    };
    let setup = pc.checked_sub(3)?;
    if setup < start || pc + 1 >= end || left != base || right <= base || right >= 256 {
      return None;
    }
    let (6, loaded, receiver, key, _) = self.ins(setup)? else {
      return None;
    };
    if loaded != base
      || receiver >= base
      || key < 256
      || !matches!(self.ins(setup + 1), Some((4 | 5, dst, ..)) if dst == right)
      || !matches!(self.ins(setup + 2), Some((6, dst, table, member, _))
        if dst == right && table == right && member >= 256)
      || !matches!(self.ins(pc + 1), Some((9, table, member, value, _))
        if table == receiver && member == key && value == base)
    {
      return None;
    }
    // Both arithmetic operands occupy the slots just used by the field
    // results. Otherwise a call may have reserved both as result locals.
    if right == base + 1 {
      return Some(FieldArithmetic::Temporaries);
    }
    let count = right - base;
    let call = setup.checked_sub(count + 1)?;
    (call >= start
      && matches!(self.ins(call), Some((28, result, _, results, _))
        if result == base && results == count + 1)
      && (call + 1..setup).rev().zip(base..right).all(|(pc, slot)| {
        matches!(self.ins(pc), Some((9, table, member, value, _))
          if table < base && member >= 256 && value == slot)
      }))
    .then_some(FieldArithmetic::ResultLocal)
  }

  pub(super) fn region_with_end(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<(Vec<Stmt>, usize)> {
    if depth > 38 || end > self.f.code.len() || end < start {
      return None;
    }
    let mut body = Vec::new();
    let mut pc = start;
    let mut open: Option<(usize, Expr)> = None;
    // A then-arm ends at the JMP over its else-arm. A nested test can jump
    // directly to the same join instead of landing on that final JMP.
    let join = if self.ins(end).is_some_and(|i| i.0 == 22) {
      self.target(end).filter(|&target| target > end)
    } else {
      None
    };
    // An early jump to this loop's head has the same effect as reaching
    // its final back edge. Numeric and generic for loops have distinct
    // iterator instructions and keep their original targets.
    let back_edge = loop_exit
      .and_then(|exit| {
        let latch = exit.checked_sub(1)?;
        Some((self.unconditional_back_edge(latch)?, latch))
      })
      .filter(|_| self.graph_budget.is_some());
    let exit_targets = loop_exit
      .filter(|_| self.graph_budget.is_some())
      .map(|exit| self.exit_targets(exit))
      .unwrap_or_default();
    let local_target = |target| {
      if exit_targets.contains(&target) {
        return exit_targets[0];
      }
      if Some(target) == join {
        return end;
      }
      if let Some((head, latch)) = back_edge {
        if target == head {
          return latch;
        }
      }
      target
    };
    let threaded_arm_join = self.threaded_arm_join(end, loop_exit);
    // Identify the start of repeated condition evaluation, including its operands.
    let mut offsets = std::collections::BTreeMap::new();
    // Associate statement boundaries with their bytecode positions.
    // SELF emits two statements, and an open call emits none yet.
    let mut assignment_origins = Vec::new();
    let mut assignment_end = (start, 0);
    // An inner SETLIST ends assignment setup but leaves its outer table open.
    let mut table_origins = std::collections::BTreeMap::new();
    while pc < end {
      if let Some(remaining) = &mut self.graph_budget {
        *remaining = remaining.checked_sub(1)?;
      }
      if let Some(plan) = self
        .loop_regions
        .get(&pc)
        .filter(|plan| open.is_none() && plan.continuation() <= end)
        .cloned()
      {
        let continuation = plan.continuation();
        if let Some(stmt) = self.raise_loop(plan, depth + 1) {
          body.push(stmt);
          pc = continuation;
          continue;
        }
      }
      let loop_latch = self.loop_headers().get(&pc).copied();
      if let Some(latch) = loop_latch.filter(|&latch| {
        open.is_none() && latch < end && self.ins(latch).is_some_and(|i| i.0 == 22)
      }) {
        if let Some(stmt) = self.compound_repeat(pc, latch, depth + 1) {
          body.push(stmt);
          pc = latch + 1;
          continue;
        }
        if self.graph_budget.is_some() {
          let repeated = if self.unconditional_back_edge(latch) == Some(pc) {
            let mut inner = self.region(pc, latch, depth + 1, Some(latch + 1))?;
            let scope = self.conditional_scope(&mut inner, pc, latch, latch + 1);
            let has_entry_break = (self.optimization == OptimizationLevel::Roundtrip
              || scope.as_ref().is_some_and(|scope| scope.closes_after_test))
              && self.next_guard_test(pc, latch).is_some_and(|test| {
                self.target(test + 1) == Some(test + 3)
                  && self.ins(test + 2).is_some_and(|ins| ins.0 == 22)
                  && self.target(test + 2) == Some(latch + 1)
              });
            Some(while_loop(inner, scope, has_entry_break))
          } else if latch > pc && matches!(self.ins(latch - 1)?.0, 23..=26) {
            let condition = self.predicate(latch - 1)?;
            let (mut inner, after) =
              self.region_with_end(pc, latch - 1, depth + 1, Some(latch + 1))?;
            if self.optimization == OptimizationLevel::Roundtrip
              && after < latch - 1
              && matches!(inner.last(), Some(Stmt::Return { .. } | Stmt::Break))
            {
              if let Some(repeated) =
                self.loop_after_terminal(&mut inner, 0, pc, after..after, latch, depth)
              {
                body.push(repeated);
                pc = latch + 1;
                continue;
              }
            }
            self.append_dead_block(&mut inner, after, latch - 1, depth + 1, Some(latch + 1));
            let scope = self.conditional_scope(&mut inner, pc, latch - 1, latch + 1);
            let base = retained_repeat_test_base(&condition);
            Some(Stmt::Repeat(inner, condition, scope, base))
          } else {
            None
          };
          if let Some(stmt) = repeated {
            body.push(stmt);
            pc = latch + 1;
            continue;
          }
        }
      }
      if loop_latch.is_some() {
        offsets.insert(pc, body.len());
      }
      let instruction = self.graph.lift(pc).ok()?;
      let (op, a, b, c, bx) = instruction.operands;
      // Check every register operand before using it as a lexical slot.
      let slots = self.f.signature[3] as usize;
      let r = |x: usize| x < slots;
      let operand = |x: usize| {
        if x < 256 {
          r(x)
        } else {
          x - 256 < self.f.constants.len()
        }
      };
      let valid = match op {
        0 | 18..=20 => r(a) && r(b),
        1 | 5 | 7 => r(a) && bx < self.f.constants.len(),
        2 | 10 | 26 | 35 | 36 => r(a),
        3 | 21 => r(a) && r(b) && (op != 21 || r(c)),
        4 | 8 => r(a) && b < self.f.signature[0] as usize,
        6 | 11 => r(a) && r(b) && operand(c) && (op != 11 || r(a + 1)),
        9 | 12..=17 => r(a) && operand(b) && operand(c),
        23..=25 => operand(b) && operand(c),
        27 => r(a) && r(b),
        28 | 29 => r(a) && (b == 0 || r(a + b - 1)) && (c < 2 || r(a + c - 2)),
        30 | 37 => (b == 1 || r(a)) && (b < 2 || r(a + b - 2)),
        31 | 32 => r(a + 3),
        33 => c > 0 && r(a + 2 + c),
        34 => r(a) && r(a + b),
        22 => true,
        _ => false,
      };
      if !valid {
        return None;
      }
      let statement_start = body.len();
      if assignment_end != (pc, statement_start) {
        assignment_origins.clear();
        table_origins.clear();
      }
      let operand_setup = matches!(op, 0..=21 | 28 | 36 | 37);
      if self.optimization == OptimizationLevel::Roundtrip
        && operand_setup
        && assignment_origins
          .last()
          .is_none_or(|&(index, _)| index != statement_start)
      {
        assignment_origins.push((statement_start, pc));
      }
      if open.is_some() && instruction.operation.open_input().is_none() {
        return None;
      }
      if self.optimization == OptimizationLevel::Roundtrip && op == 3 && a < b {
        if let Some((after, assignment)) = self.scoped_field_assignment(pc, end, a, b) {
          body.extend(assignment);
          pc = after;
          continue;
        }
      }
      if self.optimization == OptimizationLevel::Roundtrip
        && op == 22
        && !loop_exit.is_some_and(|exit| self.target(pc).map(local_target) == Some(exit))
      {
        let arm_target = |target| {
          if threaded_arm_join == Some(target) {
            end
          } else {
            local_target(target)
          }
        };
        if let Some(after) = self.skipped_arm_end(pc, end, arm_target).filter(|&after| {
          (after == end || !self.ins(after).is_some_and(|i| i.0 == 33))
            && !self.cuts_loop(pc, after)
        }) {
          // In a terminal suffix, Lua can thread a constant arm's skip
          // through its enclosing branch join or loop latch.
          let budget = self.graph_budget;
          let frame_start = self
            .prepared_value_base(pc + 1, after)
            .or_else(|| {
              let test = self.next_guard_test(pc + 1, after)?;
              self.branch_value_base(test)
            })
            .and_then(|base| {
              let reference = self.folded_string_anchor(start..pc);
              self.private_frame_start(start, pc, base, reference)
            });
          let split = frame_start.filter(|&at| at > start).and_then(|at| {
            let (outer, split) = self.region_with_end(start, at, depth + 1, loop_exit)?;
            if split != at {
              return None;
            }
            let (taken, finish) = self.region_with_end(at, pc, depth + 1, loop_exit)?;
            (finish == pc && !taken.is_empty()).then_some((at, outer, taken))
          });
          if split.is_none() {
            self.graph_budget = budget;
          }
          let owns_prefix = frame_start == Some(start) || split.is_some();
          let taken_start = split.as_ref().map_or(start, |(at, ..)| *at);
          let literal_prefix = taken_start < pc
            && (owns_prefix
              || (start..pc).all(|at| self.ins(at).is_some_and(|i| matches!(i.0, 0..=21 | 28)))
                && !self.cuts_loop(start, pc));
          let prefix_condition = literal_prefix
            .then(|| self.folded_string_condition(taken_start..pc))
            .flatten();
          let arm = if prefix_condition.is_some() {
            // The alternate arm can have a folded string test of its own.
            self.else_region(pc + 1, after, depth + 1, loop_exit)
          } else {
            self.sequential_regions(pc + 1, after, depth + 1, loop_exit)
          };
          if let Some(arm) = arm.filter(|arm| {
            // A lone loop exit can already belong to a preceding guard
            // whose branches jump directly to the latch and exit.
            !arm.is_empty() && !matches!(arm.as_slice(), [Stmt::Break] if !body.is_empty())
          }) {
            let (test, taken) = if let Some((at, outer, taken)) = split {
              body = outer;
              offsets.retain(|&head, _| head <= at);
              if let Some(index) = offsets.get_mut(&at) {
                *index = body.len();
              }
              (prefix_condition.unwrap_or(Expr::Bool(true)), taken)
            } else if owns_prefix || prefix_condition.is_some() {
              (
                prefix_condition.unwrap_or(Expr::Bool(true)),
                std::mem::take(&mut body),
              )
            } else {
              let condition = self.folded_string_condition(pc + 1..self.f.code.len());
              (condition.unwrap_or(Expr::Bool(true)), Vec::new())
            };
            body.push(Stmt::If(test, taken, arm));
            pc = after;
            continue;
          }
          self.graph_budget = budget;
        }
      }
      let mut values = |Values { first, count }: Values| -> Option<Vec<Expr>> {
        if let Arity::Fixed(count) = count {
          return Some(regs(first, count));
        }
        let (last, e) = open.take()?;
        let mut args = regs(first, last.checked_sub(first)?);
        args.push(Expr::Spread(Box::new(e)));
        Some(args)
      };
      let mut next = instruction.end;
      let mut completed_constructor = false;
      let assign = |e| Stmt::Set(vec![Reg(a)], vec![e]);
      let stmt = match op {
        0 => {
          // A copy from below its destination can identify a lexical local.
          // Keep copies into a SETLIST batch available to constructor folding.
          let list_slot = b < a
            && self.f.code[pc + 1..]
              .iter()
              .take(FIELDS_PER_SETLIST)
              .map(|word| fields(*word))
              .find(|&(op, ..)| op != 0)
              .is_some_and(|(op, first, count, ..)| op == 34 && first < a && a <= first + count);
          assign(if list_slot {
            Reg(b)
          } else {
            retain_local_operand(b, a)
          })
        }
        1 => assign(K(bx)),
        2 => {
          next += usize::from(c != 0);
          assign(Expr::Bool(b != 0))
        }
        3 => {
          let count = b.checked_sub(a)? + 1;
          if count > 1
            && self.optimization == OptimizationLevel::Roundtrip
            && self.nil_store_reuses_top_slot(pc, end, b)
          {
            // Lua can merge the local initialization and the nil temporary
            // used by the next store into one LOADNIL range.
            body.push(Stmt::Set(
              regs(a, count - 1),
              vec![Expr::RetainedLiteral(Box::new(Expr::Nil))],
            ));
            assignment_origins.clear();
            assignment_origins.push((body.len(), pc));
            Stmt::Set(vec![Reg(b)], vec![Expr::Nil])
          } else {
            Stmt::Set(regs(a, count), vec![Expr::Nil])
          }
        }
        4 => assign(Expr::Up(b)),
        5 => assign(Expr::Global(bx)),
        6 => {
          // A value read from the call result is stored in a lower local.
          // The return then starts above both locals when it concatenates it.
          let table_is_local = self.optimization == OptimizationLevel::Roundtrip
            && b == a + 1
            && pc > start
            && matches!(self.ins(pc - 1), Some((28, base, _, 2, _)) if base == b)
            && matches!(self.ins(pc + 1), Some((0, dst, src, ..)) if dst == b + 1 && src == a)
            && matches!(self.ins(pc + 2), Some((1, dst, ..)) if dst == b + 2)
            && matches!(self.ins(pc + 3), Some((21, dst, first, last, _))
              if dst == b + 1 && first == b + 1 && last == b + 2)
            && matches!(self.ins(pc + 4), Some((30, base, 2, ..)) if base == b + 1);
          let table = if table_is_local {
            Expr::RetainedLocal(b)
          } else {
            retain_local_operand(b, a)
          };
          assign(field(table, retain_local_operand(c, a)))
        }
        7 => {
          let value = if self.assigned_call_result_before_store(pc) == Some(a)
            || self.retain_call_before_global_store(pc, a, bx)
          {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
          Stmt::Set(vec![Expr::Global(bx)], vec![value])
        }
        8 => {
          let value = if self.assigned_call_result_before_store(pc) == Some(a)
            || self.staged_store_operand(pc, start, a)
          {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
          Stmt::Set(vec![Expr::Up(b)], vec![value])
        }
        9 => {
          let assigned_call = self.assigned_call_result_before_store(pc);
          let before_method = self.optimization == OptimizationLevel::Roundtrip
            && pc
              .checked_sub(1)
              .and_then(|prev| self.ins(prev))
              .is_some_and(|(op, dest, _, _, _)| op == 6 && dest == a)
            && matches!(self.ins(pc + 1), Some((11, base, receiver, _, _)) if base == a + 1 && receiver < a);
          // The guard's branch still allocates above the field receiver.
          let before_guard = self.optimization == OptimizationLevel::Roundtrip
            && b >= 256
            && c == a + 1
            && pc >= 3
            && matches!(self.ins(pc - 3), Some((28, base, _, 2, _)) if base == a)
            && matches!(self.ins(pc - 2), Some((4 | 5, base, ..)) if base == c)
            && matches!(self.ins(pc - 1), Some((28, base, 1, 2, _)) if base == c)
            && matches!(self.ins(pc + 1), Some((23..=26, ..)))
            && matches!(self.ins(pc + 2), Some((22, ..)))
            && self.branch_value_base(pc + 1) == Some(a + 1);
          let receiver = if before_method
            || before_guard
            || assigned_call == Some(a)
            || self.retains_assigned_field_receiver(pc, a, c)
            || self.retains_constructor_receiver(&body, a, pc, end)
          {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
          let key = if assigned_call == Some(b) || self.retains_key_before_next_store(pc, a, b, c) {
            Expr::RetainedLocal(b)
          } else {
            retain_local_operand(b, a)
          };
          // The first declaration after a close can reuse that slot. Keep
          // the declaration if the following guard still allocates above it.
          let table_after_close = self.optimization == OptimizationLevel::Roundtrip
            && a < c
            && c < 256
            && b >= 256
            && pc >= 2
            && matches!(self.ins(pc - 2), Some((35, closed, ..)) if closed == c)
            && matches!(self.ins(pc - 1), Some((10, dst, 0, 0, _)) if dst == c)
            && matches!(self.ins(pc + 1), Some((23..=26, ..)))
            && matches!(self.ins(pc + 2), Some((22, ..)))
            && self.branch_value_base(pc + 1) == Some(c + 1);
          let value = if table_after_close
            || assigned_call == Some(c)
            || self.staged_store_operand(pc, start, c)
            || self.retain_call_before_direct_field_store(pc, a, b, c)
            || self.retain_field_read_before_next_store(pc, a, c)
            || pc.checked_sub(1).is_some_and(|arithmetic| {
              matches!(
                self.field_arithmetic(arithmetic, start, end),
                Some(FieldArithmetic::ResultLocal)
              )
            }) {
            Expr::RetainedLocal(c)
          } else {
            retain_local_operand(c, a)
          };
          Stmt::Set(vec![field(receiver, key)], vec![value])
        }
        10 => {
          // Lua encodes the literal's record count as a floating-byte hash
          // capacity in NEWTABLE's C operand.
          let remaining_records = match c >> 3 {
            0 => c as u64,
            exponent => (1u64 << (exponent - 1)).saturating_mul((8 + (c & 7)) as u64),
          };
          let follows_nil_operands = self.optimization == OptimizationLevel::Roundtrip
            && matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Expr::Nil]));
          if follows_nil_operands || self.all_captures & !Registers::below(a) != Registers::EMPTY {
            table_origins.insert(a, (statement_start, pc));
          }
          assign(Expr::Table {
            base: a,
            fields: Vec::new(),
            remaining_records,
          })
        }
        11 => {
          let budget = self.graph_budget;
          if let Some((after, call)) = self.method_before_capture(pc, end, depth, &mut body) {
            body.push(call);
            pc = after;
            continue;
          }
          self.graph_budget = budget;
          // Lua releases a temporary receiver before reserving the call
          // slots. A receiver below the call base retains its local slot.
          let receiver = retain_local_operand(b, a);
          body.push(Stmt::Set(vec![Reg(a + 1)], vec![receiver]));
          assign(field(Reg(a + 1), rk(c)))
        }
        12..=17 => {
          let layout = self.field_arithmetic(pc, start, end);
          // A numeric literal that fits in RK would be encoded directly as
          // an arithmetic operand. LOADK into the result slot followed by
          // a self-read preserves a separate initializer and assignment.
          let initializes_result = self.optimization == OptimizationLevel::Roundtrip
            && pc > start
            && ((b == a && c >= 256) || (c == a && b >= 256))
            && matches!(self.ins(pc - 1), Some((1, dst, _, _, constant))
              if dst == a && constant < 256
                && matches!(self.f.constants.get(constant), Some(Constant::Number(_))))
            && !self.enters_span_after_start(pc - 1, pc);
          // A computation in a higher temporary can assign back to a local
          // before a second expression reads it into a lower destination.
          let reassigned = match self.ins(pc.saturating_sub(1)) {
            Some((12..=17, local, temporary, constant, _))
              if self.optimization == OptimizationLevel::Roundtrip
                && pc >= start + 2
                && local > a
                && temporary > local
                && temporary < 256
                && constant >= 256
                && matches!(self.ins(pc - 2), Some((12..=17, dst, left, right, _))
                  if dst == temporary && (left == local || right == local)) =>
            {
              Some(local)
            }
            _ => None,
          };
          let operand = |slot| {
            if ((initializes_result || matches!(layout, Some(FieldArithmetic::ResultLocal)))
              && slot == a)
              || reassigned == Some(slot)
            {
              Expr::RetainedLocal(slot)
            } else {
              retain_local_operand(slot, a)
            }
          };
          assign(Expr::Binary(
            ["+", "-", "*", "/", "%", "^"][op - 12],
            Box::new(operand(b)),
            Box::new(operand(c)),
            matches!(layout, Some(FieldArithmetic::Temporaries)).then_some(a),
          ))
        }
        18..=20 => {
          let mut operator = [UnaryOp::Minus, UnaryOp::Not, UnaryOp::Length][op - 18];
          if operator == UnaryOp::Not && self.optimization == OptimizationLevel::Roundtrip {
            operator = UnaryOp::MaterializedNot;
          }
          assign(Expr::Unary(operator, Box::new(retain_local_operand(b, a))))
        }
        21 if c > b => {
          let mut e = Reg(c);
          for i in (b..c).rev() {
            e = binary("..", Reg(i), e)
          }
          assign(e)
        }
        22 if loop_exit
          .is_some_and(|exit| instruction.exit.jump().map(local_target) == Some(exit)) =>
        {
          Stmt::Break
        }
        22 => {
          let iter = local_target(instruction.exit.jump()?);
          if iter == end {
            break;
          }
          if self.graph_budget.is_some() && pc < iter && iter < end && self.ins(iter)?.0 != 33 {
            pc = iter;
            continue;
          }
          if iter <= pc || iter + 2 > end {
            return None;
          }
          let (op, base, _, count, _) = self.ins(iter)?;
          if op != 33
            || count == 0
            || base + 2 + count >= slots
            || self.ins(iter + 1)?.0 != 22
            || self.target(iter + 1)? != pc + 1
          {
            return None;
          }
          let bindings = range(base + 3, base + 3 + count);
          let (loop_body, captures) = self.for_body(pc + 1, iter, iter + 2, bindings, depth + 1)?;
          next = iter + 2;
          Stmt::Each(base + 3, count, regs(base, 3), loop_body, captures)
        }
        23..=27 => {
          if pc + 1 >= end || self.ins(pc + 1)?.0 != 22 {
            return None;
          }
          let roundtrip = self.optimization == OptimizationLevel::Roundtrip;
          let mut emit_operand_value = |body: &mut Vec<Stmt>, first, join, value| {
            if roundtrip && matches!(&value, Stmt::Set(..)) {
              // A materialized result can belong to the same operand
              // frame as the statements before and after its test.
              assignment_origins.push((body.len(), first));
              assignment_end = (join, body.len() + 1);
            }
            body.push(value);
          };
          if let Some((join, value)) = self.literal_boolean_value(pc, pc, end, None) {
            emit_operand_value(&mut body, pc, join, value);
            pc = join;
            continue;
          }
          if self.graph_budget.is_some() && op != 27 {
            if let Some((join, chain)) = self.elseif_chain(pc, end, depth, loop_exit) {
              body.push(chain);
              pc = join;
              continue;
            }
          }
          if let Some((join, value)) = self.logical_value(pc, end, depth) {
            emit_operand_value(&mut body, pc, join, value);
            pc = join;
            continue;
          }
          // At a while head the first break guard synthesized by the
          // lifter will become the loop condition. Preserve its boundary
          // with a later break in the body.
          let probing_while_head = self
            .loop_headers()
            .get(&start)
            .is_some_and(|&latch| self.unconditional_back_edge(latch) == Some(start))
            && body
              .iter()
              .all(|stmt| matches!(stmt, Stmt::Set(..) | Stmt::Call { .. }));
          if let Some(exit) = loop_exit.filter(|_| op != 27 && !probing_while_head) {
            let budget = self.graph_budget;
            if let Some((after, test)) = self.compound_break(pc, end, exit, depth, local_target) {
              body.push(Stmt::If(test, vec![Stmt::Break], vec![]));
              pc = after;
              continue;
            }
            self.graph_budget = budget;
          }
          let first_test = pc;
          let compound = if op == 27 {
            None
          } else {
            self.compound_guard(pc, end, depth, local_target, loop_exit)
          };
          let single_test = compound.is_none();
          let mut cond = if let Some((last, cond)) = compound {
            pc = last;
            cond
          } else {
            self.predicate(pc)?
          };
          let dest = local_target(self.target(pc + 1)?);
          if dest > end {
            if op != 27 && Some(dest) == loop_exit {
              if let Some((after, yes)) =
                self.terminal_else_break(pc + 2, end, dest, depth + 1, local_target)
              {
                if single_test {
                  cond = self.branch_predicate(pc)?;
                }
                body.push(Stmt::If(cond, yes, vec![Stmt::Break]));
                pc = after;
                continue;
              }
              if let Some(yes) =
                self.terminal_shared_break(pc + 2, end, dest, depth + 1, local_target)
              {
                if single_test {
                  cond = self.branch_predicate(pc)?;
                }
                body.push(Stmt::If(cond, yes, vec![]));
                body.push(Stmt::Break);
                pc = end;
                continue;
              }
              body.push(Stmt::If(negate(cond), vec![Stmt::Break], vec![]));
              pc += 2;
              continue;
            }
            return None;
          }
          if dest <= pc && op != 27 {
            let mut repeated = body.split_off(*offsets.get(&dest)?);
            offsets.retain(|&offset, _| offset < dest);
            if has_free_break(&repeated) {
              return None;
            }
            let scope = self.conditional_scope(&mut repeated, dest, pc, pc + 2);
            let base = retained_repeat_test_base(&cond);
            body.push(Stmt::Repeat(repeated, cond, scope, base));
            pc += 2;
            continue;
          }
          if dest < pc + 2 {
            return None;
          }
          // The source of a returned TESTSET value occupies its own local
          // slot below the result. Keep the operand there when folding the
          // short-circuit copy and fallback into a single expression.
          let tested = if let Some(source) = self.retained_testset_source(pc, dest) {
            let local = Expr::RetainedLocal(source);
            cond = if c != 0 {
              negate(local.clone())
            } else {
              local.clone()
            };
            local
          } else {
            Reg(b)
          };
          // A truthy literal after an equality test can be interned by the
          // compiler even though both edges reach the same instruction.
          if self.optimization == OptimizationLevel::Roundtrip
            && op == 23
            && a == 1
            && single_test
            && b.max(c) >= 256
            && self.target(pc + 1) == Some(pc + 2)
          {
            let index = b.max(c) - 256;
            let references = self.first_constant_references();
            let unused = index + 1;
            if references.get(index) == Some(&pc)
              && references.get(unused) == Some(&usize::MAX)
              && matches!(self.f.constants.get(unused), Some(Constant::String(_)))
            {
              body.push(Stmt::If(
                binary("or", negate(cond), Expr::K(unused)),
                vec![],
                vec![],
              ));
              pc += 2;
              continue;
            }
          }
          if op == 27 && dest == pc + 2 {
            // Both edges rejoin here. TESTSET copies the selected operand
            // only on its jump edge, and otherwise keeps the destination.
            let operator = if c != 0 { "or" } else { "and" };
            body.push(assign(binary(operator, Reg(b), Reg(a))));
            pc = dest;
            continue;
          }
          if op != 27 {
            if let Some(value) = self.guarded_update(first_test, pc, dest, depth, &cond) {
              body.push(value);
              pc = dest;
              continue;
            }
            if let Some((join, value)) = self.boolean_value(first_test, pc + 2, dest, end, &cond) {
              emit_operand_value(&mut body, first_test, join, value);
              pc = join;
              continue;
            }
            if let Some((join, value)) = self.guarded_value(pc, dest, end, depth, loop_exit, &cond)
            {
              body.extend(value);
              pc = join;
              continue;
            }
          }
          if op != 27 && single_test {
            cond = self.branch_predicate(pc)?;
            let budget = self.graph_budget;
            if self
              .inline_guard_before_capture(pc, start, depth, &mut body, &mut cond)
              .is_none()
            {
              self.graph_budget = budget;
            }
          }
          if self.graph_budget.is_some() {
            // A then-arm can return before its jump over the else-arm, so
            // finding joins through reachable paths alone can miss that split.
            if self.optimization == OptimizationLevel::Roundtrip
              && op != 27
              && dest > pc + 2
              && matches!(self.ins(dest - 1), Some((22, ..)))
              && !matches!(
                self.ins(dest - 2),
                Some((23..=27 | 33, ..) | (34, _, _, 0, _))
              )
            {
              if let Some(exit) = self.target(dest - 1).map(local_target).filter(|&exit| {
                exit >= dest && exit <= end && Some(exit) != loop_exit && !self.cuts_loop(pc, exit)
              }) {
                let budget = self.graph_budget;
                if let Some((yes, no)) = self.else_arms(pc + 2, dest, exit, depth + 1, loop_exit) {
                  self.push_statement(&mut body, Stmt::If(cond, yes, no), exit, end);
                  pc = exit;
                  continue;
                }
                self.graph_budget = budget;
              }
            }
            if let Some(join) = self
              .forward_join(pc + 2, dest, end, loop_exit, local_target)
              .filter(|&join| !self.cuts_loop(pc, join))
            {
              let yes = self.region(pc + 2, join, depth + 1, loop_exit)?;
              let mut no = self.region(dest, join, depth + 1, loop_exit)?;
              if op == 27 {
                no.insert(0, assign(tested));
              }
              self.push_statement(&mut body, Stmt::If(cond, yes, no), join, end);
              pc = join;
              continue;
            }
          }
          if op == 27 {
            body.push(Stmt::If(
              cond,
              self.region(pc + 2, dest, depth + 1, loop_exit)?,
              vec![assign(tested)],
            ));
            pc = dest;
            continue;
          }
          let jump = if dest > pc + 2 && self.ins(dest - 1)?.0 == 22 {
            Some(local_target(self.target(dest - 1)?))
          } else {
            None
          };
          next = dest;
          match jump {
            Some(head) if head <= pc => {
              let setup = body.split_off(*offsets.get(&head)?);
              offsets.retain(|&offset, _| offset < head);
              if has_free_break(&setup) {
                return None;
              }
              let mut inner = self.region(pc + 2, dest - 1, depth + 1, Some(dest))?;
              let scope = self.conditional_scope(&mut inner, head, dest - 1, dest);
              Stmt::While(setup, cond, inner, scope)
            }
            Some(exit) if exit == dest && Some(exit) != loop_exit => {
              // An explicit empty else can leave a jump to the next instruction.
              let budget = self.graph_budget;
              if let Some((yes, no)) = self.else_arms(pc + 2, dest, exit, depth + 1, loop_exit) {
                Stmt::If(cond, yes, no)
              } else {
                // Nested edges can still need the final jump to identify their join.
                self.graph_budget = budget;
                Stmt::If(
                  cond,
                  self.region(pc + 2, dest, depth + 1, loop_exit)?,
                  Vec::new(),
                )
              }
            }
            Some(exit) if exit > dest && exit <= end && Some(exit) != loop_exit => {
              next = exit;
              let (yes, no) = self.else_arms(pc + 2, dest, exit, depth + 1, loop_exit)?;
              Stmt::If(cond, yes, no)
            }
            _ => Stmt::If(
              cond,
              self.region(pc + 2, dest, depth + 1, loop_exit)?,
              Vec::new(),
            ),
          }
        }
        28 | 29 => {
          let (callee, arguments, results) = match instruction.operation {
            Operation::Call {
              callee,
              arguments,
              results,
            } => (callee, arguments, Some(results)),
            Operation::TailCall { callee, arguments } => (callee, arguments, None),
            _ => return None,
          };
          let mut call = Expr::Call(Box::new(Reg(callee)), values(arguments)?, callee);
          let frame_width = match arguments.count {
            Arity::Fixed(count) => count + 1,
            Arity::Open => 0,
          };
          let fixed_results = match results {
            Some(Arity::Fixed(count)) => count,
            _ => 0,
          };
          let frame = range(callee, callee + frame_width);
          if self.optimization == OptimizationLevel::Roundtrip
            && fixed_results > 1
            && frame_width > 1
            && frame & self.all_captures != Registers::EMPTY
            && self.live_at(next) & frame & !range(callee, callee + fixed_results)
              == Registers::EMPTY
          {
            if let (Some(first), Some(index)) = (
              pc.checked_sub(frame_width),
              body.len().checked_sub(frame_width),
            ) {
              // Preserve the call frame before a following branch captures
              // its results or reuses one of its argument slots.
              let setup = &body[index..];
              let staged = setup
                .iter()
                .zip(callee..callee + frame_width)
                .all(|(stmt, slot)| {
                  matches!(stmt, Stmt::Set(to, from)
                  if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [_]) if *dst == slot))
                });
              if staged
                && assignment_origins
                  .binary_search_by_key(&index, |&(at, _)| at)
                  .is_ok_and(|origin| assignment_origins[origin].1 == first)
                && frame & self.captured_at(first) == Registers::EMPTY
                && !self.has_external_entry(first, next)
              {
                if let Some((value, written)) = self.inline_operand(first, pc, call.clone(), depth)
                {
                  if written == frame {
                    call = value;
                    body.truncate(index);
                    offsets.retain(|&head, _| head <= first);
                    table_origins.retain(|_, (at, _)| *at < index);
                    assignment_origins.retain(|&(at, _)| at <= index);
                  }
                }
              }
            }
          }
          match results {
            None => {
              let Exit::TailCall { resume } = instruction.exit else {
                return None;
              };
              if resume < end
                && matches!(
                  self.graph.lift(resume).ok().map(|i| i.operation),
                  Some(Operation::Return(Values {
                    count: Arity::Open,
                    ..
                  }))
                )
              {
                next = resume + 1;
              }
              Stmt::Return {
                base: Some(callee),
                values: vec![Expr::Spread(Box::new(call))],
              }
            }
            Some(Arity::Open) => {
              open = Some((callee, call));
              assignment_end = (next, body.len());
              pc = next;
              continue;
            }
            Some(Arity::Fixed(0)) => Stmt::Call {
              base: callee,
              expression: call,
            },
            Some(Arity::Fixed(count)) => Stmt::Set(regs(callee, count), vec![call]),
          }
        }
        30 => {
          let Operation::Return(returned) = instruction.operation else {
            return None;
          };
          let a = returned.first;
          let single = returned.count == Arity::Fixed(1);
          // Keep an assignment that used higher operands before writing a
          // local. An inline return would release that local's slot.
          let updated_local = self.optimization == OptimizationLevel::Roundtrip
            && single
            && pc
              .checked_sub(1)
              .is_some_and(|prev| self.write_inputs_above(prev, a) != Registers::EMPTY);
          let entry_local = single
            && entry_local_slots(self.f, self.optimization).contains(a)
            && match body.last() {
              Some(Stmt::Set(to, from)) => {
                matches!((to.as_slice(), from.as_slice()),
                ([Reg(dst)], [Reg(src)]) if *dst == a && *src > a)
                  || matches!(to.as_slice(), [Expr::Field(table, _)] if matches!(table.as_ref(), Reg(receiver) if *receiver == a))
              }
              _ => false,
            };
          Stmt::Return {
            base: Some(a),
            values: if updated_local || entry_local {
              vec![Expr::RetainedLocal(a)]
            } else {
              values(returned)?
            },
          }
        }
        32 => {
          let latch = instruction.exit.jump()?;
          let (op, reg, _, _, _) = self.ins(latch)?;
          if latch <= pc || latch >= end || op != 31 || reg != a || self.target(latch)? != pc + 1 {
            return None;
          }
          next = latch + 1;
          let (loop_body, captures) =
            self.for_body(pc + 1, latch, latch + 1, slot(a + 3), depth + 1)?;
          Stmt::For(a + 3, regs(a, 3), loop_body, captures)
        }
        34 => {
          let Operation::List {
            table,
            block,
            values: entries,
          } = instruction.operation
          else {
            return None;
          };
          let list = Stmt::List(
            table,
            block.checked_sub(1)?.checked_mul(FIELDS_PER_SETLIST)?,
            values(entries)?,
          );
          // A sibling scope can capture these registers without exposing
          // their contents while this constructor is being evaluated.
          // Finish the frame before the enclosing scope combines its captures.
          let candidate = table_origins.get(&a).and_then(|&(index, first)| {
            if next > end
              || matches!(entries.count, Arity::Fixed(count) if count > FIELDS_PER_SETLIST)
              || body.get(index)?.table_destination()? != a
            {
              return None;
            }
            let constructor = crate::simplify::constructor_frame(
              a,
              &body[index..],
              Some(&list),
              self.live_at(next),
              self.captured_at(first) | self.captured_at(pc),
              &self.f.constants,
            )?;
            (!self.has_external_entry(first, next)).then_some((index, first, constructor))
          });
          candidate.map_or(list, |(index, first, constructor)| {
            completed_constructor = true;
            body.truncate(index);
            offsets.retain(|&head, _| head <= first);
            table_origins.retain(|_, (at, _)| *at <= index);
            assignment_origins.retain(|&(at, _)| at <= index);
            constructor
          })
        }
        35 => {
          let Operation::Close(a) = instruction.operation else {
            return None;
          };
          let closes = self.all_captures & !Registers::below(a);
          // Keep a branch-local constructor's explicit close at the join.
          // Its register may have held temporaries before the table existed.
          let ends_lexical_arm = self.optimization == OptimizationLevel::Roundtrip
            && next == end
            && closes == slot(a)
            && match self.ins(next) {
              Some((30, _, 1, _, _))
                if next + 1 == self.f.code.len()
                  && body.first().and_then(Stmt::local_initializer) == Some(slot(a)) =>
              {
                true
              }
              Some((30, ..)) => {
                self.dead_from(vec![(next, closes)])
                  && body.iter().any(|stmt| stmt.table_destination() == Some(a))
              }
              _ => false,
            };
          if closes == Registers::EMPTY
            || (self.ins(next).is_some_and(|i| i.0 == 30) && !ends_lexical_arm)
          {
            pc = next;
            continue;
          }
          Stmt::Close {
            slots: closes,
            pc,
            base: a,
            live_after: self.live_at(next),
            kind: CloseKind::Scope(Registers::EMPTY),
          }
        }
        36 => {
          let Operation::Closure {
            target,
            prototype,
            bindings,
          } = instruction.operation
          else {
            return None;
          };
          let captures = bindings
            .iter()
            .map(|binding| match binding.ok()? {
              Capture::Local(index) if r(index) => Some(Capture::Local(index)),
              Capture::Up(index) if index < self.f.signature[0] as usize => {
                Some(Capture::Up(index))
              }
              _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
          Stmt::Set(
            vec![Reg(target)],
            vec![Expr::Closure {
              base: target,
              prototype,
              captures,
              recursive_declaration: false,
            }],
          )
        }
        37 => {
          let Operation::Vararg(results) = instruction.operation else {
            return None;
          };
          match results.count {
            Arity::Open => {
              open = Some((results.first, Expr::Varargs));
              assignment_end = (next, body.len());
              pc = next;
              continue;
            }
            Arity::Fixed(0) => {
              pc = next;
              continue;
            }
            Arity::Fixed(count) => Stmt::Set(regs(results.first, count), vec![Expr::Varargs]),
          }
        }
        _ => return None,
      };
      if next > end {
        return None;
      }
      let mut stmt = if self.optimization == OptimizationLevel::Roundtrip {
        let single_literal = op == 1 || op == 2 && c == 0 || op == 3 && a == b;
        if single_literal && self.releases_literal_slot(pc, end, a) {
          Stmt::Locals(slot(a), vec![stmt], LocalScopeEnd::BeforeReuse)
        } else if (single_literal
          && (self.guard_reserves_literal_slot(pc, end, a)
            || self.condition_reserves_slot(pc, end, a)
            || self.lower_guard_reserves_slot(pc, end, a)
            || self.calls_reserve_literal_slot(pc, end, a)
            || self.literal_after_call_copy(pc, a)
            || self.arithmetic_reassigns_below_literal(pc, end, a)))
          || (op == 3
            && ((a < b
              && (self.call_reassigns_nil_group(pc, end, a, b)
                || self.field_store_reuses_slot_above_nil_group(pc, end, a, b)))
              || self.closures_reserve_nil_group(pc, end, a, b)))
        {
          let Stmt::Set(to, mut values) = stmt else {
            unreachable!();
          };
          Stmt::Set(
            to,
            vec![Expr::RetainedLiteral(Box::new(values.pop().unwrap()))],
          )
        } else {
          stmt
        }
      } else {
        stmt
      };
      if self.optimization == OptimizationLevel::Roundtrip && matches!(op, 7..=9) {
        if self
          .retain_discarded_assignment_values(pc, end, &mut body, &mut stmt)
          .is_some()
        {
          assignment_origins.clear();
          table_origins.retain(|_, (at, _)| *at < body.len());
        }
      }
      let returns = matches!(stmt, Stmt::Return { .. });
      let terminates = returns || matches!(stmt, Stmt::Break);
      let raw_setup = (operand_setup || completed_constructor) && matches!(stmt, Stmt::Set(..));
      let raw_assignment = self.optimization == OptimizationLevel::Roundtrip && raw_setup;
      self.push_statement(&mut body, stmt, next, end);
      if raw_assignment
        && matches!(op, 0 | 7..=9)
        && matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Reg(_)]))
      {
        let (following, reads, constant_stores) = self.assignment_successor(next, end);
        let eligible = |base: &usize| reads & !Registers::below(*base) == Registers::EMPTY;
        let reused = (following < end)
          .then(|| {
            // The next assignment can prepare a field operand in the
            // same frame even when no stores separate the assignments.
            self
              .assignment_reuse_base(following, end, false)
              .or_else(|| self.prepared_assignment_base(following, end))
              .or_else(|| self.guarded_assignment_reuse_base(following, end))
          })
          .flatten()
          .filter(eligible);
        let ordered_stores = || {
          // Without a following allocation, register-valued stores may
          // still be consuming earlier results of this same assignment.
          constant_stores
            .then(|| self.terminal_assignment_base(pc, following, end))
            .flatten()
            .or_else(|| {
              if following >= end {
                return None;
              }
              self
                .assignment_reuse_base(following, end, true)
                .or_else(|| self.prepared_assignment_base(following, end))
                .or_else(|| match self.ins(following)? {
                  (36, base, ..) => Some(base),
                  _ => None,
                })
            })
            .filter(eligible)
        };
        if let Some(base) = reused.or_else(ordered_stores) {
          if let Some((start, stores)) =
            reused.and_then(|base| crate::simplify::retained_staged_stores(&body, base))
          {
            if let Ok(origin) = assignment_origins.binary_search_by_key(&start, |&(index, _)| index)
            {
              if !self.has_external_entry(assignment_origins[origin].1, next) {
                for stmt in &mut body[stores..] {
                  let Stmt::Set(_, values) = stmt else {
                    unreachable!();
                  };
                  if let [Reg(source)] = values.as_mut_slice() {
                    values[0] = Expr::RetainedLocal(*source);
                  }
                }
              }
            }
          }
          let at_entry = assignment_origins.first() == Some(&(0, 0))
            && base >= self.f.signature[1] as usize + usize::from(self.f.signature[2] & 4 != 0);
          if let Some((start, assignment)) = crate::simplify::parallel_assignment(
            &body,
            base,
            at_entry,
            || (self.live_at(next), self.captured_at(pc)),
            &self.f.constants,
          ) {
            if let Ok(origin) = assignment_origins.binary_search_by_key(&start, |&(index, _)| index)
            {
              let first = assignment_origins[origin].1;
              // A key can already be interned by a test in an enclosing
              // branch, outside the statements lifted for this arm.
              if !self.has_external_entry(first, next)
                && match &assignment {
                  Stmt::Set(targets, values) => {
                    let references = self.first_constant_references();
                    (reused.is_some() || self.reversed_assignment_names(first, next))
                      && crate::simplify::assignment_constants_in_order(
                        &body[..start],
                        targets,
                        values,
                        &self.f.constants,
                        |index| references.get(index).is_some_and(|&pc| pc < first),
                      )
                  }
                  Stmt::Locals(..) => reused.is_some(),
                  _ => unreachable!(),
                }
              {
                // These LOADNIL writes supplied assignment operands.
                // Their slots do not reserve locals in sibling regions.
                self
                  .assignment_nils
                  .extend((first..next).filter(|&at| self.f.code[at] & 63 == 3));
                body.truncate(start);
                body.push(assignment);
                table_origins.retain(|_, (at, _)| *at < start);
                if first == 0 {
                  self.entry_assignment_base = Some(base);
                }
                assignment_origins.clear();
              }
            }
          }
        }
      }
      if !raw_assignment {
        assignment_origins.clear();
      }
      if !raw_setup && op != 34 {
        table_origins.clear();
      }
      assignment_end = (next, body.len());
      pc = next;
      if returns && self.optimization == OptimizationLevel::Roundtrip {
        let terminal_end = pc;
        let mut recovered = false;
        while !offsets.is_empty() {
          // An outer loop may share the inner loop's entry. Try each
          // latch within this region until its condition fits the frame.
          // When a while encloses a repeat with the same entry, first
          // recover the until test so its locals can leave scope there.
          let conditional = |latch: usize| {
            latch > 0
              && self
                .ins(latch - 1)
                .is_some_and(|ins| matches!(ins.0, 23..=26))
          };
          let (tests, jumps): (Vec<_>, Vec<_>) = (pc..end)
            .rev()
            .filter(|&latch| self.ins(latch).is_some_and(|ins| ins.0 == 22))
            .partition(|&latch| conditional(latch));
          let repeated = tests.into_iter().chain(jumps).find_map(|latch| {
            let head = self.target(latch)?;
            let &index = offsets.get(&head)?;
            let repeated =
              self.loop_after_terminal(&mut body, index, head, terminal_end..pc, latch, depth)?;
            Some((head, latch + 1, repeated))
          });
          let Some((head, exit, repeated)) = repeated else {
            break;
          };
          body.push(repeated);
          offsets.retain(|&offset, _| offset <= head);
          recovered = true;
          let can_exit = self.has_edge(head..terminal_end, exit..self.f.code.len());
          pc = exit;
          if can_exit {
            break;
          }
        }
        if recovered {
          continue;
        }
      }
      if terminates {
        // The region has a single entry. Other branches entering later
        // instructions are lifted separately by the enclosing region.
        break;
      }
    }
    open.is_none().then_some((body, pc))
  }
}

//! Raise recovered loop regions into statements.
use super::guards::{self, join_predicates, MAX_GUARD_SETUP};
use super::lowering::{
  LowerRegion, LowerRetainedRange, RegionBounds, RegionInput, RegionOutput, RetainDeadBlock,
};
use super::{
  binary, has_free_break, negate, regs, retained_repeat_test_base, ConditionalScope, Expr,
  IterationCaptures, Lift, OptimizationLevel, Stmt,
};
use crate::bytecode::Operation;
use crate::pass::Transform;
use crate::registers::{range, Registers};
use crate::structure::{
  GuardExpr, IteratorKind, IteratorRegion, LoopRegion, RepeatExit, RepeatRegion, WhileRegion,
};
use std::{collections::BTreeMap, ops::Range};

pub(super) enum LoopEntry {
  Lifted {
    statement: Stmt,
    continuation: usize,
  },
  Walk {
    remember_head: bool,
  },
}

pub(super) struct LiftLoopEntry;

pub(super) struct LoopEntryInput<'state, 'code> {
  pub lift: &'state mut Lift<'code>,
  pub head: usize,
  pub bounds: &'state RegionBounds,
  pub waiting_for_open_values: bool,
}

impl Transform<LoopEntryInput<'_, '_>> for LiftLoopEntry {
  type Output = Option<LoopEntry>;

  fn apply(&self, input: LoopEntryInput<'_, '_>) -> Self::Output {
    let LoopEntryInput {
      lift,
      head,
      bounds,
      waiting_for_open_values,
    } = input;
    let RegionBounds { end, depth, .. } = *bounds;
    if !waiting_for_open_values {
      if let Some((statement, continuation)) = lift.raise_loop_at(head, end, depth + 1) {
        return Some(LoopEntry::Lifted {
          statement,
          continuation,
        });
      }
    }
    let latch = lift.loop_headers().get(&head).copied();
    if !waiting_for_open_values && lift.graph_budget.is_some() {
      if let Some(latch) = latch.filter(|&latch| latch < end && lift.is_jump(latch)) {
        let continuation = latch + 1;
        if lift.unconditional_back_edge(latch) == Some(head) {
          let statement = lift.lift_while_latch(head, latch, depth)?;
          return Some(LoopEntry::Lifted {
            statement,
            continuation,
          });
        }
        if latch > head && lift.has_latch_test(latch) {
          let statement = lift.lift_repeat_latch(head, latch, depth)?;
          return Some(LoopEntry::Lifted {
            statement,
            continuation,
          });
        }
      }
    }
    Some(LoopEntry::Walk {
      remember_head: latch.is_some(),
    })
  }
}

struct LiftLoopRegion;

impl Transform<(&mut Lift<'_>, LoopRegion, usize)> for LiftLoopRegion {
  type Output = Option<Stmt>;

  fn apply(&self, (lift, region, depth): (&mut Lift<'_>, LoopRegion, usize)) -> Self::Output {
    lift.try_lift_loop(|lift| match region {
      LoopRegion::Iterator(region) => lift.raise_iterator(region, depth),
      LoopRegion::Repeat(region) => lift.raise_repeat(region, depth),
      LoopRegion::While(region) => lift.raise_while(region, depth),
    })
  }
}

struct FoldSharedLoopBreak;

impl Transform<(&mut Expr, &mut [Stmt])> for FoldSharedLoopBreak {
  type Output = ();

  fn apply(&self, (condition, body): (&mut Expr, &mut [Stmt])) {
    if let [Stmt::If(stop, yes, no), ..] = body {
      if matches!(yes.as_slice(), [Stmt::Break]) && no.is_empty() {
        let entry = std::mem::replace(condition, Expr::Bool(true));
        let stop_on_entry = guards::invert_guard(entry);
        *stop = binary("or", stop_on_entry, std::mem::replace(stop, Expr::Nil));
      }
    }
  }
}

impl Lift<'_> {
  pub(super) fn fold_iterator_before_capture(
    &self,
    head: usize,
    end: usize,
    setup: &mut Vec<Stmt>,
    iterator: &mut Stmt,
  ) -> Option<()> {
    let Stmt::Each(first, _, inputs, body, _) = iterator else {
      return None;
    };
    let base = first.checked_sub(3)?;
    let call = head.checked_sub(1)?;
    let slots = range(base, *first);
    // A later closure can reserve the same slots after the loop has exited.
    if self.optimization != OptimizationLevel::Roundtrip
      || self.all_captures & slots == Registers::EMPTY
      || (self.live_at(end) | self.captured_at(head)) & slots != Registers::EMPTY
      || !matches!(self.ins(call), Some((28, callee, _, 4, _)) if callee == base)
      || self.has_external_entry(call, head + 1)
      || body
        .iter()
        .any(|stmt| stmt.free_registers() & slots != Registers::EMPTY)
    {
      return None;
    }
    let init @ Stmt::Set(_, values) = setup.last()? else {
      return None;
    };
    let [value @ (Expr::Call(..) | Expr::Method(..))] = values.as_slice() else {
      return None;
    };
    if init.local_initializer() != Some(slots) {
      return None;
    }
    *inputs = vec![Expr::Spread(Box::new(value.clone()))];
    setup.pop();
    Some(())
  }

  fn lift_while_latch(&mut self, head: usize, latch: usize, depth: usize) -> Option<Stmt> {
    let exit = latch + 1;
    let mut body = self.region(head, latch, depth + 1, Some(exit))?;
    let scope = self.conditional_scope(&mut body, head, latch, exit);
    let has_entry_break = (self.optimization == OptimizationLevel::Roundtrip
      || scope.as_ref().is_some_and(|scope| scope.closes_after_test))
      && self.next_guard_test(head, latch).is_some_and(|test| {
        self.target(test + 1) == Some(test + 3)
          && self.is_jump(test + 2)
          && self.target(test + 2) == Some(exit)
      });
    Some(while_loop(body, scope, has_entry_break))
  }

  fn lift_repeat_latch(&mut self, head: usize, latch: usize, depth: usize) -> Option<Stmt> {
    let exit = latch + 1;
    let condition = self.predicate(latch - 1)?;
    let RegionOutput {
      statements: mut body,
      continuation: after,
    } = LowerRegion.apply(RegionInput {
      lift: self,
      start: head,
      end: latch - 1,
      depth: depth + 1,
      loop_exit: Some(exit),
    })?;
    if self.optimization == OptimizationLevel::Roundtrip
      && after < latch - 1
      && matches!(body.last(), Some(Stmt::Return { .. } | Stmt::Break))
    {
      if let Some(repeated) =
        self.loop_after_terminal(&mut body, 0, head, after..after, latch, depth)
      {
        return Some(repeated);
      }
    }
    RetainDeadBlock {
      next: after,
      end: latch - 1,
      depth: depth + 1,
      loop_exit: Some(exit),
    }
    .apply((self, &mut body));
    let scope = self.conditional_scope(&mut body, head, latch - 1, exit);
    let base = retained_repeat_test_base(&condition);
    Some(Stmt::Repeat(body, condition, scope, base))
  }

  pub(super) fn recover_terminal_loops(
    &mut self,
    body: &mut Vec<Stmt>,
    heads: &mut BTreeMap<usize, usize>,
    terminal_end: usize,
    bounds: &RegionBounds,
  ) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let mut continuation = terminal_end;
    while !heads.is_empty() {
      let Some((head, exit, repeated)) =
        self.try_terminal_latches(body, heads, terminal_end..continuation, bounds)
      else {
        break;
      };
      body.push(repeated);
      heads.retain(|&entry, _| entry <= head);
      continuation = exit;
      if self.has_edge(head..terminal_end, exit..self.f.code.len()) {
        break;
      }
    }
    (continuation > terminal_end).then_some(continuation)
  }

  fn try_terminal_latches(
    &mut self,
    body: &mut Vec<Stmt>,
    heads: &BTreeMap<usize, usize>,
    hidden: Range<usize>,
    bounds: &RegionBounds,
  ) -> Option<(usize, usize, Stmt)> {
    // An outer while may share the repeat's entry. Try the tested latches
    // first so the repeat can finish its own lexical scope at the test.
    let (tested, unconditional): (Vec<_>, Vec<_>) = (hidden.end..bounds.end)
      .rev()
      .filter_map(|pc| {
        let instruction = self.graph.lift(pc).ok()?;
        if !matches!(instruction.operation, Operation::Jump) {
          return None;
        }
        let head = instruction.exit.jump()?;
        Some((head, pc, *heads.get(&head)?))
      })
      .partition(|&(_, latch, _)| self.has_latch_test(latch));
    tested
      .into_iter()
      .chain(unconditional)
      .find_map(|(head, latch, index)| {
        let statement =
          self.loop_after_terminal(body, index, head, hidden.clone(), latch, bounds.depth)?;
        Some((head, latch + 1, statement))
      })
  }

  fn is_jump(&self, pc: usize) -> bool {
    self
      .graph
      .lift(pc)
      .is_ok_and(|i| matches!(i.operation, Operation::Jump))
  }

  fn has_latch_test(&self, latch: usize) -> bool {
    latch.checked_sub(1).is_some_and(|test| {
      self
        .graph
        .lift(test)
        .is_ok_and(|i| matches!(i.operation, Operation::Test(_)))
    })
  }

  fn raise_loop_at(&mut self, entry: usize, end: usize, depth: usize) -> Option<(Stmt, usize)> {
    if let Some(latch) = self.retained_while_latch(entry, end) {
      if let Some(stmt) = self.try_lift_loop(|lift| lift.lift_while_latch(entry, latch, depth)) {
        return Some((stmt, latch + 1));
      }
    }
    let count = self.loop_regions.get(&entry)?.len();
    for index in 0..count {
      let plan = &self.loop_regions[&entry][index];
      let continuation = plan.continuation();
      if continuation <= end {
        let plan = plan.clone();
        if let Some(stmt) = LiftLoopRegion.apply((self, plan, depth)) {
          return Some((stmt, continuation));
        }
      }
    }
    None
  }

  fn retained_while_latch(&self, head: usize, end: usize) -> Option<usize> {
    // Lua threads the failed break test back to the loop head and keeps
    // the unconditional latch after the break, even with no incoming edge.
    let latch = *self.loop_headers().get(&head)?;
    let test_jump = latch.checked_sub(2)?;
    (self.optimization == OptimizationLevel::Roundtrip
      && latch < end
      && head < test_jump
      && self.unconditional_back_edge(latch) == Some(head)
      && self.has_latch_test(test_jump)
      && self.target(test_jump) == Some(head)
      && self.is_jump(latch - 1)
      && self.target(latch - 1) == Some(latch + 1)
      && !self.has_external_entry(head, latch + 1))
    .then_some(latch)
  }

  pub(super) fn iterator_continuation(&self, entry: usize) -> Option<usize> {
    self
      .loop_regions
      .get(&entry)?
      .iter()
      .find_map(|region| match region {
        LoopRegion::Iterator(iterator) => Some(iterator.continuation),
        _ => None,
      })
  }

  fn raise_iterator(&mut self, region: IteratorRegion, depth: usize) -> Option<Stmt> {
    let first = region.base + 3;
    let count = match region.kind {
      IteratorKind::Numeric => 1,
      IteratorKind::Generic { count } => count,
    };
    if first + count > usize::from(self.f.signature[3]) {
      return None;
    }
    let bindings = range(first, first + count);
    let mut body = self.region(
      region.body.start,
      region.body.end,
      depth,
      Some(region.continuation),
    )?;
    if self.optimization == OptimizationLevel::Roundtrip {
      if let Some(reserved) =
        self.iteration_reserves_nil(region.body.start, region.body.end, bindings)
      {
        if let Some(Stmt::Set(_, values)) = body
          .first_mut()
          .filter(|stmt| stmt.local_initializer() == Some(reserved))
        {
          if let [value @ Expr::Nil] = values.as_mut_slice() {
            *value = Expr::RetainedInitializer(Box::new(Expr::Nil));
          }
        }
      }
    }
    let mut captures = self.iteration_captures(
      &mut body,
      region.body.clone(),
      region.continuation,
      region.base,
      bindings,
    );
    let candidates = self.all_captures & !Registers::below(first + count);
    if self.optimization == OptimizationLevel::Roundtrip && candidates != Registers::EMPTY {
      // A capture elsewhere cannot hold these slots open in this loop.
      // Recover the locals above the controls inside the loop body.
      captures.reusable = candidates
        & !(self.live_at(region.entry)
          | self.live_at(region.continuation)
          | captures.carried
          | self.graph.captures_in(region.body));
    }
    let controls = regs(region.base, 3);
    Some(match region.kind {
      IteratorKind::Numeric => Stmt::For(first, controls, body, captures),
      IteratorKind::Generic { count } => Stmt::Each(first, count, controls, body, captures),
    })
  }

  fn try_lift_loop(&mut self, raise: impl FnOnce(&mut Self) -> Option<Stmt>) -> Option<Stmt> {
    let saved_budget = self.graph_budget;
    let saved_nils = std::mem::take(&mut self.assignment_nils);
    let saved_base = self.entry_assignment_base;
    let statement = raise(self);
    if statement.is_some() {
      self.assignment_nils.extend(saved_nils);
    } else {
      self.graph_budget = saved_budget;
      self.assignment_nils = saved_nils;
      self.entry_assignment_base = saved_base;
    }
    statement
  }

  fn raise_repeat(&mut self, region: RepeatRegion, depth: usize) -> Option<Stmt> {
    let (start, first) = region.condition.first_operand();
    if matches!(
      (&region.condition, region.exit),
      (GuardExpr::Test { .. }, RepeatExit::Direct)
    ) {
      let condition = self.predicate(first)?;
      let mut body = self.complete_loop_range(region.entry, first, depth, region.continuation)?;
      let scope = self.conditional_scope(&mut body, region.entry, first, region.continuation);
      let base = retained_repeat_test_base(&condition);
      return Some(Stmt::Repeat(body, condition, scope, base));
    }
    // The first condition block can still contain the end of the body.
    // Choose a suffix whose producers can all move into its predicate.
    for operand in start.max(first.saturating_sub(MAX_GUARD_SETUP))..=first {
      if self.graph.at(operand).is_some() {
        if let Some(stmt) = self.try_lift_loop(|lift| lift.raise_repeat_at(&region, operand, depth))
        {
          return Some(stmt);
        }
      }
    }
    None
  }

  fn raise_repeat_at(
    &mut self,
    region: &RepeatRegion,
    operand: usize,
    depth: usize,
  ) -> Option<Stmt> {
    let mut base = None;
    let first = region.condition.first_test();
    let condition = raise_guard(&region.condition, &mut |start, test| {
      let start = if test == first { operand } else { start };
      let (predicate, written) = self.inline_guard_operand(start, test, depth)?;
      if let Some(slot) = (0..256).find(|&slot| written.contains(slot)) {
        if base.is_some_and(|base| base != slot) {
          return None;
        }
        base = Some(slot);
      }
      Some(predicate)
    })?;
    let (condition, base) = self.finish_repeat_test(condition, base)?;
    let mut body = self.complete_loop_range(region.entry, operand, depth, region.continuation)?;
    match region.exit {
      RepeatExit::Direct => {
        let scope = self.conditional_scope(&mut body, region.entry, operand, region.continuation);
        Some(Stmt::Repeat(body, condition, scope, base))
      }
      RepeatExit::Close {
        done,
        restart,
        latch,
      } => {
        // Keep both closes visible for iteration scope recovery.
        let done = self.complete_loop_range(done, restart, depth, region.continuation)?;
        body.push(Stmt::If(condition, done, Vec::new()));
        body.extend(self.complete_loop_range(restart, latch, depth, region.continuation)?);
        let scope = self.conditional_scope(&mut body, region.entry, latch, region.continuation);
        Some(Stmt::While(Vec::new(), Expr::Bool(true), body, scope))
      }
    }
  }

  fn raise_while(&mut self, region: WhileRegion, depth: usize) -> Option<Stmt> {
    let first = region.condition.first_test();
    let initial = match region.condition {
      GuardExpr::Test { .. } => self.predicate(first)?,
      GuardExpr::Join(..) => self.branch_predicate(first)?,
    };
    let mut condition = raise_guard(&region.condition, &mut |start, test| {
      if test == first {
        Some(initial.clone())
      } else {
        self
          .inline_guard_operand(start, test, depth)
          .map(|(predicate, _)| predicate)
      }
    })?;
    let mut setup = self.complete_loop_range(region.entry, first, depth, region.continuation)?;
    if has_free_break(&setup) {
      return None;
    }
    if let Some((yes, rest)) = self.while_else_break(&region, depth) {
      setup.push(Stmt::If(condition, yes, vec![Stmt::Break]));
      setup.extend(rest);
      let scope =
        self.conditional_scope(&mut setup, region.entry, region.latch, region.continuation);
      return Some(Stmt::While(Vec::new(), Expr::Bool(true), setup, scope));
    }
    let mut body =
      self.complete_loop_range(region.body, region.latch, depth, region.continuation)?;
    let scope = self.conditional_scope(&mut body, region.entry, region.latch, region.continuation);
    // A close boundary can keep the condition's operand frame separate
    // from the locals captured in the rest of the iteration.
    if region.shared_entry_break && scope.is_none() {
      FoldSharedLoopBreak.apply((&mut condition, body.as_mut_slice()));
    }
    Some(Stmt::While(setup, condition, body, scope))
  }

  fn while_else_break(
    &mut self,
    region: &WhileRegion,
    depth: usize,
  ) -> Option<(Vec<Stmt>, Vec<Stmt>)> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    // A retained else break identifies an if in the loop body, even
    // when the failed entry test jumps straight to the enclosing exit.
    let budget = self.graph_budget;
    let (join, yes) = self.terminal_else_break(
      region.body,
      region.latch,
      region.continuation,
      depth + 1,
      |target| target,
    )?;
    if let Some(rest) = self.complete_loop_range(join, region.latch, depth, region.continuation) {
      return Some((yes, rest));
    }
    self.graph_budget = budget;
    None
  }

  fn complete_loop_range(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    continuation: usize,
  ) -> Option<Vec<Stmt>> {
    let RegionOutput {
      statements: body,
      continuation: after,
    } = LowerRegion.apply(RegionInput {
      lift: self,
      start,
      end,
      depth,
      loop_exit: Some(continuation),
    })?;
    (after == end).then_some(body)
  }

  fn loop_after_terminal(
    &mut self,
    body: &mut Vec<Stmt>,
    index: usize,
    head: usize,
    continuation: Range<usize>,
    latch: usize,
    depth: usize,
  ) -> Option<Stmt> {
    let exit = latch + 1;
    let after = continuation.end;
    if self.has_external_entry(head, exit)
      || self.has_edge(head..continuation.start, continuation.start..exit)
    {
      return None;
    }
    // Find the earliest suffix entirely consumed by the until test.
    // Any preceding instructions remain in the repeat's lexical body.
    let scope = |lift: &Self, body: &mut Vec<Stmt>| {
      lift.conditional_scope(body, head, latch, exit).or_else(|| {
        // A nested loop can close its own captures before this loop's
        // latch. Preserve the bindings open at this entry independently.
        (lift.all_captures != Registers::EMPTY).then(|| ConditionalScope {
          first_local: lift.f.signature[1] as usize + usize::from(lift.f.signature[2] & 4 != 0),
          captures: IterationCaptures {
            lexical: Registers::EMPTY,
            carried: lift.captured_at(head),
            reusable: Registers::EMPTY,
            live_at_exit: lift.live_at(exit),
          },
          closes_after_test: false,
        })
      })
    };
    if self.unconditional_back_edge(latch) == Some(head) {
      let suffix = LowerRetainedRange.apply(RegionInput {
        lift: self,
        start: after,
        end: latch,
        depth: depth + 1,
        loop_exit: Some(exit),
      })?;
      let mut repeated = body.split_off(index);
      repeated.extend(suffix);
      let scope = scope(self, &mut repeated);
      return Some(Stmt::While(Vec::new(), Expr::Bool(true), repeated, scope));
    }
    for start in after..latch {
      let budget = self.graph_budget;
      let recovered = self
        .repeat_condition(start, head, latch, depth + 1)
        .and_then(|(condition, base)| {
          let suffix = LowerRetainedRange.apply(RegionInput {
            lift: self,
            start: after,
            end: start,
            depth: depth + 1,
            loop_exit: Some(exit),
          })?;
          let mut repeated = body.split_off(index);
          repeated.extend(suffix);
          let scope = scope(self, &mut repeated);
          Some(Stmt::Repeat(repeated, condition, scope, base))
        });
      if recovered.is_some() {
        return recovered;
      }
      self.graph_budget = budget;
    }
    None
  }
}

// A loop with several back edges can still have one entry condition.
// Peel its first break guard, keeping any receiver or call setup inside
// the loop so it runs again on every iteration.
fn while_loop(mut body: Vec<Stmt>, scope: Option<ConditionalScope>, has_entry_break: bool) -> Stmt {
  fn break_guard(stmt: &Stmt) -> Option<Expr> {
    let Stmt::If(test, yes, no) = stmt else {
      return None;
    };
    let (test, arm) = match (&yes[..], &no[..]) {
      ([inner], []) => (test.clone(), inner),
      ([], [inner]) => (negate(test.clone()), inner),
      _ => return None,
    };
    if matches!(arm, Stmt::Break) {
      Some(test)
    } else {
      Some(binary("and", test, break_guard(arm)?))
    }
  }
  if let Some(i) = body
    .iter()
    .position(|stmt| !matches!(stmt, Stmt::Set(..) | Stmt::Call { .. }))
    .filter(|_| !has_entry_break)
  {
    if let Some(guard) = break_guard(&body[i]) {
      let rest = &body[i + 1..];
      let captures_a_binding = scope.as_ref().is_some_and(|scope| {
        let private = crate::simplify::captures(rest)
          & crate::simplify::before(rest, Registers::EMPTY, Registers::EMPTY)
          & !(Registers::below(scope.first_local) | scope.captures.carried);
        body[..i].iter().any(|stmt| {
          matches!(stmt, Stmt::Set(to, _) if to.iter().any(|value|
            matches!(value, Expr::Reg(reg) if private.contains(*reg))))
        })
      });
      // An early break may follow the initializer of a local that spans
      // the rest of the body. Keep that initializer in the loop's scope.
      if !captures_a_binding {
        let rest = body.split_off(i + 1);
        body.pop();
        return Stmt::While(body, guards::invert_guard(guard), rest, scope);
      }
    }
  }
  Stmt::While(Vec::new(), Expr::Bool(true), body, scope)
}

fn raise_guard(
  guard: &GuardExpr,
  operand: &mut impl FnMut(usize, usize) -> Option<Expr>,
) -> Option<Expr> {
  match guard {
    GuardExpr::Test { start, test } => operand(*start, *test),
    GuardExpr::Join(op, left, right) => {
      let left = raise_guard(left, operand)?;
      let right = raise_guard(right, operand)?;
      Some(join_predicates(*op, left, right))
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::func::Chunk;
  use crate::pass::Analyze;
  use crate::source::OptimizationLevel;
  use crate::structure::{AnalyzeLoopRegions, ControlFlowGraph};
  use anyhow::Result;
  use mlua::Lua;

  #[test]
  fn raises_a_repeat_from_the_independent_pass_output() -> Result<()> {
    let lua = Lua::new();
    let bytes = lua
      .load(
        r#"
      repeat
        local value = Read()
        if value == nil then break end
        Record(value)
      until value == 0
    "#,
      )
      .into_function()?
      .dump(true);
    let chunk = Chunk::decode(&bytes)?;
    let mut lift = Lift::new(&chunk.main, OptimizationLevel::Roundtrip);
    let plan = AnalyzeLoopRegions
      .analyze(&ControlFlowGraph::build(&lift.graph).unwrap())
      .remove(&0)
      .unwrap()
      .remove(0);
    assert!(lift.loop_regions.is_empty());
    let recovered = LiftLoopRegion.apply((&mut lift, plan, 0));
    assert!(matches!(recovered, Some(Stmt::Repeat(..))), "{recovered:?}");
    Ok(())
  }

  #[test]
  fn raises_a_while_with_separate_setup_and_body_from_the_pass_output() -> Result<()> {
    let bytes = Lua::new()
      .load("while Ready() do Emit() end")
      .into_function()?
      .dump(true);
    let chunk = Chunk::decode(&bytes)?;
    let mut lift = Lift::new(&chunk.main, OptimizationLevel::Roundtrip);
    let plan = AnalyzeLoopRegions
      .analyze(&ControlFlowGraph::build(&lift.graph).unwrap())
      .remove(&0)
      .unwrap()
      .remove(0);
    let recovered = LiftLoopRegion.apply((&mut lift, plan, 0));
    assert!(
      matches!(&recovered, Some(Stmt::While(setup, _, body, _))
        if !setup.is_empty() && !body.is_empty()),
      "{recovered:?}"
    );
    Ok(())
  }

  #[test]
  fn raises_the_planned_compound_test_as_one_while_condition() -> Result<()> {
    let bytes = Lua::new()
      .load("while A() and B() or C() do Emit() end")
      .into_function()?
      .dump(true);
    let chunk = Chunk::decode(&bytes)?;
    let mut lift = Lift::new(&chunk.main, OptimizationLevel::Roundtrip);
    let plan = AnalyzeLoopRegions
      .analyze(&ControlFlowGraph::build(&lift.graph).unwrap())
      .remove(&0)
      .unwrap()
      .remove(0);
    let recovered = LiftLoopRegion.apply((&mut lift, plan, 0));
    assert!(
      matches!(&recovered, Some(Stmt::While(_, Expr::Binary("or", ..), body, _)) if body.len() == 2),
      "{recovered:?}"
    );
    Ok(())
  }
}

//! Raise recovered loop regions into statements.
use super::guards::{join_predicates, MAX_GUARD_SETUP};
use super::{has_free_break, regs, retained_repeat_test_base, Expr, Lift, OptimizationLevel, Stmt};
use crate::registers::range;
use crate::structure::{
  GuardExpr, IteratorKind, IteratorRegion, LoopRegion, RepeatExit, RepeatRegion, WhileRegion,
};

impl Lift<'_> {
  pub(super) fn raise_loop_at(
    &mut self,
    entry: usize,
    end: usize,
    depth: usize,
  ) -> Option<(Stmt, usize)> {
    let count = self.loop_regions.get(&entry)?.len();
    for index in 0..count {
      let plan = &self.loop_regions[&entry][index];
      let continuation = plan.continuation();
      if continuation <= end {
        if let Some(stmt) = self.raise_loop(plan.clone(), depth) {
          return Some((stmt, continuation));
        }
      }
    }
    None
  }

  fn raise_loop(&mut self, region: LoopRegion, depth: usize) -> Option<Stmt> {
    self.try_lift_loop(|lift| match region {
      LoopRegion::Iterator(region) => lift.raise_iterator(region, depth),
      LoopRegion::Repeat(region) => lift.raise_repeat(region, depth),
      LoopRegion::While(region) => lift.raise_while(region, depth),
    })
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
            *value = Expr::RetainedLiteral(Box::new(Expr::Nil));
          }
        }
      }
    }
    let captures = self.iteration_captures(
      &mut body,
      region.body,
      region.continuation,
      region.base,
      bindings,
    );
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
    let condition = raise_guard(&region.condition, &mut |start, test| {
      if test == first {
        Some(initial.clone())
      } else {
        self
          .inline_guard_operand(start, test, depth)
          .map(|(predicate, _)| predicate)
      }
    })?;
    let setup = self.complete_loop_range(region.entry, first, depth, region.continuation)?;
    if has_free_break(&setup) {
      return None;
    }
    let mut body =
      self.complete_loop_range(region.body, region.latch, depth, region.continuation)?;
    let scope = self.conditional_scope(&mut body, region.entry, region.latch, region.continuation);
    Some(Stmt::While(setup, condition, body, scope))
  }

  fn complete_loop_range(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    continuation: usize,
  ) -> Option<Vec<Stmt>> {
    let (body, after) = self.region_with_end(start, end, depth, Some(continuation))?;
    (after == end).then_some(body)
  }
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
  use crate::source::OptimizationLevel;
  use crate::structure::recover_loop_regions;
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
    let plan =
      recover_loop_regions(&crate::structure::ControlFlowGraph::build(&lift.graph).unwrap())
        .remove(&0)
        .unwrap()
        .remove(0);
    assert!(lift.loop_regions.is_empty());
    let recovered = lift.raise_loop(plan, 0);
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
    let plan =
      recover_loop_regions(&crate::structure::ControlFlowGraph::build(&lift.graph).unwrap())
        .remove(&0)
        .unwrap()
        .remove(0);
    let recovered = lift.raise_loop(plan, 0);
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
    let plan =
      recover_loop_regions(&crate::structure::ControlFlowGraph::build(&lift.graph).unwrap())
        .remove(&0)
        .unwrap()
        .remove(0);
    let recovered = lift.raise_loop(plan, 0);
    assert!(
      matches!(&recovered, Some(Stmt::While(_, Expr::Binary("or", ..), body, _)) if body.len() == 2),
      "{recovered:?}"
    );
    Ok(())
  }
}

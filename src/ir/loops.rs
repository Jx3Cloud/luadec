//! Raise recovered loop regions into statements.
use super::{has_free_break, retained_repeat_test_base, Lift, Stmt};
use crate::structure::{LoopRegion, RepeatRegion, WhileRegion};

impl Lift<'_> {
  pub(super) fn raise_loop(&mut self, region: LoopRegion, depth: usize) -> Option<Stmt> {
    let saved_budget = self.graph_budget;
    let saved_nils = std::mem::take(&mut self.assignment_nils);
    let saved_base = self.entry_assignment_base;
    let statement = match region {
      LoopRegion::Repeat(region) => self.raise_repeat(region, depth),
      LoopRegion::While(region) => self.raise_while(region, depth),
    };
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
    let condition = self.predicate(region.condition)?;
    let mut body =
      self.complete_loop_range(region.entry, region.condition, depth, region.continuation)?;
    let scope = self.conditional_scope(
      &mut body,
      region.entry,
      region.condition,
      region.continuation,
    );
    let base = retained_repeat_test_base(&condition);
    Some(Stmt::Repeat(body, condition, scope, base))
  }

  fn raise_while(&mut self, region: WhileRegion, depth: usize) -> Option<Stmt> {
    let condition = self.predicate(region.condition)?;
    let setup =
      self.complete_loop_range(region.entry, region.condition, depth, region.continuation)?;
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
    let plan = recover_loop_regions(&lift.graph)[&0];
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
    let plan = recover_loop_regions(&lift.graph)[&0];
    let recovered = lift.raise_loop(plan, 0);
    assert!(
      matches!(&recovered, Some(Stmt::While(setup, _, body, _))
        if !setup.is_empty() && !body.is_empty()),
      "{recovered:?}"
    );
    Ok(())
  }
}

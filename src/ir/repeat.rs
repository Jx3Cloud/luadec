//! Raise a recovered post-test region into a repeat statement.
use super::{retained_repeat_test_base, Lift, Stmt};
use crate::structure::RepeatRegion;

impl Lift<'_> {
  pub(super) fn raise_repeat(&mut self, region: RepeatRegion, depth: usize) -> Option<Stmt> {
    let condition = self.predicate(region.condition)?;
    let saved_budget = self.graph_budget;
    let saved_nils = std::mem::take(&mut self.assignment_nils);
    let saved_base = self.entry_assignment_base;
    let lifted = self.region_with_end(
      region.entry,
      region.condition,
      depth,
      Some(region.continuation),
    );
    let Some((mut body, after)) = lifted.filter(|(_, after)| *after == region.condition) else {
      self.graph_budget = saved_budget;
      self.assignment_nils = saved_nils;
      self.entry_assignment_base = saved_base;
      return None;
    };
    self.assignment_nils.extend(saved_nils);
    let scope = self.conditional_scope(&mut body, region.entry, after, region.continuation);
    let base = retained_repeat_test_base(&condition);
    Some(Stmt::Repeat(body, condition, scope, base))
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::func::Chunk;
  use crate::source::OptimizationLevel;
  use crate::structure::recover_repeat_regions;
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
    let plan = recover_repeat_regions(&lift.graph)[&0];
    assert!(lift.repeat_regions.is_empty());
    let recovered = lift.raise_repeat(plan, 0);
    assert!(matches!(recovered, Some(Stmt::Repeat(..))), "{recovered:?}");
    Ok(())
  }
}

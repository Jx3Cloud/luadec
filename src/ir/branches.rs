//! Lift verified branch boundaries while preserving lexical arm scopes.
use super::{Expr, Lift, Stmt};
use crate::structure::{BranchElse, BranchRegion};

impl Lift<'_> {
  pub(super) fn raise_branch(
    &mut self,
    plan: BranchRegion,
    depth: usize,
    loop_exit: Option<usize>,
    condition: Expr,
  ) -> Option<Stmt> {
    let then_arm = self.region(plan.then_arm.start, plan.then_arm.end, depth, loop_exit)?;
    let else_arm = match plan.else_arm {
      Some(BranchElse::Lexical(arm)) if arm.is_empty() => vec![Stmt::Empty],
      Some(BranchElse::Lexical(arm)) => self.else_region(arm.start, arm.end, depth, loop_exit)?,
      Some(BranchElse::Shared(arm)) => self.region(arm.start, arm.end, depth, loop_exit)?,
      None => Vec::new(),
    };
    Some(Stmt::If(condition, then_arm, else_arm))
  }
}

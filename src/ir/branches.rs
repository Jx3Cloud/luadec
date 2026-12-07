//! Lift verified branch boundaries while preserving lexical arm scopes.
use super::{binary, negate, Expr, Lift, Stmt};
use crate::bytecode::{RegisterCopy, TestSet};
use crate::structure::{BranchElse, BranchRegion};

impl Lift<'_> {
  pub(super) fn raise_branch(
    &mut self,
    plan: BranchRegion,
    depth: usize,
    loop_exit: Option<usize>,
    condition: Expr,
    retain_copy_source: bool,
  ) -> Option<Stmt> {
    let then_arm = self.region(plan.then_arm.start, plan.then_arm.end, depth, loop_exit)?;
    let mut else_arm = match plan.else_arm {
      Some(BranchElse::Lexical(arm)) if arm.is_empty() => vec![Stmt::Empty],
      Some(BranchElse::Lexical(arm)) => self.else_region(arm.start, arm.end, depth, loop_exit)?,
      Some(BranchElse::Shared(arm)) => self.region(arm.start, arm.end, depth, loop_exit)?,
      None => Vec::new(),
    };
    if let Some(copy) = plan.on_jump_copy {
      else_arm.insert(
        0,
        copy_statement(copy, copy_operand(copy, retain_copy_source)),
      );
    }
    Some(Stmt::If(condition, then_arm, else_arm))
  }

  pub(super) fn raise_test_set(
    &mut self,
    pc: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<(Stmt, usize)> {
    let test = self.test_set_for_lift(pc)?;
    let fall = pc + 2;
    let raw_jump = self.target(pc + 1)?;
    let jump = local_target(raw_jump);
    let copy = test.copy;
    let retain = self.retained_testset_source(pc, jump).is_some();
    let source = copy_operand(copy, retain);
    let sense = test.jump_on_truthy();
    if jump == fall {
      let value = match sense {
        Some(truthy) => binary(
          if truthy { "or" } else { "and" },
          source,
          Expr::Reg(copy.destination),
        ),
        None => source,
      };
      return Some((copy_statement(copy, value), jump));
    }
    let condition = match sense {
      Some(true) => negate(source.clone()),
      Some(false) => source.clone(),
      None => Expr::Bool(false),
    };
    if jump > end && Some(jump) == loop_exit {
      let taken = vec![copy_statement(copy, source), Stmt::Break];
      return Some((Stmt::If(negate(condition), taken, Vec::new()), fall));
    }
    if jump < fall || jump > end {
      return None;
    }

    let allow_shared = self.graph_budget.is_some();
    if jump == raw_jump {
      if let Some(plan) = self.blocks.as_ref().and_then(|blocks| {
        blocks.branch_region(pc..=pc, end, loop_exit, allow_shared, &local_target)
      }) {
        let continuation = plan.continuation;
        let statement = self.raise_branch(plan, depth, loop_exit, condition, retain)?;
        return Some((statement, continuation));
      }
    }

    // Some targets are threaded through an enclosing region. Use its
    // local join and keep the transfer on the edge that takes the jump.
    let join = if allow_shared {
      self
        .forward_join(fall, jump, end, loop_exit, local_target)
        .filter(|&join| !self.cuts_loop(pc, join))
        .unwrap_or(jump)
    } else {
      jump
    };
    let yes = self.region(fall, join, depth, loop_exit)?;
    let mut no = self.region(jump, join, depth, loop_exit)?;
    no.insert(0, copy_statement(copy, source));
    Some((Stmt::If(condition, yes, no), join))
  }

  pub(super) fn test_set_for_lift(&self, pc: usize) -> Option<TestSet> {
    let test = self.graph.test_set(pc)?;
    self
      .blocks
      .as_ref()
      .is_none_or(|blocks| blocks.has_private_test_set_jump(pc))
      .then_some(test)
  }
}

fn copy_operand(copy: RegisterCopy, retain: bool) -> Expr {
  if retain {
    Expr::RetainedLocal(copy.source)
  } else {
    Expr::Reg(copy.source)
  }
}

fn copy_statement(copy: RegisterCopy, value: Expr) -> Stmt {
  Stmt::Set(vec![Expr::Reg(copy.destination)], vec![value])
}

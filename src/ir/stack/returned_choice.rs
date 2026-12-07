//! Retain the local that receives a short-circuit choice before return.

use super::StatementOrigins;
use crate::bytecode::{Exit, Operation};
use crate::ir::{Expr, Lift, Stmt};
use crate::pass::Analyze;

pub(super) struct ReturnedChoiceInput<'state, 'code> {
  pub lift: &'state Lift<'code>,
  pub return_pc: usize,
  pub register: usize,
  pub body: &'state [Stmt],
  pub origins: &'state StatementOrigins,
}

pub(super) struct AnalyzeReturnedChoice;

impl Analyze<ReturnedChoiceInput<'_, '_>> for AnalyzeReturnedChoice {
  type Facts = bool;

  fn analyze(&self, input: ReturnedChoiceInput<'_, '_>) -> bool {
    let ReturnedChoiceInput {
      lift,
      return_pc,
      register,
      body,
      origins,
    } = input;
    let Some((Stmt::Set(targets, values), prefix)) = body.split_last() else {
      return false;
    };
    if !matches!((targets.as_slice(), values.as_slice()),
      ([Expr::Reg(dst)], [Expr::Binary("and" | "or", ..)]) if *dst == register)
    {
      return false;
    }
    let Some(origin) = origins.operand_at(prefix.len()) else {
      return false;
    };
    // The jump can return the copied operand directly from a local that
    // already occupied its slot before the choice was evaluated.
    let copies_before_return = lift
      .graph
      .lift_block(origin.instruction..return_pc)
      .filter_map(Result::ok)
      .any(|instruction| {
        matches!(instruction.operation, Operation::TestSet(test)
          if test.copy.destination == register && test.copy.source > register)
          && instruction
            .exit
            .branch()
            .and_then(|(jump, _)| lift.graph.lift(jump).ok())
            .is_some_and(|jump| jump.exit == Exit::Jump(return_pc))
      });
    copies_before_return
      && prefix
        .iter()
        .rev()
        .take_while(|statement| !matches!(statement, Stmt::Close { base, .. } if register >= *base))
        .any(|statement| {
          statement
            .local_initializer()
            .is_some_and(|slots| slots.contains(register))
        })
  }
}

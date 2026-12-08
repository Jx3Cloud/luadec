//! Recognize branches that compute an operand before the next guard test.

use super::{Expr, Lift, Stmt};
use crate::bytecode::{Arity, Exit, Operation, RegisterValue, Test, Values};
use crate::pass::{Analyze, Transform};
use crate::registers::Registers;
use crate::structure::AnalyzeValueRegion;
use std::ops::Range;

pub(super) struct AnalyzeBooleanCallArgument {
  pub stop: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeBooleanCallArgument {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, test): (&Lift<'_>, usize)) -> Self::Facts {
    let call = test + 4;
    if call + 1 >= self.stop {
      return None;
    }
    let jump = lift.graph.lift(test + 1).ok()?;
    let skipped = lift.graph.lift(test + 2).ok()?;
    let taken = lift.graph.lift(test + 3).ok()?;
    let consumer = lift.graph.lift(call).ok()?;
    let (
      Operation::Load {
        destination,
        value: RegisterValue::Boolean(left),
      },
      Operation::Load {
        destination: other,
        value: RegisterValue::Boolean(right),
      },
      Operation::Call {
        arguments: Values {
          first,
          count: Arity::Fixed(count),
        },
        results: Arity::Fixed(1),
        ..
      },
    ) = (skipped.operation, taken.operation, consumer.operation)
    else {
      return None;
    };
    // Both test edges select a literal for the same call argument. The
    // call still needs to be lifted with its setup in the enclosing term.
    (matches!(jump.operation, Operation::Jump)
      && jump.exit == Exit::Jump(taken.pc)
      && skipped.exit == Exit::Jump(call)
      && taken.exit == Exit::Next
      && destination == other
      && left != right
      && (first..first + count).contains(&destination)
      && !lift.has_external_entry(test, call))
    .then_some(call)
  }
}

pub(super) struct AnalyzeComparisonOperand {
  pub stop: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeComparisonOperand {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, test): (&Lift<'_>, usize)) -> Self::Facts {
    let value =
      AnalyzeValueRegion::new(&lift.graph, lift.blocks.as_ref()).analyze(test..self.stop)?;
    let comparison = value.continuation;
    let consumer = lift.graph.at(comparison)?;
    // The short-circuit tests feed a value into the comparison. Keep
    // their instructions in the setup so operand lifting can fold them.
    (comparison < self.stop
      && matches!(
        lift.graph.lift(comparison).ok()?.operation,
        Operation::Test(Test::Compare { .. })
      )
      && matches!(
        lift.graph.lift(comparison + 1).ok()?.operation,
        Operation::Jump
      )
      && consumer.flow.reads.contains(value.result)
      && !lift.has_external_entry(test, comparison + 1))
    .then_some(comparison)
  }
}

pub(super) struct FoldConstructorOperand {
  pub instructions: Range<usize>,
  pub captured: Registers,
}

impl Transform<(&Lift<'_>, Vec<Stmt>, Stmt)> for FoldConstructorOperand {
  type Output = Option<(Expr, Registers)>;

  fn apply(&self, (lift, mut setup, consumer): (&Lift<'_>, Vec<Stmt>, Stmt)) -> Self::Output {
    if !setup
      .iter()
      .all(|stmt| matches!(stmt, Stmt::Set(..) | Stmt::List(..)))
    {
      return None;
    }
    // The expression can hide writes that the simplifier removes. Keep
    // their original slots for the caller's liveness check on each edge.
    let mut written = Registers::EMPTY;
    for step in lift.graph.lift_block(self.instructions.clone()) {
      let flow = lift.graph.at(step.ok()?.pc)?.flow;
      for (_, writes) in flow.successors.into_iter().flatten() {
        written |= writes;
      }
    }
    if written & self.captured != Registers::EMPTY {
      return None;
    }
    setup.push(consumer);
    crate::simplify::block(
      &mut setup,
      &lift.f.constants,
      self.captured,
      Registers::below(usize::from(lift.f.signature[1])),
      lift.optimization,
      false,
      false,
    );
    let [Stmt::Return { values, .. }] = setup.as_mut_slice() else {
      return None;
    };
    Some((values.pop()?, written))
  }
}

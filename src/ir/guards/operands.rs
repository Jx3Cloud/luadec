//! Recognize branches that compute an operand before the next guard test.

use super::Lift;
use crate::bytecode::{Arity, Exit, Operation, RegisterValue, Values};
use crate::pass::Analyze;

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

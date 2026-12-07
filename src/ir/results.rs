//! Identify values written to a single register by lifted statements.

use super::{Expr, Stmt};
use crate::pass::Analyze;

pub(crate) struct AnalyzeRegisterResult;

impl<'a> Analyze<&'a Stmt> for AnalyzeRegisterResult {
  type Facts = Option<(usize, &'a Expr)>;

  fn analyze(&self, statement: &'a Stmt) -> Self::Facts {
    let Stmt::Set(targets, values) = statement else {
      return None;
    };
    let ([Expr::Reg(register)], [value]) = (targets.as_slice(), values.as_slice()) else {
      return None;
    };
    Some((*register, value))
  }
}

impl<'a> Analyze<&'a [Stmt]> for AnalyzeRegisterResult {
  type Facts = Option<(usize, &'a Expr)>;

  fn analyze(&self, statements: &'a [Stmt]) -> Self::Facts {
    let (last, setup) = statements.split_last()?;
    let result = self.analyze(last)?;
    // The earlier writes prepare the final result in the same slot.
    setup
      .iter()
      .all(|statement| {
        self
          .analyze(statement)
          .is_some_and(|(register, _)| register == result.0)
      })
      .then_some(result)
  }
}

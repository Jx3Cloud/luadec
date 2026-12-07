//! Fold the producer of a generic iterator's control values into its header.

use super::before;
use super::suffix::{Consumer, SuffixEdit};
use crate::ir::{Expr, Stmt};
use crate::pass::Transform;
use crate::registers::{range, Registers as Live};

pub(super) struct FoldIteratorSetup {
  pub pins: Live,
}

impl Transform<(&Stmt, SuffixEdit<'_>)> for FoldIteratorSetup {
  type Output = bool;

  fn apply(&self, (setup, mut suffix): (&Stmt, SuffixEdit<'_>)) -> Self::Output {
    let Some(Consumer {
      statement: iterator,
      live_out: exit,
      ..
    }) = suffix.consumer()
    else {
      return false;
    };
    let (Stmt::Set(targets, values), Stmt::Each(first, _, controls, body, _)) = (setup, iterator)
    else {
      return false;
    };
    let [producer @ (Expr::Call(..) | Expr::Method(..) | Expr::Varargs)] = values.as_slice() else {
      return false;
    };
    let Some(base) = first.checked_sub(3) else {
      return false;
    };
    let control_slots = |values: &[Expr]| {
      matches!(values, [Expr::Reg(generator), Expr::Reg(state), Expr::Reg(cursor)]
      if (*generator, *state, *cursor) == (base, base + 1, base + 2))
    };
    if !control_slots(targets)
      || !control_slots(controls)
      || (before(body, exit, exit) | self.pins) & range(base, *first) != Live::EMPTY
    {
      return false;
    }
    *controls = vec![Expr::Spread(Box::new(producer.clone()))];
    true
  }
}

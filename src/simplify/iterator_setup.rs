//! Fold the producer of a generic iterator's control values into its header.

use super::before;
use crate::ir::{Expr, Stmt};
use crate::registers::{range, Registers as Live};

pub(super) fn fold(setup: &Stmt, iterator: &mut Stmt, exit: Live, pins: Live) -> bool {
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
    || (before(body, exit, exit) | pins) & range(base, *first) != Live::EMPTY
  {
    return false;
  }
  *controls = vec![Expr::Spread(Box::new(producer.clone()))];
  true
}

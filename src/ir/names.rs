use super::{global_name, Expr, Function, Stmt};
use crate::registers::{range, slot, Registers};

// A field store can identify the incoming argument only while its slot still
// denotes that argument. Reject reassigned and captured slots conservatively.
pub(super) fn parameter_names<'a>(
  f: &'a Function,
  body: &[Stmt],
  captured: Registers,
) -> Vec<Option<&'a str>> {
  fn collect<'a>(
    f: &'a Function,
    body: &[Stmt],
    names: &mut [Option<&'a str>],
    rejected: &mut Registers,
  ) {
    for stmt in body {
      match stmt {
        Stmt::Set(dst, src) => {
          for (i, target) in dst.iter().enumerate() {
            match target {
              Expr::Reg(r) => *rejected |= slot(*r),
              Expr::Field(_, key) => {
                let (Expr::K(k), Some(Expr::Reg(r) | Expr::RetainedLocal(r))) =
                  (key.as_ref(), src.get(i))
                else {
                  continue;
                };
                let (Some(name), Some(hint)) = (names.get_mut(*r), global_name(f, *k)) else {
                  continue;
                };
                if name.is_some_and(|old| old != hint) {
                  *rejected |= slot(*r);
                } else {
                  *name = Some(hint);
                }
              }
              _ => {}
            }
          }
        }
        Stmt::For(r, _, b, _) => {
          *rejected |= slot(*r);
          collect(f, b, names, rejected);
        }
        Stmt::Each(r, count, _, b, _) => {
          *rejected |= range(*r, *r + count);
          collect(f, b, names, rejected);
        }
        Stmt::Locals(slots, b, ..) => {
          *rejected |= *slots;
          collect(f, b, names, rejected);
        }
        Stmt::Close { slots, .. } => *rejected |= *slots,
        Stmt::If(_, a, b) | Stmt::While(a, _, b, ..) => {
          collect(f, a, names, rejected);
          collect(f, b, names, rejected);
        }
        Stmt::ElseIf(arms, tail) => {
          for (_, b) in arms {
            collect(f, b, names, rejected);
          }
          collect(f, tail, names, rejected);
        }
        Stmt::Repeat(b, _, ..) => collect(f, b, names, rejected),
        Stmt::Break | Stmt::Empty | Stmt::Return { .. } | Stmt::List(..) | Stmt::Call { .. } => {}
      }
    }
  }
  let count = usize::from(f.signature[1]);
  if (Registers::below(count) & !captured) == Registers::EMPTY {
    return Vec::new();
  }
  let mut names = vec![None; count];
  let mut rejected = captured;
  collect(f, body, &mut names, &mut rejected);
  for (r, name) in names.iter_mut().enumerate() {
    if rejected.contains(r) {
      *name = None;
    }
  }
  names
}

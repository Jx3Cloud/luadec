//! Normalize expressions while preserving side effects and Lua value semantics.
use crate::func::Constant;
use crate::ir::{boolean, invert_guard, Expr, UnaryOp};
use crate::registers::{slot as bit, Registers as Live};
use Expr::*;

impl Expr {
  fn can_invert_without_not(&self) -> bool {
    match self {
      Unary(UnaryOp::Not, _) | Binary("==" | "~=", _, _, _) => true,
      Binary("and" | "or", a, b, _) => a.can_invert_without_not() && b.can_invert_without_not(),
      _ => false,
    }
  }
  pub(super) fn inert(&self) -> bool {
    matches!(
      self,
      Reg(_) | RetainedLocal(_) | K(_) | Bool(_) | Nil | Up(_) | LegacyArgs
    )
  }
  fn truth(&self, constants: &[Constant]) -> Option<bool> {
    match self {
      Table { .. } | Closure { .. } | LegacyArgs => Some(true),
      Nil => Some(false),
      Bool(b) => Some(*b),
      K(i) => Some(!matches!(
        constants.get(*i)?,
        Constant::Nil | Constant::Bool(false)
      )),
      _ => None,
    }
  }
}

pub(crate) fn simplify_expr(e: &mut Expr, pins: Live, constants: &[Constant]) -> bool {
  let mut changed = false;
  match e {
    Field(a, b) | Binary(_, a, b, _) => {
      changed |= simplify_expr(a, pins, constants);
      changed |= simplify_expr(b, pins, constants)
    }
    Unary(_, a) | Spread(a) | SingleResult(a) => changed |= simplify_expr(a, pins, constants),
    Call(f, args, _) | Method(f, _, args, _) => {
      changed |= simplify_expr(f, pins, constants);
      for v in args.iter_mut() {
        changed |= simplify_expr(v, pins, constants)
      }
    }
    Table {
      fields: entries, ..
    } => {
      for (k, v) in entries {
        if let Some(k) = k {
          changed |= simplify_expr(k, pins, constants)
        }
        changed |= simplify_expr(v, pins, constants)
      }
    }
    _ => {}
  }
  if let Binary(op @ ("and" | "or"), left, _, _) = e {
    // The left operand still executes, including effects in table fields.
    if left.truth(constants) == Some(*op == "or") {
      *e = std::mem::replace(&mut **left, Nil);
      return true;
    }
  }
  if let Unary(UnaryOp::Not, inner) = e {
    if matches!(**inner, Binary("and" | "or", _, _, _)) && inner.can_invert_without_not() {
      *e = boolean(invert_guard(std::mem::replace(&mut **inner, Nil)));
      return true;
    }
    if let Unary(UnaryOp::Not, value) = &mut **inner {
      if value.is_boolean() {
        *e = std::mem::replace(&mut **value, Nil);
        return true;
      }
    }
  }
  // SELF caches the receiver before lookup. Colon syntax preserves that
  // evaluation order for an uncaptured local.
  if let Call(f, args, call_base) = e {
    if let Field(base, k) = &**f {
      if let (Reg(r), K(i), Some(Reg(arg))) = (&**base, &**k, args.first()) {
        if r == arg && pins & bit(*r) == Live::EMPTY {
          if let Some(Constant::String(bytes)) = constants.get(*i) {
            if let Some(name) = crate::source::identifier(bytes) {
              *e = Method(
                base.clone(),
                name.into(),
                args.drain(1..).collect(),
                *call_base,
              );
              return true;
            }
          }
        }
      }
    }
  }
  changed
}

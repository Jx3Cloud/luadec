//! Find captured registers and subtract bindings local to nested scopes.
use crate::ir::{Expr, Stmt};
use crate::registers::Registers as Live;
use Expr::*;

pub(super) fn expression_captures(value: &Expr) -> Live {
  match value {
    Closure { .. } => value.reads(),
    Field(left, right) | Binary(_, left, right, _) => {
      expression_captures(left) | expression_captures(right)
    }
    Call(callee, args, _) | Method(callee, _, args, _) => {
      expression_captures(callee) | operand_captures(args)
    }
    Unary(_, value) | Spread(value) | SingleResult(value) => expression_captures(value),
    Table { fields, .. } => fields.iter().fold(Live::EMPTY, |slots, (key, value)| {
      slots | key.as_ref().map_or(Live::EMPTY, expression_captures) | expression_captures(value)
    }),
    _ => Live::EMPTY,
  }
}

pub(super) fn operand_captures(values: &[Expr]) -> Live {
  values.iter().fold(Live::EMPTY, |slots, value| {
    slots | expression_captures(value)
  })
}

// A closure can already be folded into an expression when a scope is
// simplified again. Its position still determines when the slot is exposed.
pub(super) fn new_captures(stmt: &Stmt) -> Live {
  match stmt {
    Stmt::Set(lhs, rhs) => operand_captures(lhs) | operand_captures(rhs),
    Stmt::If(test, a, b) | Stmt::While(a, test, b, ..) => {
      expression_captures(test) | captures(a) | captures(b)
    }
    Stmt::ElseIf(arms, tail) => arms.iter().fold(captures(tail), |slots, (test, b)| {
      slots | expression_captures(test) | captures(b)
    }),
    Stmt::Locals(slots, b, ..) => captures(b) & !*slots,
    Stmt::For(_, bounds, b, slots) | Stmt::Each(_, _, bounds, b, slots) => {
      operand_captures(bounds) | (captures(b) & !slots.lexical)
    }
    Stmt::Repeat(b, test, ..) => captures(b) | expression_captures(test),
    Stmt::Call { expression, .. } => expression_captures(expression),
    Stmt::Return { values, .. } | Stmt::List(_, _, values) => operand_captures(values),
    _ => Live::EMPTY,
  }
}
pub(crate) fn captures(body: &[Stmt]) -> Live {
  body.iter().fold(Live::EMPTY, |m, s| m | new_captures(s))
}

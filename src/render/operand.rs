//! Recover local slots kept live across adjacent statements.

use super::{register_or_constant, Materialization};
use crate::ir::{Expr, Stmt, UnaryOp};
use crate::source::fields;

fn following_allocation(stmt: &Stmt) -> Option<usize> {
  match stmt {
    Stmt::Call { base, .. } => Some(*base),
    Stmt::Set(_, values) => match values.as_slice() {
      [Expr::Call(_, _, base) | Expr::Method(_, _, _, base)] => Some(*base),
      _ => None,
    },
    Stmt::Return { base, values } if values.len() > 1 => *base,
    _ => None,
  }
}

fn field_read(word: u32, dst: usize, base: usize, key: &Expr) -> bool {
  matches!(fields(word), (6, a, b, c, _) if a == dst && b == base
    && register_or_constant(key).is_none_or(|rk| rk == c))
}

fn receiver_write(word: u32, base: usize, receiver: &Expr) -> bool {
  let (op, a, b, c, bx) = fields(word);
  if a != base {
    return false;
  }
  match (op, receiver) {
    (4, Expr::Up(up)) => b == *up,
    (5, Expr::Global(global)) => bx == *global,
    (6, Expr::Field(table, key)) => {
      register_or_constant(table).is_none_or(|rk| rk == b)
        && register_or_constant(key).is_none_or(|rk| rk == c)
    }
    (28, Expr::Call(_, _, result) | Expr::Method(_, _, _, result)) => c == 2 && *result == base,
    _ => false,
  }
}

/// A field lookup or length can write a lower local while its receiver or
/// operand still occupies the slot below the next statement's temporary area.
pub(super) fn retained_value<'a>(
  value: &'a Expr,
  target: usize,
  following: &Stmt,
  code: &[u32],
) -> Option<Materialization<'a>> {
  use Expr::{Binary, Call, Field, Global, Method, Reg, Table, Unary, Up};
  let next = following_allocation(following)?;
  let base = next.checked_sub(1).filter(|&base| target < base)?;
  let starts_next = |word| matches!(fields(word), (0..=6 | 10 | 11, a, ..) if a == next);
  let (initializer, result) = match value {
    Field(receiver, key)
      if matches!(
        receiver.as_ref(),
        Up(_) | Global(_) | Field(..) | Call(..) | Method(..)
      ) && code.windows(3).any(|words| {
        receiver_write(words[0], base, receiver)
          && field_read(words[1], target, base, key)
          && starts_next(words[2])
      }) =>
    {
      (receiver, Field(Box::new(Reg(base)), key.clone()))
    }
    Unary(UnaryOp::Length, operand)
      if matches!(
        operand.as_ref(),
        Binary("or" | "and", ..) | Field(..) | Call(..) | Method(..) | Table { .. }
      ) && code.windows(2).any(|words| {
        matches!(fields(words[0]), (20, dst, src, ..) if dst == target && src == base)
          && starts_next(words[1])
      }) =>
    {
      (operand, Unary(UnaryOp::Length, Box::new(Reg(base))))
    }
    _ => return None,
  };
  Some(Materialization {
    slot: base,
    initializer,
    result,
    local: true,
  })
}

pub(super) fn stored_field_slots<'a>(
  value: &'a Expr,
  code: &'a [u32],
) -> impl Iterator<Item = usize> + 'a {
  // A field result written below its prepared receiver before a comparison
  // can belong to an existing local.
  let field = match value {
    Expr::Field(receiver, key)
      if matches!(
        receiver.as_ref(),
        Expr::Up(_) | Expr::Global(_) | Expr::Field(..) | Expr::Call(..) | Expr::Method(..)
      ) =>
    {
      Some((receiver, key))
    }
    _ => None,
  };
  field.into_iter().flat_map(move |(receiver, key)| {
    code.windows(4).filter_map(move |words| {
      let (_, base, ..) = fields(words[0]);
      let (predicate, _, b, c, _) = fields(words[2]);
      let (_, dst, ..) = fields(words[1]);
      (dst < base
        && receiver_write(words[0], base, receiver)
        && field_read(words[1], dst, base, key)
        && (23..=25).contains(&predicate)
        && (dst == b || dst == c)
        && words[3] & 63 == 22)
        .then_some(dst)
    })
  })
}

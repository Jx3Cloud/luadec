//! Recover local slots kept live across adjacent statements.

use super::{comparison_opcode, register_or_constant, Materialization};
use crate::func::boolean::jump_target;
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
    (10, Expr::Table { base: result, .. }) => *result == base,
    _ => false,
  }
}

fn expression_base(value: &Expr) -> Option<usize> {
  match value {
    Expr::Call(_, _, base) | Expr::Method(_, _, _, base) | Expr::Table { base, .. } => Some(*base),
    _ => None,
  }
}

pub(super) fn returned_array_base(code: &[u32], table: usize, count: usize) -> Option<usize> {
  let first = table.checked_sub(count)?;
  // A constructor that copies a contiguous block of older values into its
  // list slots was evaluated after those values were prepared.
  code
    .windows(count + 3)
    .any(|words| {
      matches!(fields(words[0]), (10, dst, _, 0, _) if dst == table)
        && matches!(fields(words[count + 1]), (34, dst, len, 1, _) if dst == table && len == count)
        && matches!(fields(words[count + 2]), (30, dst, 2, ..) if dst == table)
        && words[1..=count].iter().enumerate().all(|(index, &word)| {
          matches!(fields(word), (0, dst, src, ..) if dst == table + 1 + index && src == first + index)
        })
    })
    .then_some(first)
}

fn stores_value(word: u32, target: &Expr, source: usize) -> bool {
  match (fields(word), target) {
    ((0, a, b, ..), Expr::Reg(dst) | Expr::RetainedLocal(dst)) => a == *dst && b == source,
    ((7, a, _, _, bx), Expr::Global(dst)) => a == source && bx == *dst,
    ((8, a, b, ..), Expr::Up(dst)) => a == source && b == *dst,
    ((9, a, b, c, _), Expr::Field(receiver, key)) => {
      c == source
        && register_or_constant(receiver) == Some(a)
        && register_or_constant(key) == Some(b)
    }
    _ => false,
  }
}

fn keeps_slot(code: &[u32], next: usize, slot: usize) -> bool {
  match code.get(next).copied().map(fields) {
    Some((0..=6 | 10..=21 | 28 | 36 | 37, a, ..)) => a == slot + 1,
    Some((23..=26, ..)) => super::guard::reserves_tested_slot(code, next, slot),
    _ => false,
  }
}

pub(super) fn boolean_result(first: u32, second: u32) -> Option<usize> {
  let (2, result, 0, 1, _) = fields(first) else {
    return None;
  };
  matches!(fields(second), (2, dst, 1, 0, _) if dst == result).then_some(result)
}

fn prepares_slot(code: &[u32], value: &Expr, slot: usize) -> bool {
  // The producer can precede stores into the new table or the evaluation of
  // a field's RHS. Stop at the most recent write into the operand's slot.
  code
    .iter()
    .rev()
    .copied()
    .take_while(|word| !matches!(word & 63, 22..=27 | 29..=33 | 35..=37))
    .find(|word| matches!(fields(*word), (0..=6 | 10..=21 | 28, dst, ..) if dst == slot))
    .is_some_and(|word| receiver_write(word, slot, value))
}

pub(super) fn stored_table_receiver<'a>(
  target: &'a Expr,
  value: &Expr,
  code: &[u32],
) -> Option<(&'a Expr, &'a Expr, usize)> {
  let (Expr::Field(receiver, key), Expr::Table { base: table, .. }) = (target, value) else {
    return None;
  };
  let Expr::K(index) = key.as_ref() else {
    return None;
  };
  let base = expression_base(receiver)?;
  if base + 1 != *table {
    return None;
  }
  // Both the receiver and the constructor can be distinct locals. The
  // first allocation after the store still starts above both slots.
  code
    .iter()
    .copied()
    .enumerate()
    .any(|(pc, word)| {
      matches!(fields(word), (9, a, b, c, _) if a == base && b == 256 + index && c == *table)
        && keeps_slot(code, pc + 1, *table)
        && prepares_slot(&code[..pc], receiver, base)
        && prepares_slot(&code[..pc], value, *table)
    })
    .then_some((receiver, key, base))
}

pub(super) fn stored_value_slot(target: &Expr, value: &Expr, code: &[u32]) -> Option<usize> {
  if let Expr::Binary(op, left, right, _) = value {
    let (opcode, swapped) = comparison_opcode(op)?;
    if !matches!(
      target,
      Expr::Reg(_) | Expr::RetainedLocal(_) | Expr::Global(_) | Expr::Up(_)
    ) {
      return None;
    }
    let (left, right) = if swapped {
      (right, left)
    } else {
      (left, right)
    };
    let (left, right) = (register_or_constant(left), register_or_constant(right));
    let sense = usize::from(*op != "~=");
    // The test writes a boolean into a temporary before copying it to the
    // destination. The next statement starts above that temporary.
    return code.windows(5).enumerate().find_map(|(pc, words)| {
      let (op, a, b, c, _) = fields(words[0]);
      let result = boolean_result(words[2], words[3])?;
      (op == opcode
        && a == sense
        && left.is_none_or(|operand| operand == b)
        && right.is_none_or(|operand| operand == c)
        && words[1] & 63 == 22
        && jump_target(code, pc + 1) == Some(pc + 3)
        && stores_value(words[4], target, result)
        && keeps_slot(code, pc + 5, result))
      .then_some(result)
    });
  }
  let slot = expression_base(value)?;
  code
    .iter()
    .copied()
    .enumerate()
    .any(|(pc, word)| {
      stores_value(word, target, slot)
        && keeps_slot(code, pc + 1, slot)
        && prepares_slot(&code[..pc], value, slot)
    })
    .then_some(slot)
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

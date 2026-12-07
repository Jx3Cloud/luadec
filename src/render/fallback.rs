//! Reconstruct short-circuit values that occupy a named slot before use.

use super::{
  arithmetic_opcode, comparison_opcode, guard, operand, register_or_constant, Materialization,
};
use crate::bytecode::fields;
use crate::bytecode::jump_target;
use crate::ir::{Expr, Node, Stmt};
use crate::registers::Registers;

fn matches_test(word: u32, opcode: usize, slot: usize, operator: &str) -> bool {
  let (op, a, b, sense, _) = fields(word);
  op == opcode
    && (sense != 0) == (operator == "or")
    && if opcode == 26 {
      a == slot
    } else {
      b == slot && a > slot
    }
}

fn writes_result(word: u32, slot: usize) -> bool {
  match fields(word) {
    (3, start, end, ..) => (start..=end).contains(&slot),
    (0..=1 | 4..=6 | 10..=20, dst, ..) | (2, dst, _, 0, _) | (28, dst, _, 2, _) => dst == slot,
    _ => false,
  }
}

fn updates_before_use(
  code: &[u32],
  slot: usize,
  logic: &str,
  opcode: usize,
  use_c: bool,
  other: &Expr,
) -> bool {
  code.windows(2).enumerate().any(|(pc, pair)| {
    if !matches_test(pair[0], 26, slot, logic) || pair[1] & 63 != 22 {
      return false;
    }
    jump_target(code, pc + 1).is_some_and(|join| {
      if !(pc + 2 < join && join < code.len()) || !writes_result(code[join - 1], slot) {
        return false;
      }
      code.get(join).is_some_and(|&word| {
        let (op, _, b, c, _) = fields(word);
        let (input, other_input) = if use_c { (c, b) } else { (b, c) };
        op == opcode
          && input == slot
          && register_or_constant(other).is_none_or(|rk| rk == other_input)
      })
    })
  })
}

// Only a constant or an unexposed local can be read after the initializer
// when that read originally preceded it. The call itself still runs once.
fn stable_read(expr: &Expr, private: Registers) -> bool {
  match expr {
    Expr::Reg(r) | Expr::RetainedLocal(r) => private.contains(*r),
    Expr::K(_) | Expr::Bool(_) | Expr::Nil => true,
    _ => false,
  }
}

fn comparison_local(value: &Expr, logic: &str, code: &[u32], occupied: Registers) -> Option<usize> {
  let Expr::Binary(comparison, left, right, _) = value else {
    return None;
  };
  let (opcode, swapped) = comparison_opcode(comparison)?;
  let (left, right) = if swapped {
    (right, left)
  } else {
    (left, right)
  };
  let matches_operand = |value: &Expr, input| match value {
    Expr::Call(_, _, base) | Expr::Method(_, _, _, base) => *base == input,
    _ => register_or_constant(value) == Some(input),
  };
  code.windows(6).enumerate().find_map(|(pc, words)| {
    let result = operand::boolean_result(words[2], words[3])?;
    let sense = usize::from(*comparison != "~=");
    // The comparison first produces a Boolean local. The following
    // short-circuit value uses that local below its own operands.
    (!occupied.contains(result)
      && matches!(fields(words[0]), (op, a, b, c, _) if op == opcode && a == sense && matches_operand(left, b) && matches_operand(right, c))
      && words[1] & 63 == 22
      && jump_target(code, pc + 1) == Some(pc + 3)
      && words[5] & 63 == 22
      && (matches_test(words[4], 27, result, logic)
        || matches_test(words[4], 26, result, logic)
          && guard::reserves_tested_slot(code, pc + 4, result)))
    .then_some(result)
  })
}

pub(super) fn materialize<'a>(
  value: &'a Expr,
  code: &[u32],
  private: Registers,
  occupied: Registers,
) -> Option<Materialization<'a>> {
  use Expr::{Binary, Call, Method, Reg, RetainedLocal};
  let Binary(operator, left, right, allocation) = value else {
    return None;
  };
  let logic = matches!(*operator, "and" | "or");
  if logic {
    if let Some(base) = comparison_local(left, operator, code, occupied) {
      return Some(Materialization {
        slot: base,
        initializer: left,
        result: Binary(operator, Box::new(Reg(base)), right.clone(), *allocation),
        local: true,
      });
    }
    if let Call(_, _, base) | Method(_, _, _, base) = left.as_ref() {
      if !occupied.contains(*base)
        && code.windows(3).enumerate().any(|(pc, seq)| {
          matches!(fields(seq[0]), (28, dst, _, 2, _) if dst == *base)
            && seq[2] & 63 == 22
            && (matches_test(seq[1], 27, *base, operator)
              || matches_test(seq[1], 26, *base, operator)
                && guard::reserves_tested_slot(code, pc + 1, *base))
        })
      {
        return Some(Materialization {
          slot: *base,
          initializer: left,
          result: Binary(operator, Box::new(Reg(*base)), right.clone(), *allocation),
          local: true,
        });
      }
    }
  }
  let eager = arithmetic_opcode(operator)
    .map(|op| (op, false))
    .or_else(|| comparison_opcode(operator));
  let replace = |result: Expr, from_right: bool| {
    if from_right {
      Binary(operator, left.clone(), Box::new(result), *allocation)
    } else {
      Binary(operator, Box::new(result), right.clone(), *allocation)
    }
  };
  for (operand, other, from_right) in [(left, right, false), (right, left, true)] {
    // Every right-hand extraction must stay after short-circuit gates
    // and preserve evaluation order across operators with two operands.
    if from_right && (eager.is_none() || !stable_read(other, private)) {
      break;
    }
    if let (Some((opcode, swap)), Binary(logic @ ("or" | "and"), input, _, _)) =
      (eager, operand.as_ref())
    {
      if let Reg(slot) | RetainedLocal(slot) = input.as_ref() {
        if private.contains(*slot)
          && !other.reads().contains(*slot)
          && updates_before_use(code, *slot, logic, opcode, from_right ^ swap, other)
        {
          return Some(Materialization {
            slot: *slot,
            initializer: operand,
            result: replace(Reg(*slot), from_right),
            local: false,
          });
        }
      }
    }
    if eager.is_some() || logic {
      if let Some(mut fallback) = materialize(operand, code, private, occupied) {
        if !other.reads().contains(fallback.slot) {
          fallback.result = replace(fallback.result, from_right);
          return Some(fallback);
        }
      }
    }
  }
  None
}

pub(super) fn for_consumer<'a>(
  statement: &Stmt,
  value: &'a Expr,
  target: Option<&Expr>,
  node: &Node,
  locals: Registers,
) -> Option<Materialization<'a>> {
  let occupied = locals | node.cells | node.captured | statement.free_registers();
  let private = locals & !(node.cells | node.captured);
  if let Some(Expr::Field(receiver, key)) = target {
    // The staged initializer runs before the store's receiver and key reads.
    if !matches!(receiver.as_ref(), Expr::Reg(r) | Expr::RetainedLocal(r) if private.contains(*r))
      || !register_or_constant(key).is_some_and(|key| key >= 256 || private.contains(key))
    {
      return None;
    }
  }
  materialize(value, &node.f.code, private, occupied)
}

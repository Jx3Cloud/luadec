//! Reconstruct short-circuit expressions that return the selected Lua value.
use super::flow::slot;
use super::guards::invert_guard;
use super::{binary, negate, Expr, Lift, Stmt};
use crate::source::fields;

fn value_instruction(word: u32) -> bool {
  let (op, _, b, c, _) = fields(word);
  matches!(op, 0 | 1 | 3..=6 | 10..=21)
    || op == 2 && c == 0
    || op == 28 && b != 0 && c == 2
    || op == 37 && b == 2
}

impl Lift<'_> {
  // Recover a value expression from the true and false successors of each
  // operand. Edges to the common join must carry that operand's exact value.
  pub(super) fn logical_value(
    &mut self,
    first: usize,
    end: usize,
    depth: usize,
  ) -> Option<(usize, Stmt)> {
    let mut tests = Vec::new();
    let (mut start, mut test, mut join) = (first, first, first);
    loop {
      if tests.len() >= 24 || self.ins(test + 1)?.0 != 22 {
        return None;
      }
      let target = self.target(test + 1)?;
      if target <= test + 2 || target > end || target - first > 192 {
        return None;
      }
      join = join.max(target);
      tests.push((start, test, target));
      start = test + 2;
      test = (start..join)
        .find(|&pc| !value_instruction(self.f.code[pc]))
        .unwrap_or(join);
      if test == join {
        break;
      }
      if !matches!(self.ins(test)?.0, 23..=27) {
        return None;
      }
    }
    if tests.len() < 2 {
      return None;
    }
    let join_test = tests.iter().find(|(_, _, to)| *to == join)?.1;
    let (op, dst, _, _, _) = self.ins(join_test)?;
    if !matches!(op, 26 | 27) || dst >= self.f.signature[3] as usize {
      return None;
    }
    let result = slot(dst);
    let mut work = Vec::new();
    let mut groups = Vec::new();
    for (start, test, target) in tests {
      let (op, a, b, sense, _) = self.ins(test)?;
      if target == join && (!matches!(op, 26 | 27) || a != dst) {
        return None;
      }
      let (operand, jump_on_true) = if matches!(op, 26 | 27) {
        let r = if op == 26 { a } else { b };
        if r >= self.f.signature[3] as usize || (op == 27 && a >= self.f.signature[3] as usize) {
          return None;
        }
        (Expr::Reg(r), sense != 0)
      } else {
        (self.predicate(test)?, false)
      };
      let (value, writes) = self.inline_operand(start, test, operand, depth)?;
      let on_jump = writes | if op == 27 { slot(a) } else { 0 };
      if on_jump & self.captured_at(first) != 0 {
        return None;
      }
      work.push((test + 2, writes));
      work.push((
        target,
        if target == join {
          on_jump & !result
        } else {
          on_jump
        },
      ));
      let (yes, no) = if jump_on_true {
        (target, test + 2)
      } else {
        (test + 2, target)
      };
      ValueGroup {
        start,
        yes,
        no,
        value,
      }
      .merge(&mut groups);
    }
    let (value, writes) = self.inline_operand(start, join, Expr::Reg(dst), depth)?;
    if writes & result == 0 || writes & self.captured_at(first) != 0 {
      return None;
    }
    ValueGroup {
      start,
      yes: join,
      no: join,
      value,
    }
    .merge(&mut groups);
    let group = groups.pop()?;
    work.push((join, writes & !result));
    if !groups.is_empty() || group.yes != join || group.no != join || !self.dead_from(work) {
      return None;
    }
    Some((join, Stmt::Set(vec![Expr::Reg(dst)], vec![group.value])))
  }

  // In "guard and value or default", the failed guard jumps straight
  // to the default. The value's own test jumps past it, carrying the
  // selected value in the result register. The dual form ends in "and".
  pub(super) fn guarded_value(
    &mut self,
    pc: usize,
    default: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
    guard: &Expr,
  ) -> Option<(usize, [Stmt; 2])> {
    if default < pc + 4 || default >= end || self.target(pc + 1)? != default {
      return None;
    }
    let (test, dst, src, sense, _) = self.ins(default - 2)?;
    if !matches!(test, 26 | 27) || self.ins(default - 1)?.0 != 22 {
      return None;
    }
    let join = self.target(default - 1)?;
    let tested = if test == 26 { dst } else { src };
    let registers = self.f.signature[3] as usize;
    if join <= default || join > end || dst >= registers || tested >= registers {
      return None;
    }
    // Restrict the candidate to a straight-line calculation of one value.
    // The default can be another choice, a table constructor or a call.
    if default - pc > 36
      || !self.f.code[pc + 2..default - 2]
        .iter()
        .copied()
        .all(value_instruction)
    {
      return None;
    }
    let (value, written) = self.inline_operand(pc + 2, default - 2, Expr::Reg(tested), depth)?;
    // On the skipped path the VM has not written dst. Materializing the
    // choice there is safe only if the default cannot observe its old value.
    if (written | slot(dst)) & self.captured_at(pc) != 0
      || !self.dead_from(vec![
        (default, written | slot(dst)),
        (join, written & !slot(dst)),
      ])
    {
      return None;
    }
    let fallback = self.region(default, join, depth + 1, loop_exit)?;
    let (selected, use_default) = if sense != 0 {
      (binary("and", guard.clone(), value), negate(Expr::Reg(dst)))
    } else {
      (
        binary("or", invert_guard(guard.clone()), value),
        Expr::Reg(dst),
      )
    };
    Some((
      join,
      [
        Stmt::Set(vec![Expr::Reg(dst)], vec![selected]),
        Stmt::If(use_default, fallback, Vec::new()),
      ],
    ))
  }
}

struct ValueGroup {
  start: usize,
  yes: usize,
  no: usize,
  value: Expr,
}
impl ValueGroup {
  fn merge(mut self, groups: &mut Vec<Self>) {
    while let Some(left) = groups.last() {
      let op = if left.yes == self.start && left.no == self.no {
        "and"
      } else if left.no == self.start && left.yes == self.yes {
        "or"
      } else {
        break;
      };
      let left = groups.pop().unwrap();
      self.start = left.start;
      self.value = binary(op, left.value, self.value);
    }
    groups.push(self);
  }
}

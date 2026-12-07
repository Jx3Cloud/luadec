//! Match original guard operands to the instructions that allocate them.

use super::{
  branch_arms, comparison_opcode, fallback, first_call_slot, fits_expression, logical_terms,
  operand, register_or_constant, LayoutChoice, Materialization,
};
use crate::bytecode::fields;
use crate::bytecode::jump_target;
use crate::ir::{binary, invert_guard, Expr, Node, Stmt, UnaryOp};
use crate::registers::{slot, Registers};

pub(super) struct GuardedNegation<'a> {
  pub negation: &'a Expr,
  pub update: Expr,
}

pub(super) fn guarded_negation<'a>(
  operator: &'static str,
  terms: &[&'a Expr],
  dst: usize,
  code: &[u32],
) -> Option<GuardedNegation<'a>> {
  fn replace_first_operand(value: &Expr, scratch: usize) -> Option<(&Expr, usize, Expr)> {
    match value {
      Expr::Binary(op @ ("and" | "or"), left, right, _) => {
        let (negation, input, left) = replace_first_operand(left, scratch)?;
        Some((negation, input, binary(op, left, right.as_ref().clone())))
      }
      Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) => match inner.as_ref() {
        Expr::Reg(input) | Expr::RetainedLocal(input) => Some((value, *input, Expr::Reg(scratch))),
        _ => None,
      },
      _ => None,
    }
  }

  let scratch = dst + 1;
  let bindings = slot(dst) | slot(scratch);
  if terms
    .iter()
    .any(|term| term.reads() & bindings != Registers::EMPTY)
  {
    return None;
  }
  let (first, rest) = terms.split_first()?;
  let (negation, input, first) = replace_first_operand(first, scratch)?;
  let skip_on_truthy = usize::from(operator == "or");
  // The first test skips the entire update. Inside that arm, Lua writes
  // the negation to its own slot before the next short-circuit test.
  code
    .windows(5)
    .enumerate()
    .any(|(pc, words)| {
      matches!(fields(words[0]), (26, reg, 0, sense, _) if reg == dst && sense == skip_on_truthy)
        && words[1] & 63 == 22
        && matches!(fields(words[2]), (19, reg, source, 0, _) if reg == scratch && source == input)
        && matches!(fields(words[3]), (26, reg, ..) if reg == scratch)
        && words[4] & 63 == 22
        && matches!((jump_target(code, pc + 1), jump_target(code, pc + 4)), (Some(exit), Some(branch))
          if (pc + 5..=exit).contains(&branch) && exit < code.len())
    })
    .then(|| GuardedNegation {
      negation,
      update: rest.iter().fold(first, |left, right| binary(operator, left, (*right).clone())),
    })
}

pub(super) fn false_fallback(value: &Expr) -> Option<Expr> {
  fn without_fallback(value: &Expr) -> Option<Expr> {
    let Expr::Binary("or", first, rest, _) = value else {
      return None;
    };
    if matches!(rest.as_ref(), Expr::Bool(false)) {
      Some(first.as_ref().clone())
    } else {
      Some(binary(
        "or",
        first.as_ref().clone(),
        without_fallback(rest)?,
      ))
    }
  }

  let Expr::Binary("and", test, tail, _) = value else {
    return None;
  };
  let Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) = test.as_ref() else {
    return None;
  };
  let Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, test) = inner.as_ref() else {
    return None;
  };
  // A falsy test already reaches the false fallback. The successful path
  // evaluates the same single-result value and returns it when truthy.
  Some(binary(
    "or",
    binary("and", test.as_ref().clone(), without_fallback(tail)?),
    Expr::Bool(false),
  ))
}

pub(super) fn shared_return(stmt: &Stmt) -> Option<(Expr, &[Stmt])> {
  // Every branch either returns the same values, falls through, or tests
  // another condition. Rebuild only paths that can test each operand once.
  fn exit_condition(body: &[Stmt], exit: &[Stmt], depth: usize) -> Option<Expr> {
    if depth == 0 {
      return None;
    }
    let [Stmt::If(test, yes, no)] = body else {
      return None;
    };
    let negate = || invert_guard(test.clone());
    match (yes.as_slice(), no.as_slice()) {
      (yes, []) if yes == exit => Some(test.clone()),
      ([], no) if no == exit => Some(negate()),
      (yes, []) => Some(binary(
        "and",
        test.clone(),
        exit_condition(yes, exit, depth - 1)?,
      )),
      ([], no) => Some(binary(
        "and",
        negate(),
        exit_condition(no, exit, depth - 1)?,
      )),
      (yes, no) if yes == exit => Some(binary(
        "or",
        test.clone(),
        exit_condition(no, exit, depth - 1)?,
      )),
      (yes, no) if no == exit => Some(binary(
        "or",
        negate(),
        exit_condition(yes, exit, depth - 1)?,
      )),
      _ => None,
    }
  }

  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  let (prefix, nested, exit) = match (yes.as_slice(), no.as_slice()) {
    (exit @ [Stmt::Return { .. }], [Stmt::If(..)]) => (test.clone(), no.as_slice(), exit),
    ([Stmt::If(..)], exit @ [Stmt::Return { .. }]) => {
      (invert_guard(test.clone()), yes.as_slice(), exit)
    }
    _ => return None,
  };
  let test = binary("or", prefix, exit_condition(nested, exit, 32)?);
  fits_expression(&test).then_some((test, exit))
}

pub(super) fn break_condition(stmt: &Stmt) -> Option<Expr> {
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  match (yes.as_slice(), no.as_slice()) {
    ([Stmt::Break], []) => Some(test.clone()),
    ([], [Stmt::Break]) => Some(invert_guard(test.clone())),
    _ => None,
  }
}

pub(super) fn terminal_break_arm<'a>(
  tail: &'a [Stmt],
  code: &[u32],
) -> Option<(Expr, &'a [Stmt], &'a [Stmt])> {
  let [guard @ Stmt::If(_, yes, no), continuation @ ..] = tail else {
    return None;
  };
  let condition = invert_guard(break_condition(guard)?);
  if continuation.is_empty() || !fits_expression(&condition) {
    return None;
  }
  // A final else break can sit between a jump over its arm and the
  // while back edge. Lua can forward the former to the loop header.
  let original_has_break_arm = code.windows(3).enumerate().any(|(pc, words)| {
    words.iter().all(|word| word & 63 == 22)
      && jump_target(code, pc + 2).is_some_and(|head| {
        head <= pc
          && jump_target(code, pc).is_some_and(|target| target == head || target == pc + 2)
          && jump_target(code, pc + 1).is_some_and(|exit| exit >= pc + 3)
      })
  });
  let exit = if yes.is_empty() { no } else { yes };
  original_has_break_arm.then_some((condition, continuation, exit))
}

fn guard_operand_write(code: &[u32], slot: usize, value: &Expr) -> bool {
  // Scan back over straight-line instructions that can prepare an operand.
  let write = code
    .iter()
    .rev()
    .copied()
    .map(fields)
    .take_while(|(op, _, _, c, _)| matches!(op, 0..=6 | 11..=21) || *op == 28 && *c == 2)
    .find(|(_, a, ..)| *a == slot);
  match (write, value) {
    (Some((4, _, b, ..)), Expr::Up(up)) => b == *up,
    (Some((5, _, _, _, k)), Expr::Global(global)) => k == *global,
    (Some((6, _, b, c, _)), Expr::Field(table, key)) => {
      register_or_constant(table).is_none_or(|rk| rk == b)
        && register_or_constant(key).is_none_or(|rk| rk == c)
    }
    (Some((28, _, _, 2, _)), Expr::Call(_, _, base) | Expr::Method(_, _, _, base)) => *base == slot,
    _ => false,
  }
}

pub(super) fn reserves_tested_slot(code: &[u32], test: usize, dst: usize) -> bool {
  if code.get(test + 1).is_none_or(|word| word & 63 != 22) {
    return false;
  }
  // Ignore stores and writes below the tested slot. Follow forward guard
  // edges until a new value occupies that slot or a slot above it.
  let mut next = vec![test + 2];
  next.extend(jump_target(code, test + 1).filter(|&target| target > test + 1));
  let mut visited = Vec::new();
  while let Some(pc) = next.pop() {
    let Some(&word) = code.get(pc) else { continue };
    if visited.contains(&pc) {
      continue;
    }
    if visited.len() == 32 {
      break;
    }
    visited.push(pc);
    match fields(word) {
      (0..=6 | 10..=21 | 28 | 36 | 37, a, ..) if a >= dst => {
        if a == dst + 1 {
          return true;
        }
      }
      (22, ..) => next.extend(jump_target(code, pc).filter(|&target| target > pc)),
      (23..=26, ..) if code.get(pc + 1).is_some_and(|word| word & 63 == 22) => {
        next.push(pc + 2);
        next.extend(jump_target(code, pc + 1).filter(|&target| target > pc + 1));
      }
      (27 | 29..=33, ..) => {}
      _ => next.push(pc + 1),
    }
  }
  false
}

pub(super) struct Operand<'a> {
  test: &'a Expr,
  initializer: &'a Expr,
  compare_with: Option<&'a Expr>,
  opcode: usize,
  use_c: bool,
  right_operand: bool,
}

impl<'a> Operand<'a> {
  pub(super) fn from_test(test: &'a Expr, right_operand: bool, n: &Node) -> Option<Self> {
    use Expr::*;
    let (initializer, opcode, use_c, compare_with) = match test {
      Binary(operator, left, right, _) => {
        let (opcode, swapped) = comparison_opcode(operator)?;
        let (value, other) = if right_operand {
          // Preserve the left read when moving the right operand ahead of
          // it. A call or field access may change an exposed local.
          match left.as_ref() {
            Reg(r) | RetainedLocal(r) if !(n.captured | n.cells).contains(*r) => {}
            K(_) | Nil | Bool(_) => {}
            _ => return None,
          }
          (right, left)
        } else {
          (left, right)
        };
        (
          value.as_ref(),
          opcode,
          right_operand ^ swapped,
          Some(other.as_ref()),
        )
      }
      Unary(UnaryOp::Not, value) if !right_operand => (value.as_ref(), 26, false, None),
      value if !right_operand => (value, 26, false, None),
      _ => return None,
    };
    matches!(
      initializer,
      Global(_) | Up(_) | Field(..) | Call(..) | Method(..)
    )
    .then_some(Self {
      test,
      initializer,
      compare_with,
      opcode,
      use_c,
      right_operand,
    })
  }

  fn writes<'b>(&'b self, code: &'b [u32]) -> impl Iterator<Item = (usize, usize)> + 'b {
    code.windows(2).enumerate().filter_map(move |(pc, pair)| {
      let (op, a, b, c, _) = fields(pair[0]);
      if op != self.opcode || pair[1] & 63 != 22 {
        return None;
      }
      let dst = if let Some(other) = self.compare_with {
        let (tested, compared) = if self.use_c { (c, b) } else { (b, c) };
        if tested >= 256 || register_or_constant(other).is_some_and(|rk| rk != compared) {
          return None;
        }
        tested
      } else {
        a
      };
      guard_operand_write(&code[..pc], dst, self.initializer).then_some((pc, dst))
    })
  }

  pub(super) fn matching_slot(&self, code: &[u32], dst: usize) -> bool {
    self.writes(code).any(|(_, slot)| slot == dst)
  }

  pub(super) fn prepared_slots(&self, code: &[u32]) -> Registers {
    self
      .writes(code)
      .fold(Registers::EMPTY, |found, (_, dst)| found | slot(dst))
  }

  pub(super) fn retained_slots(&self, code: &[u32], excluded: Registers) -> Registers {
    self
      .writes(code)
      .fold(Registers::EMPTY, |found, (pc, dst)| {
        if (found | excluded).contains(dst) || !reserves_tested_slot(code, pc, dst) {
          found
        } else {
          found | slot(dst)
        }
      })
  }

  pub(super) fn prepare(&self, dst: usize, local: bool) -> Materialization<'a> {
    let value = Expr::Reg(dst);
    let result = match self.test {
      Expr::Binary(operator, left, right, _) => {
        if self.right_operand {
          binary(operator, left.as_ref().clone(), value)
        } else {
          binary(operator, value, right.as_ref().clone())
        }
      }
      Expr::Unary(UnaryOp::Not, _) => Expr::Unary(UnaryOp::Not, Box::new(value)),
      _ => value,
    };
    Materialization {
      slot: dst,
      initializer: self.initializer,
      result,
      local,
    }
  }
}

pub(super) fn materialize<'a>(
  test: &'a Expr,
  right_operand: bool,
  dst: usize,
  n: &Node,
  local: bool,
) -> Option<Materialization<'a>> {
  let operand = Operand::from_test(test, right_operand, n)?;
  operand
    .matching_slot(&n.f.code, dst)
    .then(|| operand.prepare(dst, local))
}

pub(super) enum Placement {
  Inline,
  Scope,
  AfterTest(Expr),
}

type Arm<'a> = (&'a Expr, &'a [Stmt]);

pub(super) struct LocalGuard<'a> {
  pub earlier_arms: Vec<Arm<'a>>,
  pub placement: Placement,
  pub operand: Materialization<'a>,
  pub later_terms: Vec<&'a Expr>,
  pub arm: &'a [Stmt],
  pub following_arms: Vec<Arm<'a>>,
  pub otherwise: &'a [Stmt],
}

pub(super) fn and_terms(first: Expr, tail: &[&Expr]) -> Expr {
  tail
    .iter()
    .fold(first, |left, right| binary("and", left, (*right).clone()))
}

/// A materialized guard must keep the same tests, in the same order, and
/// introduce its temporary only on paths that evaluate the original operand.
pub(super) fn local_guard<'a>(
  stmt: &'a Stmt,
  n: &Node,
  locals: Registers,
  register_count: usize,
  mut choose: impl FnMut(LayoutChoice) -> bool,
) -> Option<LocalGuard<'a>> {
  let (arms, tail) = branch_arms(stmt);
  let occupied = locals | n.cells | n.captured | stmt.free_registers();
  let private = locals & !(n.cells | n.captured);
  for (arm_index, &(condition, yes)) in arms.iter().enumerate() {
    let (following, otherwise) = match (arm_index, stmt) {
      (0, Stmt::If(_, _, no)) => (&[][..], no.as_slice()),
      _ => (&arms[arm_index + 1..], tail),
    };
    let has_alternate = !following.is_empty() || !otherwise.is_empty();
    let [yes_slot, no_slot] =
      [first_call_slot(yes), first_call_slot(otherwise)].map(|base| base?.checked_sub(1));
    let call_slots = [yes_slot, no_slot.filter(|_| no_slot != yes_slot)];
    let mut terms = Vec::new();
    logical_terms(condition, "and", &mut terms);
    for (index, &term) in terms.iter().enumerate() {
      if index > 0 && has_alternate {
        break;
      }
      let operands = GuardTerm {
        arm: arm_index,
        index,
        term,
        later_terms: &terms[index + 1..],
        call_slots,
      };
      let Some(operand) = operands.choose(n, occupied, private, register_count, &mut choose) else {
        continue;
      };
      let placement = if index > 0 {
        Placement::AfterTest(and_terms(terms[0].clone(), &terms[1..index]))
      } else if arm_index == 0 {
        Placement::Scope
      } else {
        Placement::Inline
      };
      return Some(LocalGuard {
        earlier_arms: arms[..arm_index].to_vec(),
        placement,
        operand,
        later_terms: terms[index + 1..].to_vec(),
        arm: yes,
        following_arms: following.to_vec(),
        otherwise,
      });
    }
  }
  None
}

struct GuardTerm<'a, 'terms> {
  arm: usize,
  index: usize,
  term: &'a Expr,
  later_terms: &'terms [&'a Expr],
  call_slots: [Option<usize>; 2],
}

impl<'a> GuardTerm<'a, '_> {
  fn retained_slot(&self, right: bool, dst: usize) -> LayoutChoice {
    LayoutChoice::RetainGuardOperand(self.arm, self.index, right, dst)
  }

  fn carries_slot(&self, dst: usize) -> bool {
    self
      .later_terms
      .iter()
      .any(|term| term.reads().contains(dst))
  }

  fn choose(
    &self,
    n: &Node,
    occupied: Registers,
    private: Registers,
    register_count: usize,
    choose: &mut impl FnMut(LayoutChoice) -> bool,
  ) -> Option<Materialization<'a>> {
    self
      .call_slots
      .into_iter()
      .flatten()
      .filter(|&dst| !occupied.contains(dst))
      .find_map(|dst| {
        [false, true].into_iter().find_map(|right| {
          let prepared = materialize(self.term, right, dst, n, true)?;
          choose(self.retained_slot(right, dst)).then_some(prepared)
        })
      })
      .or_else(|| {
        let prepared = fallback::materialize(self.term, &n.f.code, private, occupied)?;
        (!self.carries_slot(prepared.slot)
          && choose(LayoutChoice::GuardFallback(self.arm, self.index)))
        .then_some(prepared)
      })
      .or_else(|| self.existing_field_slot(n, private, choose))
      .or_else(|| self.temporary_slot(n, occupied, register_count, choose))
  }

  fn existing_field_slot(
    &self,
    n: &Node,
    private: Registers,
    choose: &mut impl FnMut(LayoutChoice) -> bool,
  ) -> Option<Materialization<'a>> {
    let Expr::Binary(_, left, right, _) = self.term else {
      return None;
    };
    let reads = self.term.reads();
    for (value, right) in [(left, false), (right, true)] {
      let mut seen = Registers::EMPTY;
      for dst in operand::stored_field_slots(value, &n.f.code) {
        if seen.contains(dst)
          || !private.contains(dst)
          || reads.contains(dst)
          || self.carries_slot(dst)
        {
          continue;
        }
        seen |= slot(dst);
        if let Some(prepared) = materialize(self.term, right, dst, n, false) {
          if choose(LayoutChoice::StoreGuardField(
            self.arm, self.index, right, dst,
          )) {
            return Some(prepared);
          }
        }
      }
    }
    None
  }

  fn temporary_slot(
    &self,
    n: &Node,
    occupied: Registers,
    register_count: usize,
    choose: &mut impl FnMut(LayoutChoice) -> bool,
  ) -> Option<Materialization<'a>> {
    let unavailable = self
      .call_slots
      .into_iter()
      .flatten()
      .fold(occupied, |slots, dst| slots | slot(dst));
    [false, true].into_iter().find_map(|right| {
      let operand = Operand::from_test(self.term, right, n)?;
      let slots = operand.retained_slots(&n.f.code, unavailable);
      (0..register_count)
        .filter(|&dst| slots.contains(dst))
        .find_map(|dst| choose(self.retained_slot(right, dst)).then(|| operand.prepare(dst, true)))
    })
  }
}

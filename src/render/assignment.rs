//! Select source layouts for assignments using the original register evidence.

use super::{
  arithmetic_opcode, fallback, guard, logical_terms, register_or_constant, LayoutChoice,
  Materialization, RegisterFrame,
};
use crate::bytecode::fields;
use crate::func::Function;
use crate::ir::{binary, invert_guard, Expr, Node, Stmt, UnaryOp};
use crate::pass::Plan as PlanPass;
use crate::registers::{slot, Registers};
use std::borrow::Cow;
use Expr::*;

pub(super) struct Write<'a> {
  pub target: Cow<'a, Expr>,
  pub value: Cow<'a, Expr>,
  pub local: bool,
}

impl<'a> Write<'a> {
  fn register(slot: usize, value: Cow<'a, Expr>, local: bool) -> Self {
    Self {
      target: Cow::Owned(Reg(slot)),
      value,
      local,
    }
  }
}

pub(super) struct ValueBranch {
  pub condition: Expr,
  pub yes: Expr,
  pub no: Expr,
}

pub(super) enum Plan<'a> {
  Writes(Vec<Write<'a>>),
  ScopedTemporary {
    temporary: usize,
    target: usize,
    value: &'a Expr,
  },
  Guarded {
    initial: Write<'a>,
    condition: Expr,
    body: [Write<'a>; 2],
  },
  Branch {
    target: usize,
    value: ValueBranch,
  },
  Materialized {
    target: &'a Expr,
    operand: Materialization<'a>,
  },
  Receiver {
    index: usize,
    receiver: &'a Expr,
    key: &'a Expr,
    value: &'a Expr,
  },
}

pub(super) struct PlanAssignment<'stmt, 'context, 'code> {
  pub statement: &'stmt Stmt,
  pub node: &'context Node<'code>,
  pub frame: &'context RegisterFrame,
  pub local: bool,
}

impl<'stmt, Choose: FnMut(LayoutChoice) -> Option<usize>> PlanPass<Choose>
  for PlanAssignment<'stmt, '_, '_>
{
  type Output = Option<Plan<'stmt>>;

  fn plan(&self, mut choose: Choose) -> Self::Output {
    let Self {
      statement,
      node: n,
      frame,
      local,
    } = *self;
    let Stmt::Set(targets, values) = statement else {
      return None;
    };
    let targets = targets.as_slice();
    let [value] = values.as_slice() else {
      return None;
    };
    if !local {
      if let [target @ (Reg(_) | Up(_) | Global(_) | Field(..))] = targets {
        if let Some(operand) =
          fallback::for_consumer(statement, value, Some(target), n, frame.locals)
        {
          if choose(LayoutChoice::MaterializeFallback(0)).is_some() {
            return Some(Plan::Materialized { target, operand });
          }
        }
      }
    }
    if let Some(plan) = arithmetic(targets, value, n, frame, local, &mut choose) {
      return Some(plan);
    }
    if let ([Reg(target)], Binary(operator @ ("and" | "or"), ..)) = (targets, value) {
      return logical(*target, operator, value, n, frame, local, &mut choose);
    }
    if let [Field(receiver, key)] = targets {
      if matches!(receiver.as_ref(), Call(..) | Method(..) | Table { .. }) {
        return choose(LayoutChoice::Receiver).map(|index| Plan::Receiver {
          index,
          receiver,
          key,
          value,
        });
      }
    }
    None
  }
}

fn arithmetic<'a>(
  targets: &'a [Expr],
  value: &'a Expr,
  n: &Node,
  frame: &RegisterFrame,
  local: bool,
  choose: &mut impl FnMut(LayoutChoice) -> Option<usize>,
) -> Option<Plan<'a>> {
  let Binary(operator, left, right, _) = value else {
    return None;
  };
  let opcode = arithmetic_opcode(operator)?;
  let private = frame.locals & !(n.captured | n.cells);
  if local {
    let ([Reg(dst)], Some(input @ 0..=255), Some(other)) = (
      targets,
      register_or_constant(left),
      register_or_constant(right),
    ) else {
      return None;
    };
    // Both inputs are available before snapshotting the left operand.
    if !n.captured.contains(*dst)
      && n.f.code.windows(2).any(|pair| {
        matches!(fields(pair[0]), (0, a, b, ..) if a == *dst && b == input)
          && matches!(fields(pair[1]), (op, a, b, c, _) if op == opcode && a == *dst && b == *dst && c == other)
      })
      && choose(LayoutChoice::StageArithmeticLocal).is_some()
    {
      return Some(Plan::Writes(vec![
          Write::register(*dst, Cow::Borrowed(left), true),
          Write::register(*dst, Cow::Owned(binary(operator, Reg(*dst), right.as_ref().clone())), false),
      ]));
    }
    return None;
  }
  match targets {
    [target @ Field(receiver, key)] => {
      let (Reg(receiver), Some(key)) = (receiver.as_ref(), register_or_constant(key)) else {
        return None;
      };
      // A separate write delays the store's receiver and key reads.
      if !private.contains(*receiver) || (key < 256 && !private.contains(key)) {
        return None;
      }
      let result = field_result(&n.f.code, opcode, private, *receiver, key, choose)?;
      Some(Plan::Writes(vec![
        Write::register(result, Cow::Borrowed(value), false),
        Write {
          target: Cow::Borrowed(target),
          value: Cow::Owned(Reg(result)),
          local: false,
        },
      ]))
    }
    [Reg(target)] if private.contains(*target) => {
      if let Some(temporary) = n.f.code.windows(2).find_map(|words| {
        let (op, temporary, ..) = fields(words[0]);
        (op == opcode
          && temporary > *target
          && temporary < frame.register_count
          && !frame.locals.contains(temporary)
          && matches!(fields(words[1]), (0, dst, src, ..) if dst == *target && src == temporary))
        .then_some(temporary)
      }) {
        if choose(LayoutChoice::StagedArithmetic).is_some() {
          return Some(Plan::ScopedTemporary {
            temporary,
            target: *target,
            value,
          });
        }
      }
      let Binary(prefix, ..) = left.as_ref() else {
        return None;
      };
      let prefix = arithmetic_opcode(prefix)?;
      let intermediate =
        prefix_result(&n.f.code, (prefix, opcode), *target, right, private, choose)?;
      Some(Plan::Writes(vec![
        Write::register(intermediate, Cow::Borrowed(left), false),
        Write::register(
          *target,
          Cow::Owned(binary(operator, Reg(intermediate), right.as_ref().clone())),
          false,
        ),
      ]))
    }
    _ => None,
  }
}

fn field_result(
  code: &[u32],
  opcode: usize,
  private: Registers,
  receiver: usize,
  key: usize,
  choose: &mut impl FnMut(LayoutChoice) -> Option<usize>,
) -> Option<usize> {
  let mut seen = Registers::EMPTY;
  for words in code.windows(2) {
    let (op, dst, ..) = fields(words[0]);
    if op == opcode
      && private.contains(dst)
      && dst != receiver
      && dst != key
      && !seen.contains(dst)
      && matches!(fields(words[1]), (9, a, b, c, _) if a == receiver && b == key && c == dst)
    {
      seen |= slot(dst);
      if choose(LayoutChoice::FieldResult(dst)).is_some() {
        return Some(dst);
      }
    }
  }
  None
}

fn prefix_result(
  code: &[u32],
  (prefix, opcode): (usize, usize),
  target: usize,
  right: &Expr,
  private: Registers,
  choose: &mut impl FnMut(LayoutChoice) -> Option<usize>,
) -> Option<usize> {
  let mut seen = Registers::EMPTY;
  let right_reads = right.reads();
  let right_operand = register_or_constant(right);
  for (pc, word) in code.iter().copied().enumerate() {
    let (op, dst, intermediate, operand, _) = fields(word);
    if op != opcode
      || dst != target
      || !private.contains(intermediate)
      || seen.contains(intermediate)
      || right_reads.contains(intermediate)
      || right_operand.is_some_and(|rk| rk != operand)
      || !code[..pc]
        .iter()
        .rev()
        .copied()
        .map(fields)
        .take_while(|(op, ..)| (12..=17).contains(op))
        .find(|(_, a, ..)| *a == intermediate)
        .is_some_and(|(op, ..)| op == prefix)
    {
      continue;
    }
    seen |= slot(intermediate);
    if choose(LayoutChoice::ArithmeticPrefix(intermediate)).is_some() {
      return Some(intermediate);
    }
  }
  None
}

fn logical<'a>(
  target: usize,
  operator: &'static str,
  value: &'a Expr,
  n: &Node,
  frame: &RegisterFrame,
  local: bool,
  choose: &mut impl FnMut(LayoutChoice) -> Option<usize>,
) -> Option<Plan<'a>> {
  let mut terms = Vec::new();
  logical_terms(value, operator, &mut terms);
  if local {
    if let Some(plan) = guarded_negation(target, operator, &terms, n, frame, choose) {
      return Some(plan);
    }
  }
  let cuts =
    if local && terms.len() > 2 && has_logical_initializer_boundary(&n.f.code, target, operator) {
      2..terms.len()
    } else if !local
      && matches!(terms.first(), Some(Field(..)))
      && !(n.captured | frame.cells).contains(target)
      && terms[1..].iter().all(|term| !term.reads().contains(target))
      && has_field_assignment_boundary(&n.f.code, target, operator)
    {
      1..2
    } else {
      0..0
    };
  let cuts: Vec<_> = cuts
    .filter(|&cut| choose(LayoutChoice::LogicalAssignmentSplit(cut)).is_some())
    .collect();
  if !cuts.is_empty() {
    let mut start = 0;
    let writes = cuts
      .into_iter()
      .chain([terms.len()])
      .map(|end| {
        let (first, rest) = if start == 0 {
          (terms[0].clone(), &terms[1..end])
        } else {
          (Reg(target), &terms[start..end])
        };
        let value = combine(operator, first, rest);
        let declare = start == 0 && local;
        start = end;
        Write::register(target, Cow::Owned(value), declare)
      })
      .collect();
    return Some(Plan::Writes(writes));
  }
  logical_branch(target, value, n.f, frame.cells, choose)
    .map(|value| Plan::Branch { target, value })
}

fn guarded_negation<'a>(
  target: usize,
  operator: &'static str,
  terms: &[&'a Expr],
  n: &Node,
  frame: &RegisterFrame,
  choose: &mut impl FnMut(LayoutChoice) -> Option<usize>,
) -> Option<Plan<'a>> {
  let scratch = target + 1;
  if scratch >= frame.register_count || (frame.locals | n.cells).contains(scratch) {
    return None;
  }
  let (cut, guard::GuardedNegation { negation, update }) = (1..terms.len()).find_map(|cut| {
    let candidate = guard::guarded_negation(operator, &terms[cut..], target, &n.f.code)?;
    choose(LayoutChoice::StageGuardNegation(cut)).map(|_| (cut, candidate))
  })?;
  let initial = combine(operator, terms[0].clone(), &terms[1..cut]);
  let condition = if operator == "and" {
    Reg(target)
  } else {
    Unary(UnaryOp::Not, Box::new(Reg(target)))
  };
  Some(Plan::Guarded {
    initial: Write::register(target, Cow::Owned(initial), true),
    condition,
    body: [
      Write::register(scratch, Cow::Borrowed(negation), true),
      Write::register(target, Cow::Owned(update), false),
    ],
  })
}

fn combine(operator: &'static str, first: Expr, tail: &[&Expr]) -> Expr {
  tail.iter().fold(first, |left, right| {
    binary(operator, left, (*right).clone())
  })
}

pub(super) fn logical_branch(
  target: usize,
  value: &Expr,
  f: &Function,
  cells: Registers,
  mut choose: impl FnMut(LayoutChoice) -> Option<usize>,
) -> Option<ValueBranch> {
  if cells.contains(target) {
    return None;
  }
  let mut selected = None;
  for (index, (test, yes, no)) in logical_value_branches(value, f, target)
    .into_iter()
    .enumerate()
  {
    let forward = choose(LayoutChoice::LogicalValueBranches(index, false)).is_some();
    let swapped = choose(LayoutChoice::LogicalValueBranches(index, true)).is_some();
    if forward || swapped {
      selected = Some(if swapped {
        ValueBranch {
          condition: invert_guard(test),
          yes: no,
          no: yes,
        }
      } else {
        ValueBranch {
          condition: test,
          yes,
          no,
        }
      });
    }
  }
  selected
}

fn has_logical_initializer_boundary(code: &[u32], dst: usize, op: &str) -> bool {
  use crate::bytecode::fields;
  use crate::bytecode::jump_target;
  // The first test's jump stops at another test of the same register.
  // An initialized local can hold the first value across that boundary.
  let test = |word| matches!(fields(word), (26, slot, _, sense, _) if slot == dst && (sense != 0) == (op == "or"));
  code.windows(2).enumerate().any(|(pc, pair)| {
    test(pair[0])
      && pair[1] & 63 == 22
      && jump_target(code, pc + 1).is_some_and(|next| {
        next > pc + 2
          && code.get(next).copied().is_some_and(test)
          && code.get(next + 1).is_some_and(|word| word & 63 == 22)
      })
  })
}

fn has_field_assignment_boundary(code: &[u32], dst: usize, op: &str) -> bool {
  use crate::bytecode::fields;
  // The lookup already writes the destination before Lua tests it.
  code.windows(3).any(|words| {
    matches!(fields(words[0]), (6, slot, ..) if slot == dst)
      && matches!(fields(words[1]), (26, slot, _, sense, _) if slot == dst && (sense != 0) == (op == "or"))
      && words[2] & 63 == 22
  })
}

fn logical_value_branches(value: &Expr, f: &Function, dst: usize) -> Vec<(Expr, Expr, Expr)> {
  use crate::bytecode::fields;
  use Expr::{Binary, Bool, Closure, Table};
  let Binary(op @ ("and" | "or"), left, right, _) = value else {
    return Vec::new();
  };
  if *op == "or" {
    if let Binary("and", test, yes, _) = left.as_ref() {
      // A constructor or closure is always truthy, so the other arm
      // cannot run after evaluating it.
      let copied = || {
        f.code.windows(2).any(|words| {
          matches!(fields(words[0]), (0, to, from, ..) if to == dst && from > dst)
            && words[1] & 63 == 22
        })
      };
      let stored = match yes.as_ref() {
        Table { .. } => copied(),
        Closure {
          prototype,
          captures,
          ..
        } => {
          // CLOSURE can write the destination directly. Its upvalue
          // binding words precede the jump over the fallback.
          f.code.iter().enumerate().any(|(pc, &word)| {
            matches!(fields(word), (36, slot, _, _, child) if slot == dst && child == *prototype)
              && f
                .code
                .get(pc + 1 + captures.len())
                .is_some_and(|word| word & 63 == 22)
          }) || copied()
        }
        _ => false,
      };
      if stored {
        return vec![(
          test.as_ref().clone(),
          yes.as_ref().clone(),
          right.as_ref().clone(),
        )];
      }
    }
  }
  let truth = *op == "or";
  if !f.code.iter().any(|&word| {
    matches!(fields(word), (2, slot, literal, 0, _) if slot == dst && literal == usize::from(truth))
  }) {
    return Vec::new();
  }
  let mut terms = Vec::new();
  logical_terms(value, op, &mut terms);
  let prefix = terms[..terms.len() - 1]
    .iter()
    .take_while(|term| term.is_boolean())
    .count();
  let counts: &[usize] = match prefix {
    0 => return Vec::new(),
    1 => &[1],
    _ => &[1, prefix],
  };
  let combine = |parts: &[&Expr]| {
    parts[1..].iter().fold(parts[0].clone(), |left, right| {
      binary(op, left, (*right).clone())
    })
  };
  // Every operand in the prefix short-circuits with the same Boolean
  // value. Lua can use one literal store for all of them.
  counts
    .iter()
    .map(|&count| {
      let (tests, tail) = terms.split_at(count);
      let test = combine(tests);
      let fallback = combine(tail);
      if truth {
        (test, Bool(true), fallback)
      } else {
        (test, fallback, Bool(false))
      }
    })
    .collect()
}

pub(super) enum TailAssignment<'a> {
  Guard { when_truthy: bool, value: &'a Expr },
  Expression(Expr),
}

pub(super) struct BeforeElse<'a> {
  pub prefix: &'a [Stmt],
  pub destination: usize,
  pub assignment: TailAssignment<'a>,
}

pub(super) fn before_else<'a>(
  branch: &'a [Stmt],
  cells: Registers,
  choose: impl FnOnce(&Stmt, LayoutChoice) -> bool,
) -> Option<BeforeElse<'a>> {
  let (last, prefix) = branch.split_last()?;
  let (destination, operator, value, explicit_guard) = guarded_assignment(last)?;
  if cells.contains(destination) || !choose(last, LayoutChoice::GuardedAssignment) {
    return None;
  }
  // A guard's pending jumps can share the jump over the else arm.
  // A completed value expression still ends at its own assignment.
  let assignment = if explicit_guard {
    TailAssignment::Guard {
      when_truthy: operator == "and",
      value,
    }
  } else {
    TailAssignment::Expression(binary(operator, Reg(destination), value.clone()))
  };
  Some(BeforeElse {
    prefix,
    destination,
    assignment,
  })
}

fn guarded_assignment(stmt: &Stmt) -> Option<(usize, &'static str, &Expr, bool)> {
  use Expr::{Binary, Reg, RetainedLocal, Unary};
  match stmt {
    Stmt::Set(lhs, rhs) => match (lhs.as_slice(), rhs.as_slice()) {
      ([Reg(dst)], [Binary(op @ ("and" | "or"), left, right, _)]) if matches!(left.as_ref(), Reg(src) | RetainedLocal(src) if src == dst) => {
        Some((*dst, *op, right, true))
      }
      _ => None,
    },
    Stmt::If(test, yes, no) => {
      let (assignment, sense) = match (yes.as_slice(), no.as_slice()) {
        ([stmt], []) => (stmt, true),
        ([], [stmt]) => (stmt, false),
        _ => return None,
      };
      let (test, sense) = match test {
        Unary(UnaryOp::Not, value) => (value.as_ref(), !sense),
        value => (value, sense),
      };
      let (Reg(src) | RetainedLocal(src)) = test else {
        return None;
      };
      let Stmt::Set(lhs, rhs) = assignment else {
        return None;
      };
      match (lhs.as_slice(), rhs.as_slice()) {
        ([Reg(dst)], [value]) if dst == src => {
          Some((*dst, if sense { "and" } else { "or" }, value, false))
        }
        _ => None,
      }
    }
    _ => None,
  }
}

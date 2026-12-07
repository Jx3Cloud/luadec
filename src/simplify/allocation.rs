//! Read compiler allocation evidence from the structured IR.
use crate::ir::{Expr, Stmt, UnaryOp};
use crate::registers::{slot as bit, Registers as Live};
use Expr::*;

pub(super) fn operand_frame_base(statement: &Stmt) -> Option<usize> {
  match statement {
    Stmt::Call { base, .. } => Some(*base),
    Stmt::For(first, ..) | Stmt::Each(first, ..) => first.checked_sub(3),
    Stmt::Return {
      base: Some(base),
      values,
    } if !values.is_empty() && !super::reads(values).contains(*base) => Some(*base),
    Stmt::Set(_, values) => match values.as_slice() {
      [Call(_, _, base) | Method(_, _, _, base) | Table { base, .. }] => Some(*base),
      _ => None,
    },
    _ => None,
  }
}

pub(super) fn lower_rk(operand: &Expr, limit: usize, cells: Live) -> bool {
  match operand {
    Reg(r) | RetainedLocal(r) => *r < limit && !cells.contains(*r),
    K(index) => *index < 256,
    _ => false,
  }
}

fn lower_test(condition: &Expr, limit: usize, cells: Live) -> bool {
  let rk = |operand: &Expr| lower_rk(operand, limit, cells);
  rk(condition)
    || matches!(condition, Binary("==" | "~=" | "<" | "<=" | ">" | ">=", a, b, _)
      if rk(a) && rk(b))
}

pub(super) fn uses_only_lower_registers(stmt: &Stmt, limit: usize, cells: Live) -> bool {
  let local = |register| register < limit && !cells.contains(register);
  let rk = |operand: &Expr| lower_rk(operand, limit, cells);
  let binary_rk = |expr: &Expr, operators: &[&str]| matches!(expr, Binary(op, a, b, _) if operators.contains(op) && rk(a) && rk(b));
  match stmt {
    Stmt::Set(targets, values) => match (targets.as_slice(), values.as_slice()) {
      ([Reg(r)], [value]) if local(*r) => {
        rk(value)
          || matches!(value, Bool(_) | Nil)
          || binary_rk(value, &["+", "-", "*", "/", "%", "^"])
      }
      ([Field(table, key)], [value]) => {
        matches!(table.as_ref(), Reg(r) | RetainedLocal(r) if local(*r)) && rk(key) && rk(value)
      }
      _ => false,
    },
    Stmt::If(condition, yes, no) => {
      lower_test(condition, limit, cells)
        && yes
          .iter()
          .chain(no)
          .all(|stmt| uses_only_lower_registers(stmt, limit, cells))
    }
    Stmt::Empty => true,
    _ => false,
  }
}

// A simple condition can share the frame of its first allocating branch.
pub(super) fn branch_allocates_at(body: &[Stmt], base: usize, cells: Live) -> bool {
  let Some(first) = body
    .iter()
    .find(|stmt| !uses_only_lower_registers(stmt, base, cells))
  else {
    return false;
  };
  match first {
    Stmt::Call { base: call, .. } => *call == base,
    Stmt::Set(to, from) => matches!((to.first(), from.as_slice()),
      (Some(Reg(dst)), [Call(_, _, call) | Method(_, _, _, call)]) if *dst == base && *call == base),
    Stmt::If(test, yes, no) if lower_test(test, base, cells) => {
      branch_allocates_at(yes, base, cells) || branch_allocates_at(no, base, cells)
    }
    _ => false,
  }
}

pub(super) fn first_test(mut expression: &Expr) -> &Expr {
  while let Binary("and" | "or", first, _, _)
  | Unary(UnaryOp::Not | UnaryOp::MaterializedNot, first) = expression
  {
    expression = first;
  }
  expression
}

// Look for the register in the first test of the choice. A register used
// inside an operand's computation does not get its own slot for the test.
pub(super) fn choice_tests_register(expression: &Expr, register: usize) -> bool {
  let reads_register =
    |operand: &Expr| matches!(operand, Reg(r) | RetainedLocal(r) if *r == register);
  match first_test(expression) {
    Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) => {
      reads_register(left) || reads_register(right)
    }
    operand => reads_register(operand),
  }
}

pub(super) fn guard_call_at(test: &Expr, slot: usize) -> bool {
  let call =
    |value: &Expr| matches!(value, Call(_, _, base) | Method(_, _, _, base) if *base == slot);
  let existing = |value: &Expr| lower_rk(value, slot, Live::EMPTY);
  match test {
    Unary(UnaryOp::Not | UnaryOp::MaterializedNot, test) => guard_call_at(test, slot),
    Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) => {
      (call(left) && existing(right)) || (existing(left) && call(right))
    }
    _ => call(test),
  }
}

// A call tested on its own or against an RK constant starts above the
// enclosing locals. Its result may still be in a separate register write.
pub(super) fn locals_below_test_call(test: &Expr, preceding: Option<&Stmt>) -> Live {
  let is_rk_constant = |expr: &Expr| matches!(expr, K(index) if *index < 256);
  // The first test starts with no short-circuit temporaries reserved.
  let operand = match first_test(test) {
    Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) if is_rk_constant(left) => {
      right.as_ref()
    }
    Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) if is_rk_constant(right) => {
      left.as_ref()
    }
    operand => operand,
  };
  match (operand, preceding) {
    (Call(_, _, base) | Method(_, _, _, base), _) => Live::below(*base),
    (Reg(result), Some(Stmt::Set(to, from)))
      if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [Call(_, _, base) | Method(_, _, _, base)]) if dst == result && base == result) =>
    {
      Live::below(*result)
    }
    _ => Live::EMPTY,
  }
}

pub(super) fn guard_keeps_initializer(
  following: &[(Stmt, Live)],
  slot: usize,
  cells: Live,
) -> bool {
  let Some(((Stmt::If(test, yes, no), _), after)) = following.split_last() else {
    return false;
  };
  if test.reads().contains(slot) {
    return false;
  }
  // A branch writing a field back into the local leaves it reserved for
  // the first call after the join.
  guard_call_at(test, slot + 1)
    // A loop's hidden controls start above all enclosing locals. Lower
    // writes before the loop leave that frame intact.
    || [yes, no].into_iter().any(|arm| {
      let setup = arm.iter().find(|stmt| !uses_only_lower_registers(stmt, slot, cells));
      matches!(setup, Some(Stmt::For(first, ..) | Stmt::Each(first, ..))
        if first.checked_sub(3) == Some(slot + 1))
    })
    || matches!(after.last(), Some((Stmt::Call { base, .. }, _)) if *base == slot + 1)
      && [(yes, no), (no, yes)].iter().any(|(arm, other)| {
        other.is_empty()
          && matches!(arm.as_slice(), [Stmt::Set(to, from)]
          if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [Field(..)]) if *dst == slot))
      })
}

pub(super) fn branch_updates_outer_local_before_call_results(arm: &[Stmt], guard: usize) -> bool {
  let [update @ Stmt::Set(target, value), Stmt::Set(results, call), ..] = arm else {
    return false;
  };
  matches!((target.as_slice(), value.as_slice()), ([Reg(outer)], [Call(..) | Method(..)])
    if *outer < guard)
    && !update.free_registers().contains(guard)
    && matches!(call.as_slice(), [Call(..) | Method(..)])
    && results.len() > 1
    && results
      .iter()
      .enumerate()
      .all(|(offset, target)| matches!(target, Reg(result) if *result == guard + 1 + offset))
}

// An outer-local update can leave the comparison operand reserved below
// the temporaries for a second test in the loop body.
pub(super) fn loop_branch_reserves_guard(
  arm: &[Stmt],
  guard: usize,
  outer: Live,
  cells: Live,
) -> bool {
  let [update @ Stmt::Set(targets, _), setup @ .., Stmt::Set(result, call), Stmt::If(test, ..)] =
    arm
  else {
    return false;
  };
  matches!(targets.as_slice(), [Reg(slot)] if outer.contains(*slot))
    && uses_only_lower_registers(update, guard, cells)
    && setup.iter().all(|stmt| {
      matches!(stmt, Stmt::Set(to, _)
      if matches!(to.as_slice(), [Reg(slot)] if *slot > guard))
    })
    && matches!((result.as_slice(), call.as_slice()),
      ([Reg(slot)], [Call(..) | Method(..)]) if *slot == guard + 1)
    && choice_tests_register(test, guard + 1)
}

// Method preparation can still contain the receiver copy before SELF is folded.
pub(super) fn following_call_at(following: &[(Stmt, Live)], slot: usize) -> bool {
  match following {
    [.., (Stmt::Set(to, from), _), (Stmt::Set(copy, _), _)]
      if matches!((to.as_slice(), from.as_slice(), copy.as_slice()),
        ([Reg(base)], [Call(callee, args, _)], [Reg(receiver)])
          if *base == slot && *receiver == slot + 1
            && matches!(&**callee, Field(table, _) if matches!(&**table, Reg(saved) if saved == receiver))
            && matches!(args.first(), Some(Reg(saved)) if saved == receiver)) =>
    {
      true
    }
    [.., (Stmt::Set(to, from), _)] => {
      // A recovered assignment can expose the same allocation through
      // its call, after the result slots have disappeared from the IR.
      if let [Spread(call) | SingleResult(call)] = from.as_slice() {
        let locals = to.iter().fold(Live::EMPTY, |locals, target| match target {
          RetainedLocal(dst) => locals | bit(*dst),
          _ => locals,
        });
        let local = |expr: &Expr| matches!(expr, Reg(r) | RetainedLocal(r) if *r < slot && !locals.contains(*r));
        if matches!(call.as_ref(), Call(_, _, base) | Method(_, _, _, base) if *base == slot)
          && to.iter().all(|target| match target {
            Field(table, key) => {
              local(table) && (local(key) || matches!(key.as_ref(), K(k) if *k < 256))
            }
            RetainedLocal(dst) => *dst < slot,
            Up(_) | Global(_) => true,
            _ => false,
          })
        {
          return true;
        }
      }
      matches!(from.as_slice(), [Call(..) | Method(..)])
        && !to.is_empty()
        && to
          .iter()
          .enumerate()
          .all(|(offset, target)| matches!(target, Reg(dst) if *dst == slot + offset))
    }
    [.., (Stmt::Call { base, .. }, _)] => *base == slot,
    _ => false,
  }
}

// A captured-table store can use the first temporary above a receiver
// local. An adjacent, simple notification guard exposes that call base.
pub(super) fn field_store_before_guarded_call(following: &[(Stmt, Live)], slot: usize) -> bool {
  let [.., (Stmt::If(test, yes, no), _), (Stmt::Set(to, from), _)] = following else {
    return false;
  };
  let is_lower = |expr: &Expr| lower_rk(expr, slot, Live::EMPTY);
  matches!((to.as_slice(), from.as_slice()), ([Field(table, key)], [value])
    if matches!(table.as_ref(), Up(_)) && is_lower(key) && is_lower(value))
    && matches!(test, Reg(r) | RetainedLocal(r) if *r < slot)
    && [(yes, no), (no, yes)].into_iter().any(|(arm, other)| {
      other.is_empty() && matches!(arm.as_slice(), [Stmt::Call { base, .. }] if *base == slot + 1)
    })
}

// A call with an open last argument may still have its argument setup
// between the callee lookup and the call in this simplification pass.
pub(super) fn following_open_call_at(following: &[(Stmt, Live)], slot: usize) -> bool {
  let mut statements = following.iter().rev();
  if !matches!(statements.next(), Some((Stmt::Set(to, from), _))
    if matches!((to.as_slice(), from.as_slice()), ([Reg(base)], [Global(_) | Up(_)]) if *base == slot))
  {
    return false;
  }
  for (stmt, _) in statements {
    match stmt {
      Stmt::Set(to, _) if matches!(to.as_slice(), [Reg(temp)] if *temp > slot) => continue,
      Stmt::Call {
        base,
        expression: Call(callee, args, _),
      } => {
        return *base == slot
          && matches!(&**callee, Reg(callee) if *callee == slot)
          && matches!(args.last(), Some(Spread(_)));
      }
      _ => break,
    }
  }
  false
}

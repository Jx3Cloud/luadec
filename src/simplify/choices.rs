//! Fold branches into value expressions when the selected value and return arity are preserved.
use crate::ir::{binary, boolean, negate, Expr, Stmt, UnaryOp};
use crate::registers::{slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use Expr::*;

// Recover lazy value expressions while retaining explicit scalar assignments.
pub(super) fn value_choice(
  test: &Expr,
  yes: &[Stmt],
  no: &[Stmt],
  pins: Live,
  parameters: Live,
  optimization: OptimizationLevel,
) -> Option<Stmt> {
  fn assignment(arm: &[Stmt]) -> Option<(usize, &Expr)> {
    let [Stmt::Set(to, values)] = arm else {
      return None;
    };
    let ([Reg(dst)], [value]) = (&to[..], &values[..]) else {
      return None;
    };
    Some((*dst, value))
  }
  let (dst, yes) = assignment(yes)?;
  let unchanged = Reg(dst);
  let keeps_dst = no.is_empty();
  let no = match assignment(no) {
    Some((other, value)) if other == dst => value,
    // A test of a different register followed by a copy is an explicit
    // branch. Folding it would introduce a TESTSET for the destination.
    None if keeps_dst && test.reads().contains(dst) && pins & bit(dst) == Live::EMPTY => &unchanged,
    _ => return None,
  };
  // A fallback built above the destination was assigned to an existing local.
  if optimization == OptimizationLevel::Roundtrip
    && keeps_dst
    && !parameters.contains(dst)
    && matches!(yes, Table { base, .. } if *base > dst)
  {
    return None;
  }
  let value = if let Some(value) = retained_value(test, yes, no) {
    value
  } else if keeps_dst
    || optimization == OptimizationLevel::Roundtrip && matches!((yes, no), (Bool(_), Bool(_)))
  {
    return None;
  } else if let Some(value) = boolean_choice(test, yes, no) {
    value
  } else if matches!(yes, Table { .. } | Closure { .. }) {
    if optimization == OptimizationLevel::Roundtrip
      && matches!((yes, no), (Table { base: left, .. }, Table { base: right, .. })
        if *left > dst && *right > dst)
    {
      // Folding the two assignments inserts a truth test for the first
      // constructor and compiles it into the destination instead of a temporary.
      return None;
    }
    // Constructors can reach this pass before they form a single operand.
    binary("or", binary("and", test.clone(), yes.clone()), no.clone())
  } else {
    return None;
  };
  Some(Stmt::Set(vec![Reg(dst)], vec![value]))
}

fn retained_value(test: &Expr, yes: &Expr, no: &Expr) -> Option<Expr> {
  // TESTSET can copy the tested register into the result on one edge.
  // A Lua short-circuit expression returns that exact value on the same edge.
  let (tested, truthy, falsy) = match test {
    Unary(UnaryOp::Not, e) => (&**e, no, yes),
    _ => (test, yes, no),
  };
  let is_tested = |value: &Expr| match (value, tested) {
    (Reg(value), Reg(tested)) | (RetainedLocal(value), RetainedLocal(tested)) => value == tested,
    _ => false,
  };
  if is_tested(truthy) {
    Some(binary("or", tested.clone(), falsy.clone()))
  } else if is_tested(falsy) {
    Some(binary("and", tested.clone(), truthy.clone()))
  } else {
    None
  }
}

fn boolean_choice(test: &Expr, yes: &Expr, no: &Expr) -> Option<Expr> {
  let condition = |positive| {
    boolean(if positive {
      test.clone()
    } else {
      negate(test.clone())
    })
  };
  let choose = |op, positive, value: &Expr| binary(op, condition(positive), value.clone());
  Some(match (yes, no) {
    (Bool(a), Bool(b)) if a != b => condition(*a),
    (Bool(_), Bool(_)) => return None,
    (Bool(true), rhs) => choose("or", true, rhs),
    (Bool(false), rhs) => choose("and", false, rhs),
    (rhs, Bool(true)) => choose("or", false, rhs),
    (rhs, Bool(false)) => choose("and", true, rhs),
    _ => return None,
  })
}

// Returning a call or varargs can expose zero, one, or many values. A Lua
// logical operator always returns one. Only fold arms with fixed arity.
fn returned_value(arm: &[Stmt]) -> Option<&Expr> {
  let [Stmt::Return { values, .. }] = arm else {
    return None;
  };
  let [value] = &values[..] else { return None };
  (!matches!(value, Spread(_))).then_some(value)
}

// In a branch only truthiness is observed. This also holds for both sides
// of a logical operator in that branch, but a comparison or call can observe
// the operand's actual type, so stop there.
fn simplify_test(test: &mut Expr) {
  match test {
    Unary(UnaryOp::Not, inner) => {
      if let Unary(UnaryOp::Not, value) = &mut **inner {
        *test = std::mem::replace(&mut **value, Nil);
        simplify_test(test);
      } else {
        simplify_test(inner);
      }
    }
    Binary("and" | "or", left, right, _) => {
      simplify_test(left);
      simplify_test(right);
    }
    _ => {}
  }
}

pub(super) fn fold_returns(body: &mut Vec<Stmt>, fold_values: bool) {
  for stmt in body.iter_mut() {
    match stmt {
      Stmt::If(test, yes, no) => {
        simplify_test(test);
        fold_returns(yes, fold_values);
        fold_returns(no, fold_values);
      }
      Stmt::ElseIf(arms, tail) => {
        for (test, arm) in arms {
          simplify_test(test);
          fold_returns(arm, fold_values);
        }
        fold_returns(tail, fold_values);
      }
      Stmt::While(_, test, b, ..) | Stmt::Repeat(b, test, ..) => {
        simplify_test(test);
        fold_returns(b, fold_values);
      }
      Stmt::For(_, _, b, _) | Stmt::Each(_, _, _, b, _) | Stmt::Locals(_, b, ..) => {
        fold_returns(b, fold_values)
      }
      _ => {}
    }
  }
  // Combining explicit returns may replace a TEST and branch with TESTSET.
  if !fold_values {
    return;
  }
  // Only a terminal branch can become a return statement in Lua source.
  // Keep a long dispatcher as separate arms so the expression stays readable.
  let mut following = body.pop_if(|s| matches!(s, Stmt::Return { .. }));
  for _ in 0..2 {
    let Some(stmt) = body.last_mut() else { break };
    let (test, yes, no) = match stmt {
      Stmt::If(test, yes, no) => (&*test, &*yes, &*no),
      Stmt::ElseIf(arms, no) => {
        let (test, yes) = arms.last().unwrap();
        (test, yes, &*no)
      }
      _ => break,
    };
    let no = if no.is_empty() {
      following.as_slice()
    } else {
      no
    };
    let (Some(yes), Some(no)) = (returned_value(yes), returned_value(no)) else {
      break;
    };
    // Separate Boolean returns encode control flow. Only combine the
    // arms when short-circuiting preserves the tested value itself.
    let Some(value) = retained_value(test, yes, no) else {
      break;
    };
    let result = Stmt::Return {
      base: None,
      values: vec![value],
    };
    if let Stmt::ElseIf(arms, tail) = stmt {
      if arms.len() > 1 {
        arms.pop();
        *tail = vec![result];
        // Earlier arms can still fall through to the following statement.
        continue;
      }
    }
    body.pop();
    following = Some(result);
  }
  body.extend(following);
}

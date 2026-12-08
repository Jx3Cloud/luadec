//! Select source layouts for call arguments and return values.

use super::{
  fallback, fits_expression, guard, operand, LayoutChoice, Materialization, RegisterFrame,
};
use crate::bytecode::fields;
use crate::func::{Constant, Layout};
use crate::ir::{binary, Expr, Node, Stmt, UnaryOp};
use crate::pass::Plan;
use crate::registers::{range, Registers};

pub(super) enum ReturnPlan<'a> {
  Materialized(Materialization<'a>),
  Array {
    first: usize,
    fields: &'a [(Option<Expr>, Expr)],
  },
  Value(Expr),
  Local {
    target: usize,
    value: &'a Expr,
    declare: bool,
  },
  Values(Vec<Expr>),
}

pub(super) struct PlanReturn<'stmt, 'context, 'code> {
  pub statement: &'stmt Stmt,
  pub node: &'context Node<'code>,
  pub frame: &'context RegisterFrame,
}

impl<'stmt, Choose: FnMut(LayoutChoice) -> bool> Plan<Choose> for PlanReturn<'stmt, '_, '_> {
  type Output = Option<ReturnPlan<'stmt>>;

  fn plan(&self, mut choose: Choose) -> Self::Output {
    let Self {
      statement: stmt,
      node: n,
      frame,
    } = *self;
    let Stmt::Return { base, values } = stmt else {
      return None;
    };
    if let [value] = values.as_slice() {
      if let Some(operand) = fallback::for_consumer(stmt, value, None, n, frame.locals) {
        if choose(LayoutChoice::MaterializeFallback(0)) {
          return Some(ReturnPlan::Materialized(operand));
        }
      }
      if let Some(target) = *base {
        if let Some((first, fields)) = returned_array(value, target, n, frame.locals) {
          if choose(LayoutChoice::ReturnedArray) {
            return Some(ReturnPlan::Array { first, fields });
          }
        }
        if let Some(coerced) = whole_boolean(
          value,
          target,
          &n.f.code,
          |word| matches!(fields(word), (30, result, 2, ..) if result == target),
        ) {
          if choose(LayoutChoice::BooleanReturn) {
            return Some(ReturnPlan::Value(coerced));
          }
        }
        let bound = frame.locals.contains(target);
        if (bound || matches!(value, Expr::Reg(_) | Expr::RetainedLocal(_)))
          && !(n.captured | frame.cells).contains(target)
          && return_local_write(&n.f.code, target, value)
          && choose(LayoutChoice::ReturnLocal)
        {
          return Some(ReturnPlan::Local {
            target,
            value,
            declare: !bound,
          });
        }
      }
    }
    false_fallback_values(values, choose).map(ReturnPlan::Values)
  }
}

fn returned_array<'a>(
  value: &'a Expr,
  target: usize,
  n: &Node,
  locals: Registers,
) -> Option<(usize, &'a [(Option<Expr>, Expr)])> {
  let Expr::Table { base, fields, .. } = value else {
    return None;
  };
  if *base != target || fields.is_empty() {
    return None;
  }
  let first = operand::returned_array_base(&n.f.code, target, fields.len())?;
  let locals = locals | n.cells;
  let staged = range(first, target);
  (locals == Registers::below(first)
    && n.captured & staged == Registers::EMPTY
    && fields.iter().all(|(key, item)| {
      key.is_none()
        && !matches!(item, Expr::Spread(_))
        && item.reads() & !locals == Registers::EMPTY
    }))
  .then_some((first, fields))
}

pub(super) fn call(
  expression: &Expr,
  code: &[u32],
  choose: impl FnOnce(LayoutChoice) -> bool,
) -> Option<Expr> {
  boolean_call_argument(expression, code).filter(|_| choose(LayoutChoice::BooleanCallArgument))
}

pub(super) fn false_fallback_values(
  values: &[Expr],
  mut choose: impl FnMut(LayoutChoice) -> bool,
) -> Option<Vec<Expr>> {
  let mut alternatives = None;
  for (index, value) in values.iter().enumerate() {
    if let Some(value) = guard::false_fallback(value) {
      if choose(LayoutChoice::FalseFallback(index)) {
        alternatives.get_or_insert_with(|| values.to_vec())[index] = value;
      }
    }
  }
  alternatives
}

fn whole_boolean(
  value: &Expr,
  base: usize,
  code: &[u32],
  consumes_result: impl Fn(u32) -> bool,
) -> Option<Expr> {
  fn strip(value: &Expr, changed: &mut bool) -> Expr {
    match value {
      Expr::Binary(op @ ("and" | "or"), left, right, _) => {
        binary(op, strip(left, changed), strip(right, changed))
      }
      Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) => match inner.as_ref() {
        Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, operand) => {
          *changed = true;
          operand.as_ref().clone()
        }
        _ => value.clone(),
      },
      _ => value.clone(),
    }
  }

  // Lua can leave the final operand's two NOTs before the short-circuit
  // boolean loads. Rebuild that source form when all outcomes are booleans.
  if !matches!(value, Expr::Binary("and" | "or", ..))
    || !value.is_boolean()
    || !code.windows(6).any(|words| {
      matches!(fields(words[0]), (19, intermediate, ..)
        if matches!(fields(words[1]), (19, result, from, ..)
          if intermediate == from && result == base))
        && words[2] & 63 == 22
        && operand::boolean_result(words[3], words[4]) == Some(base)
        && consumes_result(words[5])
    })
  {
    return None;
  }
  let mut changed = false;
  let inner = strip(value, &mut changed);
  // Each and/or edge only tests truthiness. One outer conversion preserves
  // both the short-circuit order and the strict boolean result.
  let result = Expr::Unary(
    UnaryOp::Not,
    Box::new(Expr::Unary(UnaryOp::Not, Box::new(inner))),
  );
  (changed && fits_expression(&result)).then_some(result)
}

fn boolean_call_argument(call: &Expr, code: &[u32]) -> Option<Expr> {
  let (arguments, base, first_arg) = match call {
    Expr::Call(_, args, base) => (args, *base, *base + 1),
    Expr::Method(_, _, args, base) => (args, *base, *base + 2),
    _ => return None,
  };
  let (last, earlier) = arguments.split_last()?;
  let argument = first_arg + earlier.len();
  let boolean = whole_boolean(last, argument, code, |word| {
    matches!(fields(word), (28, callee, count, ..)
      if callee == base && callee + count == argument + 1)
  })?;
  let args = earlier.iter().cloned().chain([boolean]).collect();
  Some(match call {
    Expr::Call(callee, _, _) => Expr::Call(callee.clone(), args, base),
    Expr::Method(receiver, name, _, _) => Expr::Method(receiver.clone(), name.clone(), args, base),
    _ => unreachable!(),
  })
}

pub(super) fn assigned_boolean<'stmt>(
  statement: &'stmt Stmt,
  node: &Node,
  frame: &RegisterFrame,
) -> Option<ReturnPlan<'stmt>> {
  let Stmt::Return {
    base: Some(target),
    values,
  } = statement
  else {
    return None;
  };
  let [value @ Expr::Binary(..)] = values.as_slice() else {
    return None;
  };
  // Lua wrote the boolean into an existing local before returning it.
  // Returning the expression directly would allocate above that local.
  (frame.locals.contains(*target)
    && !(node.captured | frame.cells).contains(*target)
    && value.is_boolean()
    && return_local_write(&node.f.code, *target, value))
  .then_some(ReturnPlan::Local {
    target: *target,
    value,
    declare: false,
  })
}

fn return_local_write(code: &[u32], dst: usize, value: &Expr) -> bool {
  if matches!(value, Expr::Binary(..)) && value.is_boolean() {
    return code.windows(3).any(|words| {
      operand::boolean_result(words[0], words[1]) == Some(dst)
        && matches!(fields(words[2]), (30, slot, 2, ..) if slot == dst)
    });
  }
  if !matches!(
    value,
    Expr::Reg(_)
      | Expr::RetainedLocal(_)
      | Expr::K(_)
      | Expr::Bool(_)
      | Expr::Nil
      | Expr::PaddedNil
  ) {
    return false;
  }
  code.windows(2).any(|words| {
    if !matches!(fields(words[1]), (30, slot, 2, _, _) if slot == dst) {
      return false;
    }
    match (fields(words[0]), value) {
      ((0, to, from, _, _), Expr::Reg(r) | Expr::RetainedLocal(r)) => {
        to == dst && from == *r && to != from
      }
      ((1, to, _, _, k), Expr::K(index)) => to == dst && k == *index,
      ((2, to, bit, 0, _), Expr::Bool(value)) => to == dst && bit == usize::from(*value),
      ((3, to, end, _, _), Expr::Nil | Expr::PaddedNil) => to == dst && end == dst,
      _ => false,
    }
  })
}

pub(super) fn is_negative_zero(layout: Layout, value: &Constant) -> bool {
  !layout.integral
    && matches!(
      (layout.number, value),
      (4, Constant::Number(0x8000_0000)) | (8, Constant::Number(0x8000_0000_0000_0000))
    )
}

pub(super) fn signed_zero_literal(
  n: &Node,
  body: &[Stmt],
  layout: Layout,
  choose: impl FnOnce(&Stmt, LayoutChoice) -> bool,
) -> bool {
  let Some(first) = body.first() else {
    return false;
  };
  // Stock Lua interns both signs of zero as one literal. When both are
  // present the negative value must still be produced at runtime.
  !n.f.constants.contains(&Constant::Number(0))
    && n
      .f
      .constants
      .iter()
      .any(|value| is_negative_zero(layout, value))
    && choose(first, LayoutChoice::SignedZeroLiteral)
}

//! Recover operand setup that must be kept with the capture it creates.
use super::assignments::{assignment_setup_start, copied_results, single_store};
use super::liveness::{before, live_in};
use super::{
  constructor_frame, expression_captures, new_captures, simplify_expr, substitute_with_cells,
  Simplification,
};
use crate::func::Constant;
use crate::ir::{Expr, Stmt};
use crate::pass::Plan;
use crate::registers::{range, Registers as Live};
use crate::source::OptimizationLevel;
use std::borrow::Cow;
use Expr::*;

fn preceding_scalar_initializers(body: &[Stmt], start: usize, base: usize, pins: Live) -> usize {
  let count = body[..start].iter().rev().zip((0..base).rev())
    .take_while(|(stmt, slot)| !pins.contains(*slot) && matches!(stmt, Stmt::Set(to, from)
      if matches!((to.as_slice(), from.as_slice()), ([Reg(r)], [K(_) | Bool(_) | Nil]) if r == slot)))
    .count();
  start - count
}

fn loaded_field_closure_start(
  body: &[Stmt],
  capture: usize,
  pins: Live,
  try_register_lifetimes: bool,
) -> Option<usize> {
  let [Stmt::Set(result, value), Stmt::Set(target, source)] = body.get(capture..capture + 2)?
  else {
    return None;
  };
  let ([Reg(closure)], [Closure { .. }], [Field(receiver, key)], [Reg(stored)]) = (
    result.as_slice(),
    value.as_slice(),
    target.as_slice(),
    source.as_slice(),
  ) else {
    return None;
  };
  let Reg(receiver) = receiver.as_ref() else {
    return None;
  };
  if closure != stored {
    return None;
  }

  let previous = capture.checked_sub(1)?;
  if let Reg(key) = key.as_ref() {
    let local_receiver = pins.contains(*receiver) || value[0].reads().contains(*receiver);
    if (*receiver + 1 < *key || *receiver < *key && local_receiver)
      && *closure == key + 1
      && !pins.contains(*key)
    {
      if matches!(single_store(&body[previous]),
        Some((Reg(slot), K(constant))) if slot == key && *constant >= 256)
      {
        // The native receiver needs no setup. Keep the wide constant's
        // LOADK with the closure and field store across the capture cut.
        return Some(previous);
      }
    }
  }
  if pins.contains(*receiver) {
    return None;
  }

  let start = match key.as_ref() {
    K(_) => previous,
    // Keys beyond the constant operand limit are loaded before CLOSURE.
    Reg(key) if *key == receiver + 1 && *closure == key + 1 && !pins.contains(*key) => {
      let Stmt::Set(target, value) = &body[previous] else {
        return None;
      };
      if !matches!((target.as_slice(), value.as_slice()), ([Reg(slot)], [K(_)]) if slot == key) {
        return None;
      }
      previous.checked_sub(1)?
    }
    _ => return None,
  };
  // Keep the lookup and store together before later captures can pin the
  // same register for an unrelated local.
  let (Reg(slot), value) = single_store(&body[start])? else {
    return None;
  };
  let field_receiver = matches!(value, Field(table, key)
    if matches!(table.as_ref(), Reg(table) | RetainedLocal(table) if table < receiver)
      && matches!(key.as_ref(), K(index) if *index < 256));
  if slot != receiver
    || !(matches!(value, Global(_))
      || field_receiver
      || try_register_lifetimes && matches!(value, Up(_)))
  {
    return None;
  }
  // Keep adjacent declarations in this window when the loaded receiver
  // is the first temporary above them. A computed key can reserve another.
  let temporaries = capture - start;
  Some(
    if try_register_lifetimes && *closure == receiver + temporaries {
      preceding_scalar_initializers(body, start, *receiver, pins)
    } else {
      start
    },
  )
}

fn arithmetic_closure_start(body: &[Stmt], capture: usize, pins: Live) -> Option<usize> {
  let (
    Reg(closure),
    Closure {
      base: allocation, ..
    },
  ) = single_store(body.get(capture)?)?
  else {
    return None;
  };
  let (Reg(base), Binary("+" | "-" | "*" | "/" | "%" | "^", left, right, _)) =
    single_store(body.get(capture + 1)?)?
  else {
    return None;
  };
  let (Field(table, key), Reg(stored)) = single_store(body.get(capture + 2)?)? else {
    return None;
  };
  if base != stored
    || closure != allocation
    || *closure != *base + 1
    || !matches!(&**left, Reg(r) if r == base)
    || !matches!(&**right, Reg(r) if r == closure)
    || !matches!(&**table, Reg(r) | RetainedLocal(r) if r < base)
    || !matches!(&**key, K(_))
    || pins & !Live::below(*base) != Live::EMPTY
  {
    return None;
  }
  // The closure consumes the slot immediately above the arithmetic
  // operand. Keep the two operands together across the new capture.
  Some(assignment_setup_start(&body[..capture], *base))
}

pub(super) fn capture_setup_start(
  body: &[Stmt],
  capture: usize,
  pins: Live,
  settings: &Simplification<'_>,
) -> usize {
  // A folded call already contains its capture and the allocation that
  // separates its arguments from the locals below them.
  if let Some((Call(..) | Method(..), results)) = staged_call(&body[capture]) {
    // A following store belongs to the same allocation frame. Let liveness
    // decide whether it can consume the call directly before a later
    // declaration captures the register that held the callable.
    let store = body.get(capture + 1).and_then(single_store);
    let stores_result = results.count() == 1
      && matches!(store, Some((Global(_) | Up(_), Reg(slot))) if results.contains(*slot));
    return capture + 1 + usize::from(stores_result);
  }
  if let Some(start) =
    loaded_field_closure_start(body, capture, pins, settings.try_register_lifetimes)
  {
    return start;
  }
  if let Some(start) = arithmetic_closure_start(body, capture, pins) {
    return start;
  }
  let Some(start) = capture.checked_sub(1) else {
    return capture;
  };
  let Some([Stmt::Set(target, input), Stmt::Set(result, value), Stmt::Set(field, source)]) =
    body.get(start..capture + 2)
  else {
    return capture;
  };
  if let (
    [Reg(local)],
    [K(_) | Bool(_) | Nil],
    [Reg(closure)],
    [Closure { base, .. }],
    [Global(_) | Up(_)],
    [Reg(stored)],
  ) = (
    target.as_slice(),
    input.as_slice(),
    result.as_slice(),
    value.as_slice(),
    field.as_slice(),
    source.as_slice(),
  ) {
    if settings.optimization == OptimizationLevel::Roundtrip
      && !pins.contains(*local)
      && *base == *local + 1
      && closure == base
      && closure == stored
    {
      // Adjacent scalar declarations reserve the slots below the allocation.
      // Keep the entire consecutive group with the closure store.
      return preceding_scalar_initializers(body, capture, *base, pins);
    }
  }
  capture
}

fn staged_call(stmt: &Stmt) -> Option<(&Expr, Live)> {
  match stmt {
    Stmt::Call { expression, .. } => Some((expression, Live::EMPTY)),
    Stmt::Set(results, values) => {
      let [call @ (Call(_, _, base) | Method(_, _, _, base))] = values.as_slice() else {
        return None;
      };
      copied_results(stmt, *base, results.len())?;
      Some((call, range(*base, *base + results.len())))
    }
    Stmt::Return { values, .. } => {
      let [Spread(call)] = values.as_slice() else {
        return None;
      };
      Some((call, Live::EMPTY))
    }
    _ => None,
  }
}

pub(crate) struct CapturedCallOperands<'a> {
  pub setup: &'a [Stmt],
  pub call: &'a Expr,
  pub open: Live,
  pub live_after: Live,
  pub cells: Live,
  pub constants: &'a [Constant],
  pub require_argument_capture: bool,
}

pub(crate) struct PlanCapturedCallOperands;

impl Plan<CapturedCallOperands<'_>> for PlanCapturedCallOperands {
  type Output = Option<(usize, Expr)>;

  fn plan(&self, operands: CapturedCallOperands<'_>) -> Self::Output {
    let CapturedCallOperands {
      setup,
      call,
      open,
      live_after,
      cells,
      constants,
      require_argument_capture,
    } = operands;
    let Call(callee, args, base) = call else {
      return None;
    };
    if !matches!(callee.as_ref(), Reg(r) if r == base)
      || !args.iter().enumerate().all(|(i, arg)| {
        matches!(arg, Reg(r) if *r == base + i + 1)
          || i + 1 == args.len() && matches!(arg, Spread(_))
      })
    {
      return None;
    }
    let temps = !Live::below(*base);
    let blocked = open | live_after | cells;
    let mut remaining = call.reads() & temps;
    let mut expression = Stmt::Return {
      base: None,
      values: vec![call.clone()],
    };
    let mut captures_argument = false;
    let mut index = setup.len();
    while index > 0 {
      index -= 1;
      let (slot, value) = captured_call_operand(
        setup,
        &mut index,
        remaining,
        live_after,
        open | cells,
        constants,
      )?;
      if !remaining.contains(slot)
        || blocked.contains(slot)
        || !substitute_with_cells(&mut expression, slot, &value, open, cells)
      {
        return None;
      }
      // Substituting a SELF lookup ties its receiver to the first argument.
      let Stmt::Return { values, .. } = &mut expression else {
        unreachable!()
      };
      if matches!(value.as_ref(), Field(..)) {
        simplify_expr(&mut values[0], open, constants);
      }
      captures_argument |= expression_captures(&value) != Live::EMPTY;
      remaining = values[0].reads() & temps;
      if remaining == Live::EMPTY {
        return (!require_argument_capture || captures_argument)
          .then(|| (index, values.pop().unwrap()));
      }
    }
    None
  }
}

fn captured_call_operand<'a>(
  setup: &'a [Stmt],
  index: &mut usize,
  remaining: Live,
  live_after: Live,
  pinned: Live,
  constants: &[Constant],
) -> Option<(usize, Cow<'a, Expr>)> {
  let (target, value) = single_store(&setup[*index])?;
  if let Reg(slot) = target {
    return Some((*slot, Cow::Borrowed(value)));
  }
  let Field(table, _) = target else {
    return None;
  };
  let Reg(owner) = table.as_ref() else {
    return None;
  };
  if !remaining.contains(*owner) || (live_after | pinned).contains(*owner) {
    return None;
  }
  // A record constructor has no SETLIST to trigger frame recovery.
  // Find its allocation without crossing a write to an older binding.
  let start = setup[..*index]
    .iter()
    .rposition(|stmt| match single_store(stmt) {
      Some((Reg(dst), _)) => dst <= owner,
      Some((Field(base, _), _)) => !matches!(base.as_ref(), Reg(dst) if dst >= owner),
      _ => true,
    })?;
  if setup[start].table_destination() != Some(*owner) {
    return None;
  }
  let Stmt::Set(_, mut values) = constructor_frame(
    *owner,
    &setup[start..=*index],
    None,
    remaining | live_after,
    pinned,
    constants,
  )?
  else {
    return None;
  };
  *index = start;
  Some((*owner, Cow::Owned(values.pop()?)))
}

// Assemble calls with captured arguments before splitting the block by
// upvalue lifetime. Lua can reuse the callable's slot for a result that
// becomes captured later in the block.
pub(super) fn fold_captured_calls(body: &mut Vec<Stmt>, constants: &[Constant], cells: Live) {
  let Some(first) = body.iter().position(|stmt| {
    matches!(single_store(stmt),
    Some((Reg(_), closure @ Closure { .. })) if closure.reads() != Live::EMPTY)
  }) else {
    return;
  };
  let mut open = Live::EMPTY;
  let open_before = body
    .iter()
    .map(|stmt| {
      let before = open;
      open |= new_captures(stmt);
      if let Stmt::Close { slots, .. } = stmt {
        open &= !*slots;
      }
      before
    })
    .collect::<Vec<_>>();
  let mut after = open;
  let mut index = body.len();
  while index > first {
    index -= 1;
    let plan = staged_call(&body[index]).and_then(|(call, results)| {
      PlanCapturedCallOperands.plan(CapturedCallOperands {
        setup: &body[..index],
        call,
        open: open_before[index],
        live_after: after & !results,
        cells,
        constants,
        require_argument_capture: true,
      })
    });
    if let Some((start, call)) = plan {
      match &mut body[index] {
        Stmt::Call { expression, .. } => *expression = call,
        Stmt::Set(_, values) => values[0] = call,
        Stmt::Return { values, .. } => values[0] = Spread(Box::new(call)),
        _ => unreachable!(),
      }
      body.drain(start..index);
      index = start;
    }
    after = live_in(&body[index], after, Live::EMPTY);
  }
}

pub(super) fn retain_surplus_initializers(
  body: &mut Vec<Stmt>,
  locals: Live,
  after: Live,
  on_break: Live,
) {
  let Some((Stmt::Set(targets, values), following)) = body.split_first_mut() else {
    return;
  };
  let Some(Reg(first)) = targets.first() else {
    return;
  };
  let base = first + targets.len();
  if locals != range(*first, base)
    || !targets
      .iter()
      .zip(*first..base)
      .all(|(target, slot)| matches!(target, Reg(dst) if *dst == slot))
    || targets.len() != values.len()
    || !values
      .iter()
      .all(|value| matches!(value, K(_) | Bool(_) | Nil))
  {
    return;
  }
  let surplus = following
    .iter()
    .zip(base..)
    .map_while(|(stmt, slot)| match single_store(stmt) {
      Some((Reg(dst), value @ (K(_) | Bool(_) | Nil))) if *dst == slot => Some(value.clone()),
      _ => None,
    })
    .collect::<Vec<_>>();
  let count = surplus.len();
  let rest = &following[count..];
  let call = rest.first().and_then(staged_call).map(|(call, _)| call);
  if count == 0
    || !matches!(call, Some(Call(_, _, slot) | Method(_, _, _, slot)) if *slot == base)
    || before(rest, after, on_break) & range(base, base + count) != Live::EMPTY
  {
    return;
  }
  // The following call reuses these slots, so the extra expressions
  // belonged to the initializer list without introducing more locals.
  values.extend(surplus);
  body.drain(1..1 + count);
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::bytecode::Capture;

  #[test]
  fn keeps_the_wide_key_and_any_receiver_setup_with_the_closure() {
    fn store(receiver: usize) -> [Stmt; 3] {
      [
        Stmt::Set(vec![Reg(4)], vec![K(260)]),
        Stmt::Set(
          vec![Reg(5)],
          vec![Closure {
            base: 5,
            prototype: 0,
            captures: vec![Capture::Local(1)],
            recursive_declaration: false,
          }],
        ),
        Stmt::Set(
          vec![Field(Box::new(Reg(receiver)), Box::new(Reg(4)))],
          vec![Reg(5)],
        ),
      ]
    }

    let captures = range(1, 2);
    assert_eq!(
      loaded_field_closure_start(&store(1), 1, captures, false),
      Some(0)
    );

    let mut with_receiver_load = vec![Stmt::Set(vec![Reg(3)], vec![Global(0)])];
    with_receiver_load.extend(store(3));
    assert_eq!(
      loaded_field_closure_start(&with_receiver_load, 2, captures, false),
      Some(0)
    );
  }
}

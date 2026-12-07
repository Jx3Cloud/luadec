//! Match source layouts that reserve a slot across one or more statements.

use super::{guard, lifetime, operand, LayoutChoice, Materialization, RegisterFrame};
use crate::ir::{Expr, Node, Stmt};
use crate::registers::{range, Registers};

pub(super) struct Guard<'a> {
  pub operand: Materialization<'a>,
  pub yes: &'a [Stmt],
  pub no: &'a [Stmt],
  pub following_loop: Option<(&'a Expr, &'a [Stmt])>,
}

pub(super) enum Prefix<'a> {
  Guard(Guard<'a>),
  TableStore {
    base: usize,
    receiver: &'a Expr,
    key: &'a Expr,
    value: &'a Expr,
  },
  Store {
    slot: usize,
    target: &'a Expr,
    value: &'a Expr,
  },
  ScopedValue {
    target: usize,
    operand: Materialization<'a>,
    following: &'a Stmt,
  },
}

impl Prefix<'_> {
  pub fn consumed(&self) -> usize {
    match self {
      Self::Guard(Guard {
        following_loop: Some(_),
        ..
      })
      | Self::ScopedValue { .. } => 2,
      _ => 1,
    }
  }
}

/// The selector sees only choices anchored to the first statement.
pub(super) fn prefix<'a>(
  body: &'a [Stmt],
  n: &Node,
  frame: &RegisterFrame,
  mut choose: impl FnMut(LayoutChoice) -> bool,
) -> Option<Prefix<'a>> {
  let (first, following) = body.split_first()?;
  if let Some(guard) = continuing_guard(first, following, n, frame, &mut choose) {
    return Some(Prefix::Guard(guard));
  }
  if let Some(store) = stored_operand(first, n, frame, &mut choose) {
    return Some(store);
  }
  retained_operand(first, following.first()?, n, frame, &mut choose)
}

fn continuing_guard<'a>(
  stmt: &'a Stmt,
  following: &'a [Stmt],
  n: &Node,
  frame: &RegisterFrame,
  choose: &mut impl FnMut(LayoutChoice) -> bool,
) -> Option<Guard<'a>> {
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  let declared = frame.locals | n.cells;
  let pending = stmt.free_registers() & !declared;
  if pending != Registers::EMPTY {
    return initialized_guard(stmt, pending, n, frame, choose);
  }
  let next = following.first()?;
  let excluded = declared | n.captured;
  for right in [false, true] {
    let Some(operand) = guard::Operand::from_test(test, right, n) else {
      continue;
    };
    let slots = operand.retained_slots(&n.f.code, excluded);
    for dst in (0..frame.register_count).filter(|&dst| slots.contains(dst)) {
      if following
        .iter()
        .any(|stmt| stmt.free_registers().contains(dst))
      {
        continue;
      }
      let following_loop = lifetime::while_assignment(next, dst, &n.f.code)
        .filter(|_| choose(LayoutChoice::ContinueGuardThroughLoop(right, dst)));
      if following_loop.is_some() || choose(LayoutChoice::ContinueGuard(right, dst)) {
        return Some(Guard {
          operand: operand.prepare(dst, true),
          yes,
          no,
          following_loop,
        });
      }
    }
  }
  None
}

pub(super) fn initialized_guard<'a>(
  stmt: &'a Stmt,
  bindings: Registers,
  n: &Node,
  frame: &RegisterFrame,
  mut choose: impl FnMut(LayoutChoice) -> bool,
) -> Option<Guard<'a>> {
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  let declared = frame.locals | n.cells;
  if bindings.count() != 1
    || bindings & (declared | test.reads()) != Registers::EMPTY
    || stmt.free_registers() & !(declared | bindings) != Registers::EMPTY
    || [yes, no]
      .into_iter()
      .any(|arm| arm.first().and_then(Stmt::local_initializer) != Some(bindings))
  {
    return None;
  }
  let dst = (0..frame.register_count).find(|&dst| bindings.contains(dst))?;
  // Both arms overwrite the slot before reading it.
  let operand = [false, true].into_iter().find_map(|right| {
    let operand = guard::materialize(test, right, dst, n, true)?;
    choose(LayoutChoice::InitializeGuardResult(right, dst)).then_some(operand)
  })?;
  Some(Guard {
    operand,
    yes,
    no,
    following_loop: None,
  })
}

fn stored_operand<'a>(
  stmt: &'a Stmt,
  n: &Node,
  frame: &RegisterFrame,
  choose: &mut impl FnMut(LayoutChoice) -> bool,
) -> Option<Prefix<'a>> {
  let Stmt::Set(targets, values) = stmt else {
    return None;
  };
  let ([target], [value]) = (targets.as_slice(), values.as_slice()) else {
    return None;
  };
  let declared = frame.locals | n.cells;
  if stmt.free_registers() & !declared != Registers::EMPTY {
    return None;
  }
  let occupied = declared | n.captured;
  if let Some((receiver, key, base)) = operand::stored_table_receiver(target, value, &n.f.code) {
    if base + 1 < frame.register_count
      && range(base, base + 2) & occupied == Registers::EMPTY
      && choose(LayoutChoice::RetainTableStore)
    {
      return Some(Prefix::TableStore {
        base,
        receiver,
        key,
        value,
      });
    }
  }
  let slot = operand::stored_value_slot(target, value, &n.f.code)?;
  (slot < frame.register_count
    && !occupied.contains(slot)
    && choose(LayoutChoice::RetainStoredOperand(slot)))
  .then_some(Prefix::Store {
    slot,
    target,
    value,
  })
}

fn retained_operand<'a>(
  stmt: &'a Stmt,
  next: &'a Stmt,
  n: &Node,
  frame: &RegisterFrame,
  choose: &mut impl FnMut(LayoutChoice) -> bool,
) -> Option<Prefix<'a>> {
  let Stmt::Set(targets, values) = stmt else {
    return None;
  };
  let ([Expr::Reg(target)], [value]) = (targets.as_slice(), values.as_slice()) else {
    return None;
  };
  let in_scope = frame.locals | n.cells;
  let used = stmt.free_registers() | next.free_registers();
  if !frame.locals.contains(*target) || used & !in_scope != Registers::EMPTY {
    return None;
  }
  let operand = operand::retained_value(value, *target, next, &n.f.code)?;
  (operand.slot < frame.register_count
    && !(in_scope | n.captured).contains(operand.slot)
    && choose(LayoutChoice::RetainOperand(operand.slot)))
  .then_some(Prefix::ScopedValue {
    target: *target,
    operand,
    following: next,
  })
}

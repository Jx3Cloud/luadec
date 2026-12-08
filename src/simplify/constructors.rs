//! Reconstruct table constructors from staged register and field writes.

use super::assignments::assignment_constants_in_order;
use super::{captures, new_captures, reads, simplify, Simplification};
use crate::bytecode::FIELDS_PER_SETLIST;
use crate::func::Constant;
use crate::ir::{Expr, Stmt};
use crate::pass::{Plan, Transform};
use crate::registers::Registers as Live;
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) fn fold_list_literals(body: &mut [Stmt], captured: Live) -> bool {
  let mut changed = false;
  for i in 0..body.len() {
    let (setup, tail) = body.split_at_mut(i);
    let Stmt::List(owner, _, values) = &mut tail[0] else {
      continue;
    };
    let writes = setup
      .iter()
      .rev()
      .take_while(|stmt| {
        let Stmt::Set(to, _) = stmt else { return false };
        matches!(to.as_slice(), [Field(base, _)] if matches!(**base, Reg(r) if r == *owner))
      })
      .count();
    if writes == 0 {
      continue;
    }
    for stmt in setup[..setup.len() - writes].iter().rev() {
      let Stmt::Set(to, from) = stmt else { break };
      let ([Reg(r)], [literal @ (K(_) | Nil | Bool(_))]) = (to.as_slice(), from.as_slice()) else {
        break;
      };
      if !captured.contains(*r) {
        for value in values.iter_mut() {
          if matches!(value, Reg(slot) if slot == r) {
            *value = literal.clone();
            changed = true;
          }
        }
      }
    }
  }
  changed
}

fn record_can_follow(
  table: &Expr,
  owner: usize,
  store: &Stmt,
  constants: &[Constant],
  list_length: &mut Option<usize>,
) -> bool {
  let Table {
    fields,
    remaining_records,
    ..
  } = table
  else {
    return false;
  };
  let Stmt::Set(to, from) = store else {
    return false;
  };
  let ([Field(receiver, key)], [value]) = (to.as_slice(), from.as_slice()) else {
    return false;
  };
  if *remaining_records == 0
    || matches!(fields.last(), Some((None, Spread(_))))
    || !matches!(receiver.as_ref(), Reg(slot) if *slot == owner)
    || (key.reads() | value.reads()).contains(owner)
  {
    return false;
  }
  // Lua writes records before flushing a partial list. A key that can
  // overlap list entries must keep its original position after the flush.
  let non_numeric = matches!(**key, Bool(_))
    || matches!(**key, K(i)
      if matches!(constants.get(i), Some(Constant::String(_) | Constant::Bool(_))));
  non_numeric
    || *list_length.get_or_insert_with(|| fields.iter().filter(|(key, _)| key.is_none()).count())
      % FIELDS_PER_SETLIST
      == 0
}

fn append_record(table: &mut Expr, store: &mut Stmt) {
  let Table {
    fields,
    remaining_records,
    ..
  } = table
  else {
    unreachable!()
  };
  let Stmt::Set(to, from) = store else {
    unreachable!()
  };
  let ([Field(_, key)], [value]) = (to.as_slice(), from.as_mut_slice()) else {
    unreachable!()
  };
  *remaining_records -= 1;
  fields.push((Some(*key.clone()), std::mem::replace(value, Nil)));
}

pub(super) fn fold_adjacent_fields(
  body: &mut Vec<Stmt>,
  mut captured: Live,
  constants: &[Constant],
) -> bool {
  let mut merged = Vec::with_capacity(body.len());
  let mut list_length = None;
  let mut changed = false;
  for mut stmt in body.drain(..) {
    captured |= new_captures(&stmt);
    if let Some(Stmt::Set(lhs, values)) = merged.last_mut() {
      if let ([Reg(owner)], [table]) = (lhs.as_slice(), values.as_mut_slice()) {
        if !captured.contains(*owner) {
          if record_can_follow(table, *owner, &stmt, constants, &mut list_length) {
            append_record(table, &mut stmt);
            changed = true;
            continue;
          }
          if let (Table { fields, .. }, Stmt::List(slot, offset, values)) = (table, &mut stmt) {
            if *slot == *owner
              && !matches!(fields.last(), Some((None, Spread(_))))
              && *offset
                == *list_length
                  .get_or_insert_with(|| fields.iter().filter(|(key, _)| key.is_none()).count())
              && !reads(values).contains(*owner)
            {
              list_length = Some(*offset + values.len());
              fields.extend(values.drain(..).map(|value| (None, value)));
              changed = true;
              continue;
            }
          }
        }
      }
    }
    list_length = None;
    merged.push(stmt);
  }
  *body = merged;
  changed
}

pub(super) enum ConstructorPlan {
  Record,
  Batch {
    statements: usize,
    entries: usize,
    records: u64,
  },
}

impl ConstructorPlan {
  pub fn consumed(&self) -> usize {
    match self {
      Self::Record => 1,
      Self::Batch { statements, .. } => *statements,
    }
  }
}

impl<I: Iterator<Item = Stmt>> Transform<(&mut Stmt, I)> for ConstructorPlan {
  type Output = ();

  fn apply(&self, (allocation, mut following): (&mut Stmt, I)) {
    let Stmt::Set(_, values) = allocation else {
      unreachable!()
    };
    let [table] = values.as_mut_slice() else {
      unreachable!()
    };
    match self {
      Self::Record => append_record(table, &mut following.next().unwrap()),
      Self::Batch {
        entries, records, ..
      } => {
        let Table {
          fields,
          remaining_records,
          ..
        } = table
        else {
          unreachable!()
        };
        *remaining_records -= *records;
        for next in following {
          match next {
            Stmt::Set(mut to, mut from) => {
              let key = match to.pop().unwrap() {
                Reg(_) => None,
                Field(_, key) => Some(*key),
                _ => unreachable!(),
              };
              fields.push((key, from.pop().unwrap()));
              fields.extend(to.into_iter().map(|_| (None, Nil)));
            }
            Stmt::List(_, _, values) => {
              fields.extend(values.into_iter().skip(*entries).map(|v| (None, v)));
              return;
            }
            _ => unreachable!(),
          }
        }
        unreachable!("constructor batch must end with a list write");
      }
    }
  }
}

// Lua prepares positional operands before SETLIST and writes record fields immediately.
pub(super) struct PlanStagedConstructor<'a> {
  pub pins: Live,
  pub constants: &'a [Constant],
}

impl Plan<(&Stmt, &[(Stmt, Live)])> for PlanStagedConstructor<'_> {
  type Output = Option<ConstructorPlan>;

  fn plan(&self, (stmt, tail): (&Stmt, &[(Stmt, Live)])) -> Self::Output {
    let Self { pins, constants } = *self;
    let Stmt::Set(to, from) = stmt else {
      return None;
    };
    let ([Reg(owner)], [table]) = (to.as_slice(), from.as_slice()) else {
      return None;
    };
    if pins.contains(*owner) {
      return None;
    }
    // Backward propagation can finish a field's operands after the forward pass.
    if let Some((next, after)) = tail.last() {
      if !after.contains(*owner) && record_can_follow(table, *owner, next, constants, &mut None) {
        return Some(ConstructorPlan::Record);
      }
    }
    let Table {
      fields,
      remaining_records,
      ..
    } = table
    else {
      return None;
    };
    if matches!(fields.last(), Some((None, Spread(_)))) {
      return None;
    }
    let mut staged = Live::EMPTY;
    let mut used = Live::EMPTY;
    let mut entries = 0;
    let mut records = 0;
    for (offset_in_suffix, (next, after)) in tail.iter().rev().enumerate() {
      match next {
        Stmt::Set(to, from) => match (to.as_slice(), from.as_slice()) {
          (slots, [value])
            if !slots.is_empty()
              && (slots.len() == 1 || matches!(value, Nil))
              && entries + slots.len() <= FIELDS_PER_SETLIST
              && slots
                .iter()
                .enumerate()
                .all(|(i, slot)| matches!(slot, Reg(r) if *r == *owner + 1 + entries + i)) =>
          {
            let first = *owner + 1 + entries;
            staged |= crate::registers::range(first, first + slots.len());
            entries += slots.len();
            used |= value.reads();
          }
          ([Field(base, key)], [value])
            if matches!(**base, Reg(r) if r == *owner)
              && entries < FIELDS_PER_SETLIST
              && records < *remaining_records =>
          {
            records += 1;
            used |= key.reads() | value.reads();
          }
          _ => return None,
        },
        Stmt::List(r, offset, values)
          if r == owner
            && entries > 0
            && values.len() <= FIELDS_PER_SETLIST
            && values.len() >= entries
            && values[..entries]
              .iter()
              .enumerate()
              .all(|(i, v)| matches!(v, Reg(r) if *r == *owner + 1 + i))
            && *offset == fields.iter().filter(|(k, _)| k.is_none()).count()
            && offset % FIELDS_PER_SETLIST == 0 =>
        {
          used |= reads(&values[entries..]);
          if used.contains(*owner) || (used | *after | pins) & staged != Live::EMPTY {
            return None;
          }
          return Some(ConstructorPlan::Batch {
            statements: offset_in_suffix + 1,
            entries,
            records,
          });
        }
        _ => return None,
      }
    }
    None
  }
}

pub(crate) fn constructor_frame(
  owner: usize,
  setup: &[Stmt],
  last: Option<&Stmt>,
  live: Live,
  captured: Live,
  constants: &[Constant],
) -> Option<Stmt> {
  let mut frame = Vec::with_capacity(setup.len() + 1);
  for (index, stmt) in setup.iter().chain(last).enumerate() {
    frame.push(match stmt {
      Stmt::Set(to, from)
        if to.iter().all(|target| match target {
          Reg(slot) => *slot > owner || *slot == owner && index == 0,
          Field(table, _) => matches!(table.as_ref(), Reg(slot) if *slot >= owner),
          _ => false,
        }) =>
      {
        Stmt::Set(to.clone(), from.clone())
      }
      Stmt::List(slot, offset, values) if *slot >= owner => {
        Stmt::List(*slot, *offset, values.clone())
      }
      _ => return None,
    });
  }
  let captured = captured | captures(&frame);
  if captured.contains(owner) {
    return None;
  }
  let settings = Simplification::new(
    constants,
    captured,
    Live::EMPTY,
    OptimizationLevel::Roundtrip,
  );
  simplify(&mut frame, live, Live::EMPTY, captured, &settings);
  let [Stmt::Set(to, from)] = frame.as_slice() else {
    return None;
  };
  (matches!((to.as_slice(), from.as_slice()), ([Reg(slot)], [Table { .. }]) if *slot == owner)
    && reads(from) & !Live::below(owner) == Live::EMPTY)
    .then(|| frame.pop().unwrap())
}

pub(super) struct PreserveConstructorStoreOrder<'a>(pub &'a [Constant]);

impl Transform<&mut [Stmt]> for PreserveConstructorStoreOrder<'_> {
  type Output = ();

  fn apply(&self, body: &mut [Stmt]) {
    for index in 1..body.len() {
      let (prefix, store) = body.split_at_mut(index);
      let Some((Stmt::Set(allocated, initializer), prior)) = prefix.split_last() else {
        continue;
      };
      let ([Reg(slot)], [Table { .. }]) = (allocated.as_slice(), initializer.as_slice()) else {
        continue;
      };
      let Stmt::Set(targets, values) = &mut store[0] else {
        continue;
      };
      if !matches!(values.as_slice(), [Reg(source)] if source == slot) {
        continue;
      }
      let named_target = match targets.as_slice() {
        [Global(_)] => true,
        [Field(_, key)] => matches!(key.as_ref(), K(_)),
        _ => false,
      };
      // Lua interns a destination's name before reading an inline RHS.
      // Preserve explicit setup when a new name belongs after the literal.
      if named_target
        && !assignment_constants_in_order(prior, targets, initializer, self.0, |_| false)
      {
        values[0] = RetainedLocal(*slot);
      }
    }
  }
}

pub(super) fn fold_exported_table(body: &mut Vec<Stmt>) {
  // Rejoin a large literal with its global assignment when the constant
  // order places the target before the first constructor key.
  if let [Stmt::Set(destination, constructor), Stmt::Set(target, value), Stmt::Return { values, .. }] =
    body.as_mut_slice()
  {
    if let ([Reg(destination)], [table @ Table { fields, .. }], [Global(0)], [Reg(source)]) = (
      destination.as_slice(),
      constructor.as_slice(),
      target.as_slice(),
      value.as_slice(),
    ) {
      if destination == source
        && values.is_empty()
        && matches!(fields.first(), Some((Some(K(1)), _)))
        && table.reads() == Live::EMPTY
      {
        value[0] = std::mem::replace(&mut constructor[0], Nil);
        body.remove(0);
        return;
      }
    }
  }
  let [Stmt::Set(receiver, input), Stmt::Set(destination, constructor), Stmt::Set(target, value), Stmt::Return { values, .. }] =
    body.as_mut_slice()
  else {
    return;
  };
  let (
    [Reg(receiver)],
    [Global(0)],
    [Reg(destination)],
    [Table { fields, .. }],
    [Field(base, key)],
    [Reg(value_slot)],
  ) = (
    receiver.as_slice(),
    input.as_slice(),
    destination.as_slice(),
    constructor.as_slice(),
    target.as_slice(),
    value.as_slice(),
  )
  else {
    return;
  };
  // The compiler interns the target field before parsing its constructor.
  // The three successive constants identify the original inline assignment.
  if values.is_empty()
    && destination == value_slot
    && destination > receiver
    && matches!(**base, Reg(r) | RetainedLocal(r) if r == *receiver)
    && matches!(**key, K(1))
    && matches!(fields.first(), Some((Some(K(2)), _)))
  {
    value[0] = std::mem::replace(&mut constructor[0], Nil);
    body.remove(1);
  }
}

pub(super) fn unfinished_constructor_uses(body: &[Stmt], fresh: Live) -> bool {
  body.iter().any(|stmt| match stmt {
    Stmt::Set(to, values) => matches!((to.as_slice(), values.as_slice()),
      ([Reg(owner)], [Table {remaining_records, ..}])
        if fresh.contains(*owner) && *remaining_records > 0),
    Stmt::List(owner, _, values) => fresh.contains(*owner) || reads(values) & fresh != Live::EMPTY,
    _ => false,
  })
}

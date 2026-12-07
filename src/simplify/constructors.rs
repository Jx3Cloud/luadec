//! Reconstruct table constructors from staged register and field writes.

use super::{captures, reads, simplify, Simplification};
use crate::bytecode::FIELDS_PER_SETLIST;
use crate::func::Constant;
use crate::ir::{Expr, Stmt};
use crate::registers::Registers as Live;
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) fn list_literals(body: &mut [Stmt], captured: Live) -> bool {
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

fn append_constructor_record(
  table: &mut Expr,
  owner: usize,
  store: &mut Stmt,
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
  let ([Field(receiver, key)], [value]) = (to.as_slice(), from.as_mut_slice()) else {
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
  if !non_numeric
    && *list_length.get_or_insert_with(|| fields.iter().filter(|(key, _)| key.is_none()).count())
      % FIELDS_PER_SETLIST
      != 0
  {
    return false;
  }
  *remaining_records -= 1;
  fields.push((Some(*key.clone()), std::mem::replace(value, Nil)));
  true
}

pub(super) fn constructors(body: &mut Vec<Stmt>, captured: Live, constants: &[Constant]) -> bool {
  let mut merged = Vec::with_capacity(body.len());
  let mut list_length = None;
  let mut changed = false;
  for mut stmt in body.drain(..) {
    if let Some(Stmt::Set(lhs, values)) = merged.last_mut() {
      if let ([Reg(owner)], [table]) = (lhs.as_slice(), values.as_mut_slice()) {
        if !captured.contains(*owner) {
          if append_constructor_record(table, *owner, &mut stmt, constants, &mut list_length) {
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

// Within a constructor, Lua evaluates each positional expression into the
// next register, but delays the writes until SETLIST. Record writes happen
// immediately. Put both kinds of field back in their evaluation order.
pub(super) fn staged_constructor(
  stmt: &mut Stmt,
  tail: &mut Vec<(Stmt, Live)>,
  pins: Live,
  constants: &[Constant],
) -> Option<Live> {
  let Stmt::Set(to, from) = stmt else {
    return None;
  };
  let ([Reg(owner)], [table]) = (to.as_slice(), from.as_mut_slice()) else {
    return None;
  };
  if pins.contains(*owner) {
    return None;
  }
  // Backward propagation can finish a field's operands after the forward
  // pass has run. When this is the table's last use, attach the field before
  // inlining the table into its store.
  if let Some((next, after)) = tail.last_mut() {
    if !after.contains(*owner)
      && append_constructor_record(table, *owner, next, constants, &mut None)
    {
      let after = *after;
      tail.pop();
      return Some(after);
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
  let mut scan = tail.iter().rev();
  let after = loop {
    let (next, after) = scan.next()?;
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
        break *after;
      }
      _ => return None,
    }
  };
  *remaining_records -= records;
  while let Some((next, _)) = tail.pop() {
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
        fields.extend(values.into_iter().skip(entries).map(|v| (None, v)));
        break;
      }
      _ => unreachable!(),
    }
  }
  Some(after)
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

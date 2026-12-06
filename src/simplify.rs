//! Backwards register liveness and local expression propagation. An effectful
//! expression can move into its immediate consumer only in VM evaluation order.
use crate::func::Constant;
use crate::ir::{
  binary, boolean, invert_guard, negate, Capture, CloseKind, Expr, IterationCaptures,
  LocalScopeEnd, Stmt, UnaryOp,
};
use crate::registers::{range, slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use std::{borrow::Cow, collections::HashSet};
use Expr::*;
impl Expr {
  fn can_invert_without_not(&self) -> bool {
    match self {
      Unary(UnaryOp::Not, _) | Binary("==" | "~=", _, _, _) => true,
      Binary("and" | "or", a, b, _) => a.can_invert_without_not() && b.can_invert_without_not(),
      _ => false,
    }
  }
  pub fn reads(&self) -> Live {
    match self {
      Reg(r) | RetainedLocal(r) => bit(*r),
      Field(a, b) | Binary(_, a, b, _) => a.reads() | b.reads(),
      Call(f, args, _) | Method(f, _, args, _) => f.reads() | reads(args),
      Unary(_, a) | Spread(a) | SingleResult(a) => a.reads(),
      Table { fields, .. } => fields.iter().fold(Live::EMPTY, |m, (k, v)| {
        m | k.as_ref().map_or(Live::EMPTY, Expr::reads) | v.reads()
      }),
      Closure { captures, .. } => captures.iter().fold(Live::EMPTY, |m, c| {
        if let Capture::Local(r) = c {
          m | bit(*r)
        } else {
          m
        }
      }),
      _ => Live::EMPTY,
    }
  }
  fn inert(&self) -> bool {
    matches!(
      self,
      Reg(_) | RetainedLocal(_) | K(_) | Bool(_) | Nil | Up(_) | LegacyArgs
    )
  }
  fn truth(&self, constants: &[Constant]) -> Option<bool> {
    match self {
      Table { .. } | Closure { .. } | LegacyArgs => Some(true),
      Nil => Some(false),
      Bool(b) => Some(*b),
      K(i) => Some(!matches!(
        constants.get(*i)?,
        Constant::Nil | Constant::Bool(false)
      )),
      _ => None,
    }
  }
}
fn reads(values: &[Expr]) -> Live {
  values.iter().fold(Live::EMPTY, |m, x| m | x.reads())
}

/// A leading SETUPVAL or RETURN can read a fresh slot without any preceding
/// LOADNIL. Propagate its initial value until a statement could change it.
pub(super) fn initial_nil(body: &mut [Stmt], mut fresh: Live) {
  for stmt in body {
    if fresh == Live::EMPTY {
      break;
    }
    if let Stmt::Set(_, values) | Stmt::Return { values, .. } = stmt {
      for v in values {
        if matches!(v, Reg(r) if fresh.contains(*r)) {
          *v = Nil;
        }
      }
    }
    match stmt {
      Stmt::Set(to, _) => {
        for dst in to {
          if let Reg(r) | RetainedLocal(r) = dst {
            fresh &= !bit(*r);
          }
        }
      }
      // At a branch or loop, either path might have assigned the slot.
      _ => fresh &= !stmt.free_registers(),
    }
  }
}
pub(super) fn before(body: &[Stmt], after: Live, on_break: Live) -> Live {
  body
    .iter()
    .rev()
    .fold(after, |live, s| live_in(s, live, on_break))
}
fn loop_live(body: &[Stmt], exit: Live, defs: Live) -> Live {
  let mut live = exit;
  loop {
    let next = live | (before(body, live, exit) & !defs);
    if next == live {
      return live;
    }
    live = next;
  }
}
// Values that must still exist after evaluating a statement's operands.
fn through(stmt: &Stmt, after: Live, on_break: Live) -> Live {
  match stmt {
    Stmt::Set(lhs, _) => lhs.iter().fold(after, |m, v| match v {
      Reg(r) | RetainedLocal(r) => m & !bit(*r),
      _ => m,
    }),
    Stmt::Return { .. } => Live::EMPTY,
    Stmt::Break => on_break,
    Stmt::If(_, yes, no) => before(yes, after, on_break) | before(no, after, on_break),
    Stmt::ElseIf(arms, tail) => {
      let mut live = before(tail, after, on_break);
      for (i, (test, body)) in arms.iter().enumerate() {
        live |= before(body, after, on_break);
        if i != 0 {
          live |= test.reads();
        }
      }
      live
    }
    Stmt::Locals(slots, b, ..) => {
      (after & *slots) | (before(b, after & !*slots, on_break) & !*slots)
    }
    Stmt::For(r, _, body, _) => loop_live(body, after, bit(*r)),
    Stmt::Each(r, n, _, body, _) => loop_live(
      body,
      after,
      (*r..r + n).fold(Live::EMPTY, |m, i| m | bit(i)),
    ),
    Stmt::Repeat(body, cond, ..) => {
      let mut head = Live::EMPTY;
      loop {
        let next = head | before(body, cond.reads() | after | head, after);
        if next == head {
          return head;
        }
        head = next;
      }
    }
    Stmt::While(setup, cond, body, ..) => {
      let mut head = after;
      loop {
        let next = head
          | before(
            setup,
            cond.reads() | after | before(body, head, after),
            after,
          );
        if head == next {
          return head;
        }
        head = next;
      }
    }
    _ => after,
  }
}
fn closure_destination(lhs: &[Expr], rhs: &[Expr]) -> Live {
  match (lhs, rhs) {
    ([Reg(r)], [Closure { .. }]) => bit(*r),
    _ => Live::EMPTY,
  }
}

fn live_in(stmt: &Stmt, after: Live, on_break: Live) -> Live {
  through(stmt, after, on_break)
    | match stmt {
      Stmt::Set(lhs, v) => {
        // CLOSURE replaces its destination before binding a recursive upvalue.
        (reads(v) & !closure_destination(lhs, v))
          | lhs
            .iter()
            .filter(|v| matches!(v, Field(..) | RetainedLocal(_)))
            .fold(Live::EMPTY, |m, x| m | x.reads())
      }
      Stmt::Return { values: v, .. } | Stmt::Each(_, _, v, ..) | Stmt::For(_, v, ..) => reads(v),
      Stmt::If(c, _, _) | Stmt::Call { expression: c, .. } => c.reads(),
      Stmt::ElseIf(arms, _) => arms[0].0.reads(),
      Stmt::List(r, _, v) => bit(*r) | reads(v),
      Stmt::Close { slots, .. } => *slots,
      Stmt::Break | Stmt::Empty | Stmt::Locals(..) | Stmt::While(..) | Stmt::Repeat(..) => {
        Live::EMPTY
      }
    }
}
fn operands(s: &mut Stmt, mut visit: impl FnMut(&mut Expr)) {
  match s {
    Stmt::Set(lhs, rhs) => {
      for dst in lhs {
        if let Field(t, k) = dst {
          visit(t);
          visit(k)
        }
      }
      for e in rhs {
        visit(e)
      }
    }
    Stmt::Call { expression: e, .. } | Stmt::If(e, _, _) => visit(e),
    // Only the first test runs on every entry into the ladder.
    Stmt::ElseIf(arms, _) => visit(&mut arms[0].0),
    Stmt::Return { values: v, .. }
    | Stmt::List(_, _, v)
    | Stmt::For(_, v, ..)
    | Stmt::Each(_, _, v, ..) => {
      for e in v {
        visit(e)
      }
    }
    // Moving a definition into a repeated condition changes its frequency.
    Stmt::Break
    | Stmt::Empty
    | Stmt::Close { .. }
    | Stmt::Locals(..)
    | Stmt::While(..)
    | Stmt::Repeat(..) => {}
  }
}
// Count reads in evaluation order. Stop inlining across earlier calls, global
// reads or table access, all of which can run Lua through a metamethod.
struct UseSite {
  reg: usize,
  captured: Live,
  cells: Live,
  delays_captured_read: bool,
  count: usize,
  earlier_effect: bool,
  ordered: bool,
  replacement: Option<Expr>,
}
impl UseSite {
  fn native_register(&self, value: &Expr) -> Option<usize> {
    match value {
      Reg(slot) | RetainedLocal(slot) if !self.cells.contains(*slot) => Some(*slot),
      _ => None,
    }
  }

  fn statement(&mut self, stmt: &mut Stmt) {
    if let Stmt::Set(targets, values) = stmt {
      if let ([Field(table, key)], [value]) = (targets.as_mut_slice(), values.as_mut_slice()) {
        // SETTABLE reads native registers after the RHS. Computed table
        // operands run before it. Preserve an earlier snapshot of a
        // captured binding if the RHS can change it.
        let table_reg = self.native_register(table);
        let key_reg = self.native_register(key);
        if self.delays_captured_read {
          self.ordered &= (table_reg != Some(self.reg) || (key.inert() && value.inert()))
            && (key_reg != Some(self.reg) || value.inert());
        }
        if table_reg.is_none() || table_reg == Some(self.reg) {
          self.visit(table, 0);
        }
        if key_reg.is_none() || key_reg == Some(self.reg) {
          self.visit(key, 0);
        }
        self.visit(value, 0);
        return;
      }
    }
    operands(stmt, |operand| self.visit(operand, 0));
  }

  fn visit(&mut self, e: &mut Expr, level: usize) {
    if level >= crate::render::MAX_EXPRESSION_HEIGHT {
      self.count = 2;
      return;
    }
    if matches!(e, RetainedLocal(r) if *r == self.reg) {
      // Replacing this read would free a slot that the original compiler
      // kept reserved. Keep the producer as its own assignment.
      self.count += 2;
      return;
    }
    if matches!(e,Reg(r) if *r==self.reg) {
      self.count += 1;
      self.ordered &= !self.earlier_effect;
      if let Some(value) = self.replacement.take() {
        *e = value
      }
      return;
    }
    match e {
      Binary("and" | "or", a, b, _) => {
        self.visit(a, level + 1);
        self.earlier_effect = true; // the right operand can be skipped
        self.visit(b, level + 1);
      }
      Binary(
        "==" | "~=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/" | "%" | "^",
        a,
        b,
        _,
      ) => {
        if let Some(lhs) = self.native_register(a) {
          // An RK operand that names a native local has no load instruction.
          // Its register is read after the other operand's setup completes.
          if lhs != self.reg {
            self.visit(b, level + 1);
            self.visit(a, level + 1);
          } else {
            // Replacing a snapshot with a captured local would defer that
            // read until after the other operand could change the binding.
            self.ordered &= !self.delays_captured_read || b.inert();
            self.visit(a, level + 1);
            self.visit(b, level + 1);
          }
        } else {
          self.visit(a, level + 1);
          self.visit(b, level + 1);
        }
      }
      Field(a, b) | Binary(_, a, b, _) => {
        self.visit(a, level + 1);
        self.visit(b, level + 1)
      }
      Unary(_, a) | Spread(a) | SingleResult(a) => self.visit(a, level + 1),
      Method(f, _, args, _) => {
        self.visit(f, level + 1);
        self.earlier_effect = true; // method lookup precedes argument evaluation
        for v in args {
          self.visit(v, level + 1)
        }
      }
      Call(f, args, _) => {
        self.visit(f, level + 1);
        for v in args {
          self.visit(v, level + 1)
        }
      }
      Table { fields, .. } => {
        for (k, v) in fields {
          if let Some(k) = k {
            self.visit(k, level + 1)
          }
          self.visit(v, level + 1)
        }
      }
      _ => {}
    }
    if matches!(e, Up(_))
      || matches!(e, Reg(r) | RetainedLocal(r) if self.captured.contains(*r))
      || (!e.inert() && !matches!(e, Spread(_) | Table { .. } | Closure { .. } | Varargs))
    {
      self.earlier_effect = true
    }
  }
}
pub(super) fn substitute(s: &mut Stmt, reg: usize, value: &Expr, captured: Live) -> bool {
  substitute_with_cells(s, reg, value, captured, Live::ALL)
}

fn substitute_with_cells(
  s: &mut Stmt,
  reg: usize,
  value: &Expr,
  captured: Live,
  cells: Live,
) -> bool {
  if let Stmt::List(table, ..) = s {
    // SETLIST reads the destination after the VM has evaluated its elements.
    // The Lua helper takes the table as its first argument. Keep that order
    // observable when an element could replace a captured destination.
    if *table == reg || (captured & bit(*table) != Live::EMPTY && !value.inert()) {
      return false;
    }
  }
  let mut site = UseSite {
    reg,
    captured,
    cells,
    delays_captured_read: matches!(value, Reg(slot) | RetainedLocal(slot)
      if captured.contains(*slot) && !cells.contains(*slot)),
    count: 0,
    earlier_effect: false,
    ordered: true,
    replacement: None,
  };
  site.statement(s);
  let stable = value.inert() && value.reads() & captured == Live::EMPTY && !matches!(value, Up(_));
  if site.count != 1 || (!site.ordered && !stable) {
    return false;
  }
  if !crate::render::fits_expression(value) {
    return false;
  }
  site.replacement = Some(value.clone());
  site.statement(s);
  true
}
pub(super) fn simplify_expr(e: &mut Expr, pins: Live, constants: &[Constant]) -> bool {
  let mut changed = false;
  match e {
    Field(a, b) | Binary(_, a, b, _) => {
      changed |= simplify_expr(a, pins, constants);
      changed |= simplify_expr(b, pins, constants)
    }
    Unary(_, a) | Spread(a) | SingleResult(a) => changed |= simplify_expr(a, pins, constants),
    Call(f, args, _) | Method(f, _, args, _) => {
      changed |= simplify_expr(f, pins, constants);
      for v in args.iter_mut() {
        changed |= simplify_expr(v, pins, constants)
      }
    }
    Table {
      fields: entries, ..
    } => {
      for (k, v) in entries {
        if let Some(k) = k {
          changed |= simplify_expr(k, pins, constants)
        }
        changed |= simplify_expr(v, pins, constants)
      }
    }
    _ => {}
  }
  if let Binary(op @ ("and" | "or"), left, _, _) = e {
    // The left operand still executes, including effects in table fields.
    if left.truth(constants) == Some(*op == "or") {
      *e = std::mem::replace(&mut **left, Nil);
      return true;
    }
  }
  if let Unary(UnaryOp::Not, inner) = e {
    if matches!(**inner, Binary("and" | "or", _, _, _)) && inner.can_invert_without_not() {
      *e = boolean(invert_guard(std::mem::replace(&mut **inner, Nil)));
      return true;
    }
    if let Unary(UnaryOp::Not, value) = &mut **inner {
      if value.is_boolean() {
        *e = std::mem::replace(&mut **value, Nil);
        return true;
      }
    }
  }
  // SELF caches the receiver before lookup. Colon syntax preserves that
  // evaluation order for an uncaptured local.
  if let Call(f, args, call_base) = e {
    if let Field(base, k) = &**f {
      if let (Reg(r), K(i), Some(Reg(arg))) = (&**base, &**k, args.first()) {
        if r == arg && pins & bit(*r) == Live::EMPTY {
          if let Some(Constant::String(bytes)) = constants.get(*i) {
            if let Some(name) = crate::source::identifier(bytes) {
              *e = Method(
                base.clone(),
                name.into(),
                args.drain(1..).collect(),
                *call_base,
              );
              return true;
            }
          }
        }
      }
    }
  }
  changed
}
// Lua stages list entries in registers while it writes named fields of the
// same table. SETLIST flushes the entries together. Recover literal operands
// across those writes and let liveness remove only the unused register loads.
fn list_literals(body: &mut [Stmt], captured: Live) -> bool {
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
      % 50
      != 0
  {
    return false;
  }
  *remaining_records -= 1;
  fields.push((Some(*key.clone()), std::mem::replace(value, Nil)));
  true
}

fn constructors(body: &mut Vec<Stmt>, captured: Live, constants: &[Constant]) -> bool {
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
fn staged_constructor(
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
            && entries + slots.len() <= 50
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
            && entries < 50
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
          && values.len() <= 50
          && values.len() >= entries
          && values[..entries]
            .iter()
            .enumerate()
            .all(|(i, v)| matches!(v, Reg(r) if *r == *owner + 1 + i))
          && *offset == fields.iter().filter(|(k, _)| k.is_none()).count()
          && offset % 50 == 0 =>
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

pub(super) fn constructor_frame(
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

fn expression_captures(value: &Expr) -> Live {
  match value {
    Closure { .. } => value.reads(),
    Field(left, right) | Binary(_, left, right, _) => {
      expression_captures(left) | expression_captures(right)
    }
    Call(callee, args, _) | Method(callee, _, args, _) => {
      expression_captures(callee) | operand_captures(args)
    }
    Unary(_, value) | Spread(value) | SingleResult(value) => expression_captures(value),
    Table { fields, .. } => fields.iter().fold(Live::EMPTY, |slots, (key, value)| {
      slots | key.as_ref().map_or(Live::EMPTY, expression_captures) | expression_captures(value)
    }),
    _ => Live::EMPTY,
  }
}

fn operand_captures(values: &[Expr]) -> Live {
  values.iter().fold(Live::EMPTY, |slots, value| {
    slots | expression_captures(value)
  })
}

// A closure can already be folded into an expression when a scope is
// simplified again. Its position still determines when the slot is exposed.
fn new_captures(stmt: &Stmt) -> Live {
  match stmt {
    Stmt::Set(lhs, rhs) => operand_captures(lhs) | operand_captures(rhs),
    Stmt::If(test, a, b) | Stmt::While(a, test, b, ..) => {
      expression_captures(test) | captures(a) | captures(b)
    }
    Stmt::ElseIf(arms, tail) => arms.iter().fold(captures(tail), |slots, (test, b)| {
      slots | expression_captures(test) | captures(b)
    }),
    Stmt::Locals(slots, b, ..) => captures(b) & !*slots,
    Stmt::For(_, bounds, b, slots) | Stmt::Each(_, _, bounds, b, slots) => {
      operand_captures(bounds) | (captures(b) & !slots.lexical)
    }
    Stmt::Repeat(b, test, ..) => captures(b) | expression_captures(test),
    Stmt::Call { expression, .. } => expression_captures(expression),
    Stmt::Return { values, .. } | Stmt::List(_, _, values) => operand_captures(values),
    _ => Live::EMPTY,
  }
}
pub(super) fn captures(body: &[Stmt]) -> Live {
  body.iter().fold(Live::EMPTY, |m, s| m | new_captures(s))
}

fn method_result_slots(setup: &[Stmt]) -> Option<Live> {
  let [Stmt::Set(receiver, object), Stmt::Set(saved, value), Stmt::Set(callee, lookup), Stmt::Set(results, call)] =
    setup
  else {
    return None;
  };
  let ([Reg(base)], [Global(_)], [Reg(saved)], [Reg(source)], [Reg(callee)]) = (
    receiver.as_slice(),
    object.as_slice(),
    saved.as_slice(),
    value.as_slice(),
    callee.as_slice(),
  ) else {
    return None;
  };
  let ([Field(receiver, key)], [Call(target, args, _)]) = (lookup.as_slice(), call.as_slice())
  else {
    return None;
  };
  if *saved != *base + 1
    || source != base
    || callee != base
    || !matches!(**receiver, Reg(reg) if reg == *saved)
    || !matches!(**key, K(_))
    || !matches!(**target, Reg(reg) if reg == *base)
    || !matches!(args.as_slice(), [Reg(reg)] if reg == saved)
    || results.is_empty()
    || !results
      .iter()
      .enumerate()
      .all(|(index, value)| matches!(value, Reg(reg) if *reg == *base + index))
  {
    return None;
  }
  Some(crate::registers::range(*base, *base + results.len()))
}

fn fixed_call_setup(body: &[Stmt], base: usize) -> Option<(usize, Live)> {
  for (index, statement) in body.iter().take(8).enumerate() {
    let (dst, callee, args) = match statement {
      Stmt::Call {
        base: dst,
        expression: Call(callee, args, _),
      } => (dst, callee, args),
      Stmt::Set(dst, source) => match (dst.as_slice(), source.as_slice()) {
        ([Reg(dst)], [Call(callee, args, _)]) => (dst, callee, args),
        ([Reg(dst)], [value])
          if *dst >= base && !matches!(value, Method(..) | Closure { .. } | Spread(_)) =>
        {
          continue;
        }
        _ => return None,
      },
      _ => return None,
    };
    if *dst != base || !matches!(callee.as_ref(), Reg(slot) if *slot == base) {
      return None;
    }
    if !args
      .iter()
      .enumerate()
      .all(|(i, arg)| matches!(arg, Reg(r) if *r == base + i + 1))
    {
      return None;
    }
    let arguments = crate::registers::range(base + 1, base + args.len() + 1);
    return Some((index + 1, arguments));
  }
  None
}

fn call_argument_setup(body: &[Stmt], captured: Live, used: Live) -> Option<usize> {
  let [Stmt::Set(dst, source), tail @ ..] = body else {
    return None;
  };
  let ([Reg(base)], [Up(_) | Global(_)]) = (dst.as_slice(), source.as_slice()) else {
    return None;
  };
  let (length, arguments) = fixed_call_setup(tail, *base)?;
  (arguments & captured & !used != Live::EMPTY).then_some(length + 1)
}

fn captured_method_setup(body: &[Stmt], captured: Live, used: Live) -> Option<usize> {
  let [Stmt::Set(saved, object), Stmt::Set(callee, lookup), tail @ ..] = body else {
    return None;
  };
  let ([Reg(saved)], [Reg(receiver) | RetainedLocal(receiver)], [Reg(base)], [Field(table, key)]) = (
    saved.as_slice(),
    object.as_slice(),
    callee.as_slice(),
    lookup.as_slice(),
  ) else {
    return None;
  };
  let method_slots = bit(*base) | bit(*saved);
  if *saved != *base + 1
    || receiver >= base
    || !matches!(table.as_ref(), Reg(slot) if slot == saved)
    || !matches!(key.as_ref(), K(_))
    || captured & method_slots == Live::EMPTY
    || used & method_slots != Live::EMPTY
  {
    return None;
  }
  let (length, arguments) = fixed_call_setup(tail, *base)?;
  arguments.contains(*saved).then_some(length + 2)
}

// A private local captured by an arm at function exit cannot remain open in a sibling.
pub(super) fn scope_terminal_captures(
  body: &mut [Stmt],
  mut used: Live,
  constants: &[Constant],
  optimization: OptimizationLevel,
) -> Live {
  fn scope(
    arm: &mut Vec<Stmt>,
    incoming: Live,
    constants: &[Constant],
    optimization: OptimizationLevel,
    ends_function: bool,
  ) -> Live {
    if !ends_function && !matches!(arm.last(), Some(Stmt::Return { .. })) {
      return Live::EMPTY;
    }
    if ends_function {
      // An elseif is still a nested if here. Its arms also exit the function.
      if let [Stmt::If(test, yes, no)] = arm.as_mut_slice() {
        let incoming = incoming | test.reads();
        return scope(yes, incoming, constants, optimization, true)
          | scope(no, incoming, constants, optimization, true);
      }
    }
    let captured = captures(arm);
    if captured == Live::EMPTY {
      return Live::EMPTY;
    }
    let mut used = incoming | before(arm, Live::EMPTY, Live::ALL);
    let mut index = 0;
    while index < arm.len() {
      let method = arm
        .get(index..index + 4)
        .and_then(method_result_slots)
        .filter(|&slots| slots & used == Live::EMPTY && slots & captured != Live::EMPTY)
        .map(|_| 4);
      let length = method
        .or_else(|| call_argument_setup(&arm[index..], captured, used))
        .or_else(|| captured_method_setup(&arm[index..], captured, used));
      if let Some(length) = length {
        // Fold the call before scoping locals that reuse its receiver or
        // argument slots. Those temporaries precede the captured bindings.
        let mut setup = arm.drain(index..index + length).collect();
        block(
          &mut setup,
          constants,
          Live::EMPTY,
          used,
          optimization,
          false,
          false,
        );
        arm.splice(index..index, setup);
      }
      used |= arm[index].free_registers();
      index += 1;
    }
    let mut seen = incoming | before(arm, Live::EMPTY, Live::ALL);
    let initializers: Vec<_> = arm
      .iter()
      .enumerate()
      .filter_map(|(index, stmt)| {
        let fresh = stmt
          .local_initializer()
          .filter(|slots| *slots & seen == Live::EMPTY && *slots & captured != Live::EMPTY);
        seen |= stmt.free_registers();
        fresh.map(|slots| (index, slots))
      })
      .collect();
    let mut scoped = Live::EMPTY;
    if ends_function {
      // The inferred nested blocks close these bindings at the end of the arm.
      let inferred = initializers
        .iter()
        .fold(Live::EMPTY, |slots, (_, more)| slots | *more);
      if matches!(arm.last(), Some(Stmt::Close { slots: closes, .. }) if *closes & !inferred == Live::EMPTY)
      {
        arm.pop();
      }
    }
    // Keep the whole initializer together, including any uncaptured results.
    for (index, slots) in initializers.into_iter().rev() {
      let suffix = arm.split_off(index);
      arm.push(Stmt::locals(slots, suffix));
      scoped |= slots;
    }
    scoped
  }

  let mut scoped = Live::EMPTY;
  let last_guard = if matches!(body.last(), Some(Stmt::Return { values, .. }) if values.is_empty())
  {
    body.len().checked_sub(2)
  } else {
    None
  };
  for (index, stmt) in body.iter_mut().enumerate() {
    let ends_function = Some(index) == last_guard;
    match stmt {
      Stmt::If(test, yes, no) => {
        let incoming = used | test.reads();
        scoped |= scope(yes, incoming, constants, optimization, ends_function)
          | scope(no, incoming, constants, optimization, ends_function);
      }
      Stmt::ElseIf(arms, tail) => {
        let incoming = arms
          .iter()
          .fold(used, |live, (test, _)| live | test.reads());
        for (_, arm) in arms {
          scoped |= scope(arm, incoming, constants, optimization, ends_function);
        }
        scoped |= scope(tail, incoming, constants, optimization, ends_function);
      }
      _ => {}
    }
    used |= stmt.free_registers();
  }
  scoped & !captures(body)
}

pub(super) fn recover_close_scopes(
  body: &mut Vec<Stmt>,
  incoming: Live,
  constants: &[Constant],
  optimization: OptimizationLevel,
  try_capture_scopes: bool,
) {
  let settings = Simplification {
    try_capture_scopes,
    ..Simplification::new(constants, Live::EMPTY, Live::EMPTY, optimization)
  };
  if try_capture_scopes {
    fold_captured_calls(body, constants, Live::EMPTY);
  }
  trim_closes(body, Live::EMPTY, Live::EMPTY, None, &settings);
  if optimization == OptimizationLevel::Roundtrip {
    scope_closes(
      body,
      incoming,
      Live::EMPTY,
      ClosePosition::Function,
      &settings,
    );
  }
}

#[derive(Clone, Copy)]
struct IterationScope {
  reserved: Live,
  on_break: Live,
}

// A physical register can be reused many times. Only close bindings that
// might already be open on this path. Loop exits include early breaks.
fn trim_closes(
  body: &mut Vec<Stmt>,
  mut open: Live,
  exit: Live,
  iteration: Option<IterationScope>,
  settings: &Simplification<'_>,
) -> Live {
  let on_break = iteration.map_or(Live::ALL, |scope| scope.on_break);
  let mut live = exit;
  let mut exits = Vec::with_capacity(body.len());
  for stmt in body.iter().rev() {
    exits.push(live);
    live = live_in(stmt, live, on_break);
  }
  for (stmt, after) in body.iter_mut().zip(exits.into_iter().rev()) {
    match stmt {
      Stmt::Close { slots, .. } => {
        *slots &= open;
        open &= !*slots;
      }
      Stmt::If(test, yes, no) => {
        open |= expression_captures(test);
        let from_yes = trim_closes(yes, open, after, iteration, settings);
        let from_no = trim_closes(no, open, after, iteration, settings);
        scope_branch(yes, open, after, iteration, settings);
        scope_branch(no, open, after, iteration, settings);
        open = from_yes | from_no;
      }
      Stmt::ElseIf(arms, tail) => {
        let mut joined = Live::EMPTY;
        for (test, b) in arms {
          open |= expression_captures(test);
          joined |= trim_closes(b, open, after, iteration, settings);
          scope_branch(b, open, after, iteration, settings);
        }
        let from_tail = trim_closes(tail, open, after, iteration, settings);
        scope_branch(tail, open, after, iteration, settings);
        open = joined | from_tail;
      }
      Stmt::While(setup, test, b, Some(scope)) => {
        open |= trim_closes(
          setup,
          open | scope.captures.carried,
          Live::ALL,
          None,
          settings,
        );
        open |= expression_captures(test);
        open |= scope_iteration(b, open, after, scope.first_local, &scope.captures, settings);
      }
      Stmt::While(setup, _, b, None) => {
        open |= captures(setup) | captures(b);
        trim_closes(setup, open, Live::ALL, None, settings);
        trim_closes(b, open, Live::ALL, None, settings);
      }
      Stmt::For(first, _, b, slots) => {
        open |= scope_iteration(b, open, after, *first + 1, slots, settings);
      }
      Stmt::Each(first, count, _, b, slots) => {
        open |= scope_iteration(b, open, after, *first + *count, slots, settings);
      }
      Stmt::Repeat(b, _, Some(scope), _) => {
        open |= scope_iteration(b, open, after, scope.first_local, &scope.captures, settings);
      }
      Stmt::Repeat(b, _, None, _) => {
        open |= captures(b);
        trim_closes(b, open, Live::ALL, None, settings);
      }
      _ => open |= new_captures(stmt),
    }
  }
  body.retain(|stmt| !stmt.empty_close());
  open
}

fn scope_iteration(
  body: &mut Vec<Stmt>,
  open: Live,
  after: Live,
  first_body_local: usize,
  slots: &IterationCaptures,
  settings: &Simplification<'_>,
) -> Live {
  let scope = IterationScope {
    reserved: Live::below(first_body_local),
    on_break: after,
  };
  trim_closes(body, open | slots.carried, Live::ALL, Some(scope), settings);
  // The lift already decided which iterator bindings close lexically.
  // Only declarations made in the body can introduce another scope here.
  scope_closes(
    body,
    open | scope.reserved,
    after,
    ClosePosition::Iteration(scope),
    settings,
  );
  captures(body) & !slots.lexical
}

#[derive(Clone, Copy)]
enum ClosePosition {
  BeforeEnd,
  Iteration(IterationScope),
  BranchEnd,
  Function,
}

fn adjacent_close_locals(
  prefix: &[Stmt],
  slots: Live,
  outside: Live,
) -> Option<(usize, Vec<Live>)> {
  let first = (0..256).find(|&reg| slots.contains(reg))?;
  let end = (first..256).rfind(|&reg| slots.contains(reg))? + 1;
  if range(first, end) & outside != Live::EMPTY {
    return None;
  }
  let start = prefix.iter().rposition(|stmt| {
    stmt
      .local_initializer()
      .is_some_and(|locals| locals.contains(first))
  })?;
  let mut next = first;
  let mut declarations = Vec::new();
  // Adjacent declarations can include an uncaptured local between bindings
  // that share a close. Preserve their original order and slot positions.
  for stmt in &prefix[start..] {
    let locals = stmt.local_initializer()?;
    let limit = next + locals.count();
    if limit > end || locals != range(next, limit) {
      return None;
    }
    declarations.push(locals);
    next = limit;
    if next == end {
      return Some((start, declarations));
    }
  }
  None
}

struct PreparedDeclarations {
  start: usize,
  end: usize,
  bindings: Vec<Live>,
  setup: Vec<Stmt>,
}

fn allocates_above(value: &Expr, end: usize) -> bool {
  let above = |value: &Expr| allocates_above(value, end);
  match value {
    Call(callee, args, base) | Method(callee, _, args, base) => {
      *base >= end && above(callee) && args.iter().all(above)
    }
    Table { base, fields, .. } => {
      *base >= end
        && fields
          .iter()
          .all(|(key, value)| key.as_ref().is_none_or(above) && above(value))
    }
    Closure { base, .. } => *base >= end,
    Field(a, b) | Binary(_, a, b, None) => above(a) && above(b),
    Binary(_, a, b, Some(base)) => *base >= end && above(a) && above(b),
    Unary(_, value) | Spread(value) | SingleResult(value) => above(value),
    _ => true,
  }
}

fn preserves_declaration_frame(
  stmt: &Stmt,
  locals: Live,
  end: usize,
  try_capture_scopes: bool,
) -> bool {
  let above = |value: &Expr| allocates_above(value, end);
  let block = |body: &[Stmt]| {
    body
      .iter()
      .all(|stmt| preserves_declaration_frame(stmt, locals, end, try_capture_scopes))
  };
  match stmt {
    Stmt::Set(to, values) => {
      to.iter().enumerate().all(|(index, target)| match target {
        // A copy from above the frame assigns to an already active local.
        Reg(slot) | RetainedLocal(slot) if locals.contains(*slot) => {
          to.len() == values.len()
            && match values.get(index) {
              Some(Reg(src)) => *src >= end,
              // GETTABLE can update an active local directly when its
              // operands already occupy registers or constant slots.
              Some(Field(table, key)) if try_capture_scopes => {
                to.len() == 1
                  && matches!(table.as_ref(), Reg(_) | RetainedLocal(_))
                  && matches!(key.as_ref(), Reg(_) | RetainedLocal(_) | K(_))
              }
              _ => false,
            }
        }
        _ => above(target),
      }) && values.iter().all(above)
    }
    Stmt::Call { base, expression } => *base >= end && above(expression),
    Stmt::List(_, _, values) | Stmt::Return { values, .. } => values.iter().all(above),
    Stmt::If(test, yes, no) => above(test) && block(yes) && block(no),
    Stmt::ElseIf(arms, tail) => {
      arms.iter().all(|(test, arm)| above(test) && block(arm)) && block(tail)
    }
    Stmt::Locals(slots, body, ..) => *slots & Live::below(end) == Live::EMPTY && block(body),
    Stmt::For(first, bounds, body, _) | Stmt::Each(first, _, bounds, body, _) => {
      *first >= end + 3 && bounds.iter().all(above) && block(body)
    }
    Stmt::While(setup, test, body, _) => block(setup) && above(test) && block(body),
    Stmt::Repeat(body, test, ..) => above(test) && block(body),
    Stmt::Close {
      base, slots, kind, ..
    } => {
      // A break's close can use the loop base even when it only closes
      // a nested capture. That edge never reaches the later declaration.
      *slots & locals == Live::EMPTY && (*base >= end || matches!(kind, CloseKind::Break(_)))
    }
    Stmt::Break | Stmt::Empty => true,
  }
}

fn prepare_adjacent_locals(
  prefix: &[Stmt],
  frame: std::ops::Range<usize>,
  complete: bool,
  outside: Live,
  live_at: impl Fn(usize) -> Live,
  open: Live,
  settings: &Simplification<'_>,
) -> Option<PreparedDeclarations> {
  let (base, end) = (frame.start, frame.end);
  let locals = range(base, end);
  if locals & outside != Live::EMPTY {
    return None;
  }
  let settings = Simplification {
    parameters: Live::below(base),
    ..*settings
  };
  let local_destination = |target: &Expr| match target {
    Reg(reg) => *reg >= base,
    Field(receiver, _) => {
      matches!(receiver.as_ref(), Reg(reg) | RetainedLocal(reg)
        if *reg >= base && !open.contains(*reg))
    }
    _ => false,
  };
  let prepare = |end| {
    let start = prefix[..end]
      .iter()
      .rposition(|stmt| {
        !matches!(stmt, Stmt::Set(to, values)
          if to.iter().all(local_destination)
            && (operand_captures(values) == Live::EMPTY
              || settings.optimization == OptimizationLevel::Roundtrip
                && (matches!(values.as_slice(), [Closure { .. }])
                  || settings.try_capture_scopes && matches!(values.as_slice(), [Call(..) | Method(..)]))
                && operand_captures(values) & !(open | Live::below(base)) == Live::EMPTY))
      })
      .map_or(0, |last| last + 1);
    let mut setup = prefix[start..end]
      .iter()
      .map(|stmt| match stmt {
        Stmt::Set(to, values) => Stmt::Set(to.clone(), values.clone()),
        _ => unreachable!(),
      })
      .collect::<Vec<_>>();
    // Earlier initializer operands can reuse the registers where later
    // declarations will live. Check their completed writes after folding.
    simplify(
      &mut setup,
      live_at(end) | locals,
      Live::EMPTY,
      open,
      &settings,
    );
    let (0, bindings) = adjacent_close_locals(&setup, locals, outside)? else {
      return None;
    };
    Some(PreparedDeclarations {
      start,
      end,
      bindings,
      setup,
    })
  };
  let adjacent = complete.then(|| prepare(prefix.len())).flatten();
  adjacent.or_else(|| {
    if settings.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let last = prefix.iter().rposition(|stmt| {
      !preserves_declaration_frame(stmt, locals, end, settings.try_capture_scopes)
    })?
      + 1;
    // Uses before the first capture still read this binding. Fold only
    // its initializer, leaving intervening effects in their original order.
    (last < prefix.len()).then(|| prepare(last)).flatten()
  })
}

fn prepare_close_declarations(
  prefix: &[Stmt],
  base: usize,
  slots: Live,
  outside: Live,
  open: Live,
  on_break: Live,
  settings: &Simplification<'_>,
) -> Option<Vec<PreparedDeclarations>> {
  let mut groups = Vec::new();
  let mut next_slot = base;
  let mut previous = 0;
  for (index, stmt) in prefix.iter().enumerate() {
    let captured = new_captures(stmt) & slots & !Live::below(next_slot);
    if captured == Live::EMPTY {
      continue;
    }
    let recursive = match stmt {
      Stmt::Set(to, from) => match (to.as_slice(), from.as_slice()) {
        ([Reg(dst)], [Closure { base, .. }])
          if *dst == *base
            && captured.contains(*dst)
            && settings.optimization == OptimizationLevel::Roundtrip
            && !prefix[..index]
              .iter()
              .any(|stmt| stmt.free_registers().contains(*dst)) =>
        {
          Some((*dst, to, from))
        }
        _ => None,
      },
      _ => None,
    };
    // The first use of a recursive function's slot can be its CLOSURE.
    // An earlier explicit declaration still owns the slot when present.
    let earlier = captured & !recursive.map_or(Live::EMPTY, |(slot, ..)| bit(slot));
    let end = (next_slot..256)
      .rfind(|&slot| earlier.contains(slot))
      .map_or(next_slot, |slot| slot + 1);
    while next_slot < end {
      let pinned = open | (slots & Live::below(next_slot));
      let prepare = |limit| {
        prepare_adjacent_locals(
          &prefix[previous..index],
          next_slot..limit,
          limit == end,
          outside,
          |end| before(&prefix[previous + end..], Live::EMPTY, on_break),
          pinned,
          settings,
        )
      };
      // One closure can first capture several locals with the same close,
      // even when earlier effects separate their declarations.
      let first_limit = if settings.optimization == OptimizationLevel::Roundtrip {
        next_slot + 1
      } else {
        end
      };
      let (limit, mut group) = (first_limit..=end)
        .rev()
        .find_map(|limit| prepare(limit).map(|group| (limit, group)))?;
      next_slot = limit;
      group.start += previous;
      group.end += previous;
      previous = group.end;
      groups.push(group);
    }
    if let Some((dst, to, from)) = recursive {
      if dst != next_slot || outside.contains(dst) {
        return None;
      }
      let mut closure = from.clone();
      if let [Closure {
        recursive_declaration,
        ..
      }] = closure.as_mut_slice()
      {
        *recursive_declaration = true;
      }
      groups.push(PreparedDeclarations {
        start: index,
        end: index + 1,
        bindings: vec![bit(dst)],
        setup: vec![Stmt::Set(to.clone(), closure)],
      });
      next_slot += 1;
    }
    // This closure can capture the earlier binding and initialize the
    // next one. Its store then belongs to the next declaration group.
    let next_initializer = settings.optimization == OptimizationLevel::Roundtrip
      && stmt
        .local_initializer()
        .is_some_and(|locals| locals.contains(next_slot) && locals & slots != Live::EMPTY);
    previous = index + usize::from(!next_initializer);
    if slots & !Live::below(next_slot) == Live::EMPTY {
      return Some(groups);
    }
  }
  None
}

// Lua decides whether a break closes a local in source order, once parsing
// a closure has marked the enclosing block as having upvalues.
fn iteration_breaks_match(
  body: &[Stmt],
  slots: Live,
  captured: &mut Live,
  occupied_at: &dyn Fn(usize) -> Live,
) -> bool {
  let mut preceding_close = (Live::EMPTY, Live::EMPTY);
  for (index, stmt) in body.iter().enumerate() {
    let occupied = occupied_at(index);
    let nested_occupied = |_| occupied;
    match stmt {
      Stmt::Break => {
        let (lexical, physical) = preceding_close;
        if lexical & *captured != *captured || (*captured == Live::EMPTY && physical != Live::EMPTY)
        {
          return false;
        }
      }
      Stmt::If(test, yes, no) => {
        *captured |= expression_captures(test) & slots;
        if !iteration_breaks_match(yes, slots, captured, &nested_occupied)
          || !iteration_breaks_match(no, slots, captured, &nested_occupied)
        {
          return false;
        }
      }
      Stmt::ElseIf(arms, tail) => {
        for (test, arm) in arms {
          *captured |= expression_captures(test) & slots;
          if !iteration_breaks_match(arm, slots, captured, &nested_occupied) {
            return false;
          }
        }
        if !iteration_breaks_match(tail, slots, captured, &nested_occupied) {
          return false;
        }
      }
      Stmt::Locals(locals, body, ..) => {
        // An earlier nested scope can use a slot before the enclosing
        // declaration for that slot begins.
        if *locals & (occupied | *captured) != Live::EMPTY
          || !iteration_breaks_match(body, slots & !*locals, captured, &nested_occupied)
        {
          return false;
        }
      }
      _ => *captured |= new_captures(stmt) & slots,
    }
    preceding_close = match stmt {
      Stmt::Close {
        slots: closed,
        kind: CloseKind::Break(lexical),
        ..
      } => (*lexical & slots, *closed & slots),
      Stmt::Close { slots: closed, .. } => (Live::EMPTY, *closed & slots),
      _ => (Live::EMPTY, Live::EMPTY),
    };
  }
  true
}

fn remove_implicit_break_closes(body: &mut Vec<Stmt>, bindings: Live) {
  for stmt in body.iter_mut() {
    match stmt {
      Stmt::Close {
        slots,
        kind: CloseKind::Break(lexical),
        ..
      } => {
        *slots &= !(*lexical & bindings);
        *lexical &= !bindings;
      }
      Stmt::If(_, yes, no) => {
        remove_implicit_break_closes(yes, bindings);
        remove_implicit_break_closes(no, bindings);
      }
      Stmt::ElseIf(arms, tail) => {
        for (_, arm) in arms {
          remove_implicit_break_closes(arm, bindings);
        }
        remove_implicit_break_closes(tail, bindings);
      }
      Stmt::Locals(slots, body, ..) => remove_implicit_break_closes(body, bindings & !*slots),
      _ => {}
    }
  }
}

fn split_nil_initializer_at_close(body: &mut Vec<Stmt>, close: usize) -> Option<(usize, Live)> {
  let (prefix, tail) = body.split_at_mut(close);
  let [Stmt::Close {
    base,
    slots,
    kind: CloseKind::Scope(lexical),
    ..
  }, ..] = tail
  else {
    return None;
  };
  let base = *base;
  let captured = *slots | *lexical;
  let first_capture = prefix
    .iter()
    .position(|stmt| new_captures(stmt) & captured != Live::EMPTY)?;
  let initializer = prefix[..first_capture]
    .iter()
    .rposition(|stmt| stmt.free_registers().contains(base))?;
  let Stmt::Set(targets, values) = &mut prefix[initializer] else {
    return None;
  };
  let [Reg(first), ..] = targets.as_slice() else {
    return None;
  };
  let [value] = values.as_mut_slice() else {
    return None;
  };
  if !matches!(value, Nil)
    || base <= *first
    || base >= first + targets.len()
    || targets
      .iter()
      .enumerate()
      .any(|(i, expr)| expr != &Reg(first + i))
  {
    return None;
  }
  // Lua coalesces consecutive nil declarations even when the upper
  // bindings belong to the scope ended by this CLOSE.
  let inner = targets.split_off(base - first);
  let bindings = range(base, base + inner.len());
  *value = RetainedLiteral(Box::new(Nil));
  body.insert(initializer + 1, Stmt::Set(inner, vec![Nil]));
  Some((initializer + 1, bindings))
}

// Explicit closes can belong to a local block whose enclosing arm or loop
// continues. Only recover a block when its initializer and uses are private.
fn scope_closes(
  body: &mut Vec<Stmt>,
  open: Live,
  after: Live,
  position: ClosePosition,
  settings: &Simplification<'_>,
) {
  // In an iteration the caller knows which values can be read after
  // a break. A break before a declaration does not read its private slot.
  let in_iteration = matches!(position, ClosePosition::Iteration(..));
  let on_break = match position {
    ClosePosition::Iteration(scope) => scope.on_break,
    _ => Live::ALL,
  };
  let branch_end = matches!(position, ClosePosition::BranchEnd);
  let mut next = if branch_end {
    body.len().saturating_sub(1)
  } else {
    0
  };
  while let Some(offset) = body[next..]
    .iter()
    .position(|stmt| matches!(stmt, Stmt::Close { .. }))
  {
    let mut close = next + offset;
    next = close + 1;
    if next == body.len() && matches!(position, ClosePosition::BeforeEnd | ClosePosition::Function)
    {
      break;
    }
    let nil_prefix = (settings.optimization == OptimizationLevel::Roundtrip)
      .then(|| split_nil_initializer_at_close(body, close))
      .flatten();
    if nil_prefix.is_some() {
      close += 1;
      next += 1;
    }
    let (prefix, rest) = body.split_at(close);
    let [Stmt::Close {
      slots,
      base,
      live_after,
      kind,
      ..
    }, tail @ ..] = rest
    else {
      unreachable!()
    };
    let CloseKind::Scope(lexical) = kind else {
      continue;
    };
    let slots = if *lexical == Live::EMPTY {
      *slots
    } else {
      *slots | (*lexical & captures(prefix))
    };
    let nested = prefix.iter().fold(open, |registers, stmt| {
      registers | crate::ir::explicit_closes(stmt, in_iteration)
    });
    let continuation = if in_iteration {
      *live_after
    } else {
      before(tail, after, on_break)
    };
    let outside = nested | before(prefix, Live::EMPTY, on_break) | continuation;
    if slots == Live::EMPTY || slots & outside != Live::EMPTY {
      continue;
    }
    let slots_end = (0..256).rfind(|&slot| slots.contains(slot)).unwrap() + 1;
    let Some(capture) = prefix
      .iter()
      .position(|stmt| new_captures(stmt) & slots != Live::EMPTY)
    else {
      continue;
    };
    // Earlier operands can reuse the same register before the binding starts.
    let initializers = &prefix[..capture];
    let single = || {
      initializers
        .iter()
        .rposition(|stmt| stmt.local_initializer() == Some(slots))
        .filter(|&start| {
          settings.optimization != OptimizationLevel::Roundtrip
            || !preserves_declaration_frame(
              &prefix[start],
              slots,
              slots_end,
              settings.try_capture_scopes,
            )
        })
        .filter(|&start| {
          !branch_end
            || prefix[start].table_destination().is_some_and(|slot| slots == bit(slot))
            // A discarded call can prepare operands in the slot that
            // the branch subsequently declares as a captured local.
            || start.checked_sub(1).is_some_and(|prior| {
              matches!(&prefix[prior], Stmt::Call { base, .. } if slots == bit(*base))
            })
        })
        .map(|index| (index, vec![slots]))
    };
    let start = slots.contains(*base).then(single).flatten();
    let start = start.or_else(|| {
      (matches!(position, ClosePosition::Function)
        && new_captures(&prefix[capture]) & slots == slots)
        .then(|| adjacent_close_locals(initializers, slots, outside))
        .flatten()
        .filter(|(start, declarations)| start + declarations.len() == capture)
    });
    let mut prepared = None;
    let start = start
      .or_else(|| {
        if !in_iteration && settings.optimization != OptimizationLevel::Roundtrip {
          return None;
        }
        let groups =
          prepare_close_declarations(prefix, *base, slots, outside, open, on_break, settings)?;
        let start = groups.first()?.start;
        prepared = Some(groups);
        Some((start, Vec::new()))
      })
      .or_else(single);
    let Some((mut start, declarations)) = start else {
      continue;
    };
    // A coalesced nil write can declare an uncaptured local below the
    // captured bindings. Its scope still starts at the original CLOSE base.
    let leading = nil_prefix.filter(|&(index, bindings)| {
      index + 1 == start && bindings & (slots | outside) == Live::EMPTY
    });
    if let Some((index, _)) = leading {
      start = index;
    }
    let leaves_scope = if in_iteration {
      let mut captured = Live::EMPTY;
      let occupied_at = |index| {
        prepared
          .as_ref()
          .filter(|groups| groups.len() > 1)
          .map_or(slots, |groups| {
            groups
              .iter()
              .take_while(|group| group.start <= start + index)
              .flat_map(|group| group.bindings.iter())
              .fold(Live::EMPTY, |active, bindings| active | *bindings)
          })
      };
      iteration_breaks_match(&prefix[start..], slots, &mut captured, &occupied_at)
    } else {
      !crate::ir::has_free_break(&prefix[start..])
    };
    if captures(&prefix[capture..]) & slots != slots || !leaves_scope {
      continue;
    }
    let mut local: Vec<_> = body.drain(start..close).collect();
    let mut declarations: Vec<_> = leading
      .map(|(_, bindings)| (0, bindings))
      .into_iter()
      .chain(
        declarations
          .into_iter()
          .enumerate()
          .map(|(offset, bindings)| (offset + usize::from(leading.is_some()), bindings)),
      )
      .collect();
    let shares_close = in_iteration || prepared.is_some() || leading.is_some();
    if let Some(groups) = prepared {
      let mut original = local.into_iter();
      let mut cursor = start;
      local = Vec::new();
      for group in groups {
        local.extend(original.by_ref().take(group.start - cursor));
        let offset = local.len();
        declarations.extend(
          group
            .bindings
            .into_iter()
            .enumerate()
            .map(|(i, slots)| (offset + i, slots)),
        );
        let length = group.end - group.start;
        drop(original.by_ref().nth(length - 1));
        local.extend(group.setup);
        cursor = group.end;
      }
      local.extend(original);
    }
    if in_iteration {
      remove_implicit_break_closes(&mut local, slots);
    }
    for (index, &(offset, bindings)) in declarations.iter().enumerate().rev() {
      let mut suffix = local.split_off(offset);
      let end = if shares_close && index + 1 < declarations.len() {
        LocalScopeEnd::Shared
      } else {
        LocalScopeEnd::Inferred
      };
      if settings.optimization == OptimizationLevel::Roundtrip
        && end == LocalScopeEnd::Shared
        && suffix.first().and_then(Stmt::local_initializer) == Some(bindings)
      {
        // An uncaptured binding can still occupy a slot below another
        // declaration sharing the same close.
        if let Some(Stmt::Set(_, values)) = suffix.first_mut() {
          if let [value @ (K(_) | Bool(_) | Nil)] = values.as_mut_slice() {
            *value = RetainedLiteral(Box::new(std::mem::replace(value, Nil)));
          }
        }
      }
      local.push(Stmt::Locals(bindings, suffix, end));
    }
    body[start] = local.pop().unwrap();
    next = start + 1;
  }
}

fn scope_branch(
  body: &mut Vec<Stmt>,
  open: Live,
  after: Live,
  iteration: Option<IterationScope>,
  settings: &Simplification<'_>,
) {
  if let Some(scope) = iteration {
    scope_closes(
      body,
      open | scope.reserved,
      after,
      ClosePosition::Iteration(scope),
      settings,
    );
  } else {
    scope_closes(body, open, after, ClosePosition::BeforeEnd, settings);
    scope_closes(body, open, after, ClosePosition::BranchEnd, settings);
  }
  let Some((Stmt::Close { slots, .. }, prefix)) = body.split_last() else {
    return;
  };
  // A branch-local binding starts unobserved, is assigned before use,
  // and has no outgoing register value at the join.
  let nested = prefix
    .iter()
    .fold(Live::EMPTY, |m, s| m | crate::ir::closed_slots(s));
  let private = *slots & !(open | after | nested | before(body, Live::EMPTY, Live::ALL));
  if private == Live::EMPTY || crate::ir::has_free_break(prefix) {
    return;
  }
  let Some(Stmt::Close { slots, .. }) = body.last_mut() else {
    unreachable!()
  };
  *slots &= !private;
  if *slots == Live::EMPTY {
    body.pop();
  }
  let scoped = std::mem::take(body);
  body.push(Stmt::locals(private, scoped));
}

pub(super) fn restore_literal_initializers(body: &mut [Stmt]) {
  for stmt in body {
    match stmt {
      Stmt::Set(_, values) => {
        for value in values {
          if let RetainedLiteral(inner) = value {
            *value = std::mem::replace(inner.as_mut(), Nil);
          }
        }
      }
      Stmt::Locals(_, block, ..)
      | Stmt::For(_, _, block, _)
      | Stmt::Each(_, _, _, block, _)
      | Stmt::Repeat(block, ..) => restore_literal_initializers(block),
      Stmt::If(_, first, second) | Stmt::While(first, _, second, ..) => {
        restore_literal_initializers(first);
        restore_literal_initializers(second);
      }
      Stmt::ElseIf(arms, tail) => {
        for (_, arm) in arms {
          restore_literal_initializers(arm);
        }
        restore_literal_initializers(tail);
      }
      _ => {}
    }
  }
}

#[derive(Clone, Copy)]
pub(super) struct ScopeReservations {
  pub nil: Live,
  pub copied_results: Live,
  pub captured: Live,
  pub keep_nil_declarations: bool,
}

fn scope_before_slot_reuse(body: &mut Vec<Stmt>, occupied: Live) {
  let mut earlier = occupied;
  let occupied_before: Vec<_> = body
    .iter()
    .map(|stmt| {
      let prior = earlier;
      earlier |= stmt.free_registers();
      prior
    })
    .collect();
  let mut live = Live::EMPTY;
  let mut next_base = None;
  let mut index = body.len();
  while index > 0 {
    index -= 1;
    if let Some(base) = next_base {
      let slot = bit(base);
      let start = match &body[index] {
        stmt
          if stmt.table_destination() == Some(base) && stmt.local_initializer() == Some(slot) =>
        {
          Some(index)
        }
        Stmt::Set(_, from)
          if body[index].local_initializer() == Some(slot)
            && matches!(from.as_slice(), [Binary("and" | "or", ..)]) =>
        {
          Some(index)
        }
        Stmt::If(test, ..) if choice_tests_register(test, base) => {
          index.checked_sub(1).filter(|&start| {
            body[start].local_initializer() == Some(slot)
              && matches!(&body[start], Stmt::Set(_, values)
              if matches!(values.as_slice(), [Call(..) | Method(..) | Field(..)]))
          })
        }
        Stmt::Call {
          base: call,
          expression,
        } if *call > base && expression.reads().contains(base) => {
          index.checked_sub(1).filter(|&start| {
            body[start].local_initializer() == Some(slot)
              && matches!(&body[start], Stmt::Set(_, values)
                if matches!(values.as_slice(), [Call(_, _, initial) | Method(_, _, _, initial)]
                  if *initial == base))
          })
        }
        Stmt::Set(targets, _)
          if live & !Live::below(base) == Live::EMPTY
            && matches!(targets.as_slice(), [Field(receiver, _)]
              if matches!(&**receiver, Reg(r) | RetainedLocal(r) if *r == base)) =>
        {
          // Constructor writes have already folded into the initializer.
          // A separate store can be the final use of a block-local table.
          body[..index]
            .iter()
            .rposition(|stmt| {
              !matches!(stmt, Stmt::Set(..) | Stmt::Call { .. })
                || !live_in(stmt, slot, Live::EMPTY).contains(base)
            })
            .filter(|&start| {
              body[start].table_destination() == Some(base)
                && body[start].local_initializer() == Some(slot)
                && captures(&body[start..=index]) & !Live::below(base) == Live::EMPTY
                && before(&body[start..=index], Live::EMPTY, Live::EMPTY) & !Live::below(base)
                  == Live::EMPTY
            })
        }
        _ => None,
      };
      if let Some(start) =
        start.filter(|&start| (occupied_before[start] | live) & slot == Live::EMPTY)
      {
        // The following statement starts its temporaries in this slot.
        // End the binding's lexical scope before that reuse.
        let scope = body.drain(start..=index).collect();
        body.insert(start, Stmt::locals(slot, scope));
        index = start;
      }
    }
    let stmt = &body[index];
    live = live_in(stmt, live, Live::ALL);
    next_base = match stmt {
      Stmt::Call { base, .. } => Some(*base),
      Stmt::For(first, ..) | Stmt::Each(first, ..) => first.checked_sub(3),
      Stmt::Return {
        base: Some(base),
        values,
      } if !values.is_empty() && !reads(values).contains(*base) => Some(*base),
      Stmt::Set(_, values) => match values.as_slice() {
        [Call(_, _, base) | Method(_, _, _, base) | Table { base, .. }] => Some(*base),
        _ => None,
      },
      _ => None,
    };
  }
}

// A for loop's three hidden controls start above its enclosing locals.
// A later loop with a lower base can reuse a suffix of those local slots.
fn scope_reused_loop_slots(body: &mut Vec<Stmt>, occupied: Live) {
  let loops: Vec<_> = body
    .iter()
    .enumerate()
    .filter_map(|(index, stmt)| match stmt {
      Stmt::For(first, ..) | Stmt::Each(first, ..) => Some((index, first.checked_sub(3)?)),
      _ => None,
    })
    .collect();
  if !loops.windows(2).any(|pair| pair[0].1 > pair[1].1) {
    return;
  }
  let mut live = Live::EMPTY;
  let mut live_at = vec![Live::EMPTY; body.len()];
  for (stmt, entry) in body.iter().zip(&mut live_at).rev() {
    live = live_in(stmt, live, Live::ALL);
    *entry = live;
  }
  let mut scopes = Vec::new();
  let mut last_end = 0;
  for pair in loops.windows(2) {
    let (previous, old_base) = pair[0];
    let (mut end, base) = pair[1];
    if base >= old_base {
      continue;
    }
    // A scalar write to an outer local does not need the reclaimed slots.
    while end > previous + 1
      && matches!(&body[end - 1], Stmt::Set(to, from)
        if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [Bool(_) | Nil | K(_)]) if *dst < base))
    {
      end -= 1;
    }
    if (occupied | live_at[end]) & range(base, old_base) != Live::EMPTY {
      continue;
    }
    // Each reclaimed slot must first be used by its own initializer, in
    // register order. Keep any intervening effects in their original order.
    let mut next = base;
    let mut declarations = Vec::new();
    for (index, stmt) in body[..previous].iter().enumerate() {
      let used = stmt.free_registers() & range(next, old_base);
      if used == Live::EMPTY {
        continue;
      }
      let Stmt::Set(targets, _) = stmt else { break };
      let limit = next + targets.len();
      let locals = range(next, limit);
      if index < last_end
        || limit > old_base
        || used != locals
        || stmt.local_initializer() != Some(locals)
        || !targets
          .iter()
          .zip(next..limit)
          .all(|(target, register)| matches!(target, Reg(slot) if *slot == register))
      {
        break;
      }
      declarations.push((index, locals));
      next = limit;
      if next == old_base {
        scopes.push((end, declarations));
        last_end = end;
        break;
      }
    }
  }
  for (end, declarations) in scopes.into_iter().rev() {
    let start = declarations[0].0;
    let mut span: Vec<_> = body.drain(start..end).collect();
    for (index, slots) in declarations.into_iter().rev() {
      let scope = span.split_off(index - start);
      span.push(Stmt::locals(slots, scope));
    }
    body.splice(start..start, span);
  }
}

// An initializer can introduce a lexical local inside a branch or an
// iteration when it writes before any use and the slot is private to the body.
// Keep captured slots and values used outside that body in their scope.
pub(super) fn scope_initializers(
  body: &mut Vec<Stmt>,
  mut earlier: Live,
  reservations: ScopeReservations,
) {
  #[derive(Clone, Copy, PartialEq, Eq)]
  enum Block {
    Arm,
    For,
    ConditionalLoop,
  }

  let occupied = earlier | reservations.captured;
  let mut later = Live::EMPTY;
  let mut later_values = Live::EMPTY;
  let mut live_after = Live::EMPTY;
  let mut next_nil_group = Live::EMPTY;
  let mut later_nil = Live::EMPTY;
  let suffix: Vec<_> = body
    .iter()
    .rev()
    .map(|stmt| {
      let after = (later, later_values, live_after, next_nil_group, later_nil);
      let nil_slots = match stmt {
        Stmt::Set(_, values) if matches!(values.as_slice(), [Nil]) => {
          stmt.local_initializer().unwrap_or(Live::EMPTY)
        }
        _ => Live::EMPTY,
      };
      next_nil_group = if nil_slots.count() > 1 {
        nil_slots
      } else {
        Live::EMPTY
      };
      let uses = stmt.free_registers();
      later |= uses;
      // An intervening branch or loop can reuse a slot for its own locals.
      // Keep the later nil initializer available if the block never reads
      // the incoming value of that slot.
      let prior_reads = match stmt {
        Stmt::If(..) | Stmt::ElseIf(..) | Stmt::For(..) | Stmt::Each(..) => {
          live_in(stmt, Live::EMPTY, Live::EMPTY)
        }
        _ => uses,
      };
      later_nil = (later_nil & !prior_reads) | nil_slots;
      // The old value cannot escape through a later assignment that
      // unconditionally overwrites the register before reading it.
      later_values = (later_values | uses) & !stmt.local_initializer().unwrap_or(Live::EMPTY);
      // The caller already reserves registers used outside this block.
      live_after = live_in(stmt, live_after, Live::EMPTY);
      after
    })
    .collect();

  fn scope_suffix(
    body: &mut Vec<Stmt>,
    outside: Live,
    kind: Block,
    reservations: ScopeReservations,
  ) {
    scope_initializers(body, outside, reservations);
    let reserved = if kind == Block::For {
      Live::EMPTY
    } else {
      reservations.nil
    };
    let mut seen = outside;
    let locals: Vec<_> = body
      .iter()
      .enumerate()
      .filter_map(|(index, stmt)| {
        // A nil write can declare a local inside an arm or loop. The
        // caller's live and earlier slots still protect outer locals.
        let nil_declaration = (kind == Block::Arm
          || (kind == Block::ConditionalLoop && reservations.keep_nil_declarations))
          && matches!(stmt, Stmt::Set(targets, values)
          if (targets.len() > 1 || reservations.keep_nil_declarations)
            && matches!(values.as_slice(), [Nil]));
        // Direct call results occupy the call's original temporary slots.
        // Assignments to existing locals copy from those slots instead.
        let direct_call = matches!(stmt, Stmt::Set(to, from)
          if matches!(from.as_slice(), [Call(_, _, base) | Method(_, _, _, base)]
            if to.iter().enumerate().all(|(i, to)| matches!(to, Reg(r) if *r == *base + i))));
        let local = stmt.local_initializer().filter(|slots| {
          *slots & seen == Live::EMPTY
            && (nil_declaration || *slots & reserved == Live::EMPTY || direct_call)
            && (index == 0
              || slots.count() == 1
              || kind == Block::Arm
              || *slots & reservations.copied_results == Live::EMPTY)
        });
        seen |= stmt.free_registers();
        local.map(|slots| (index, slots))
      })
      .collect();
    for (index, slots) in locals.into_iter().rev() {
      let suffix = body.split_off(index);
      body.push(Stmt::locals(slots, suffix));
    }
  }

  fn nil_initializers(body: &[Stmt]) -> Live {
    // Before elseif folding, the else arm of a conditional can hold
    // the rest of the chain as a single nested If.
    if let [Stmt::If(_, yes, no)] = body {
      return nil_initializers(yes) | nil_initializers(no);
    }
    body
      .iter()
      .filter_map(|stmt| match stmt {
        Stmt::Set(_, values) if matches!(values.as_slice(), [Nil]) => stmt.local_initializer(),
        _ => None,
      })
      .fold(Live::EMPTY, |slots, initialized| slots | initialized)
  }

  let scope_arm = |body: &mut Vec<Stmt>, outside, sibling_nil: Live, reusable: Live| {
    // An exclusive sibling can reuse a slot for its own nil initializer.
    // The outside registers still protect live and captured outer locals.
    let sibling_only = sibling_nil & !nil_initializers(body);
    let reservations = ScopeReservations {
      nil: reservations.nil & !(sibling_only | reusable),
      ..reservations
    };
    scope_suffix(body, outside, Block::Arm, reservations);
  };

  fn registers(body: &[Stmt]) -> Live {
    body
      .iter()
      .fold(Live::EMPTY, |regs, stmt| regs | stmt.free_registers())
  }
  // An arm shares the values it reads on entry. Registers it writes first
  // can hold private locals or temporaries independently of its siblings.
  let sibling_inputs = |body: &[Stmt]| before(body, Live::EMPTY, Live::EMPTY);

  for (stmt, (later, later_values, live_after, next_nil_group, later_nil)) in
    body.iter_mut().zip(suffix.into_iter().rev())
  {
    let outside = earlier | later;
    match stmt {
      // Lua allocates iteration locals above the loop variables. A later
      // loop can reuse their slots without reading the values left here.
      Stmt::For(r, bounds, body, _) => scope_suffix(
        body,
        earlier | live_after | reads(bounds) | Live::below(*r + 1),
        Block::For,
        reservations,
      ),
      Stmt::Each(r, count, iter, body, _) => scope_suffix(
        body,
        earlier | live_after | reads(iter) | Live::below(*r + *count),
        Block::For,
        reservations,
      ),
      Stmt::Locals(slots, body, ..) => {
        scope_suffix(body, outside | *slots, Block::Arm, reservations)
      }
      Stmt::If(test, yes, no) => {
        let outside = earlier | live_after | test.reads();
        // Sibling arms can reuse the same local slot after their own writes.
        let yes_inputs = sibling_inputs(yes);
        let yes_nil = nil_initializers(yes);
        // An unused field read can produce a branch-local value in a
        // slot that the following declaration initializes again.
        let reusable = |arm: &[Stmt], other: &[Stmt]| match arm {
          [stmt @ Stmt::Set(_, values)]
            if other.is_empty() && matches!(values.as_slice(), [Field(..)]) =>
          {
            stmt.local_initializer().unwrap_or(Live::EMPTY) & next_nil_group
          }
          _ => Live::EMPTY,
        };
        let yes_reusable = reusable(yes, no) | later_nil;
        let no_reusable = reusable(no, yes) | later_nil;
        scope_arm(
          yes,
          outside | sibling_inputs(no),
          nil_initializers(no),
          yes_reusable,
        );
        scope_arm(no, outside | yes_inputs, yes_nil, no_reusable);
      }
      Stmt::ElseIf(arms, tail) => {
        let mut later = sibling_inputs(tail);
        let mut earlier = earlier | live_after;
        let mut siblings = Vec::with_capacity(arms.len());
        let mut sibling_nil = nil_initializers(tail);
        for (test, arm) in arms.iter().rev() {
          siblings.push(later);
          sibling_nil |= nil_initializers(arm);
          later |= sibling_inputs(arm);
          earlier |= test.reads();
        }
        for ((_, arm), later) in arms.iter_mut().zip(siblings.into_iter().rev()) {
          let used = sibling_inputs(arm);
          scope_arm(arm, earlier | later, sibling_nil, Live::EMPTY);
          earlier |= used;
        }
        scope_arm(tail, earlier, sibling_nil, Live::EMPTY);
      }
      Stmt::While(setup, test, body, ..) => {
        scope_suffix(
          body,
          earlier | live_after | registers(setup) | test.reads(),
          Block::ConditionalLoop,
          reservations,
        );
        if let Some(slots) = setup.first().and_then(Stmt::local_initializer) {
          if slots & (earlier | later_values | reservations.nil) == Live::EMPTY {
            // Lua's loop block must cover the initializer, the break
            // condition and the rest of the iteration.
            let mut iteration = std::mem::take(setup);
            let stop = negate(std::mem::replace(test, Bool(true)));
            iteration.push(Stmt::If(stop, vec![Stmt::Break], vec![]));
            iteration.append(body);
            body.push(Stmt::locals(slots, iteration));
          }
        }
      }
      Stmt::Repeat(body, test, _, base) => {
        let condition_inputs = test.reads() & !base.map_or(Live::EMPTY, Live::below);
        scope_suffix(
          body,
          earlier | live_after | condition_inputs,
          Block::ConditionalLoop,
          reservations,
        );
      }
      _ => {}
    }
    // Recovered block locals no longer reserve slots in later statements.
    earlier |= stmt.free_registers();
  }
  if reservations.keep_nil_declarations {
    scope_before_slot_reuse(body, occupied);
  }
  scope_reused_loop_slots(body, occupied);
}

pub(super) fn count_scoped_nil(body: &[Stmt], counts: &mut [usize; 256]) {
  for stmt in body {
    match stmt {
      Stmt::Locals(slots, scope, ..) => {
        if let Some(init @ Stmt::Set(targets, values)) = scope.first() {
          if matches!(values.as_slice(), [Nil]) && init.local_initializer() == Some(*slots) {
            for target in targets {
              if let Reg(reg) = target {
                counts[*reg] += 1;
              }
            }
          }
        }
        count_scoped_nil(scope, counts);
      }
      Stmt::If(_, yes, no) | Stmt::While(yes, _, no, ..) => {
        count_scoped_nil(yes, counts);
        count_scoped_nil(no, counts);
      }
      Stmt::ElseIf(arms, tail) => {
        for (_, arm) in arms {
          count_scoped_nil(arm, counts);
        }
        count_scoped_nil(tail, counts);
      }
      Stmt::For(_, _, block, _) | Stmt::Each(_, _, _, block, _) | Stmt::Repeat(block, _, ..) => {
        count_scoped_nil(block, counts);
      }
      _ => {}
    }
  }
}

struct Simplification<'a> {
  constants: &'a [Constant],
  cells: Live,
  parameters: Live,
  loop_outer_slots: Live,
  iterator_values: Live,
  guard_slot: Option<usize>,
  branch_inputs: Live,
  try_terminal_assignments: bool,
  try_capture_scopes: bool,
  try_register_lifetimes: bool,
  optimization: OptimizationLevel,
}

impl<'a> Simplification<'a> {
  fn new(
    constants: &'a [Constant],
    cells: Live,
    parameters: Live,
    optimization: OptimizationLevel,
  ) -> Self {
    Self {
      constants,
      cells,
      parameters,
      loop_outer_slots: Live::EMPTY,
      iterator_values: Live::EMPTY,
      guard_slot: None,
      branch_inputs: Live::EMPTY,
      try_terminal_assignments: false,
      try_capture_scopes: false,
      try_register_lifetimes: false,
      optimization,
    }
  }
}

const OPTIMIZATION_WINDOW: usize = 2048;

fn window_boundaries(body: &[Stmt]) -> Vec<usize> {
  let count = body.len().saturating_sub(1) / OPTIMIZATION_WINDOW;
  if count == 0 {
    return Vec::new();
  }
  let mut boundaries = vec![(usize::MAX, usize::MAX, 0); count];
  let mut live = Live::EMPTY;
  for (index, stmt) in body.iter().enumerate().rev() {
    live = live_in(stmt, live, Live::EMPTY);
    let window = (index + OPTIMIZATION_WINDOW / 2) / OPTIMIZATION_WINDOW;
    if (1..=count).contains(&window) {
      let distance = index.abs_diff(window * OPTIMIZATION_WINDOW);
      if distance <= OPTIMIZATION_WINDOW / 16 {
        // Fewer live temporaries favor a cut between completed expressions.
        // Prefer the original boundary when it has the same liveness.
        let candidate = (live.count(), distance, index);
        boundaries[window - 1] = boundaries[window - 1].min(candidate);
      }
    }
  }
  boundaries.into_iter().map(|(_, _, index)| index).collect()
}

fn attach_exported_table(body: &mut Vec<Stmt>) {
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
  if closure != stored || pins.contains(*receiver) {
    return None;
  }

  let previous = capture.checked_sub(1)?;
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
  if slot != receiver
    || !(matches!(value, Global(_)) || try_register_lifetimes && matches!(value, Up(_)))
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

fn capture_setup_start(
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

fn assemble_captured_call(
  body: &[Stmt],
  call_index: usize,
  open: &[Live],
  after: Live,
  constants: &[Constant],
  cells: Live,
) -> Option<(usize, Expr)> {
  let (call @ Call(callee, args, base), results) = staged_call(&body[call_index])? else {
    return None;
  };
  if !matches!(callee.as_ref(), Reg(r) if r == base)
    || !args.iter().enumerate().all(|(i, arg)| {
      matches!(arg, Reg(r) if *r == base + i + 1) || i + 1 == args.len() && matches!(arg, Spread(_))
    })
  {
    return None;
  }
  let temps = !Live::below(*base);
  let blocked = open[call_index] | (after & !results) | cells;
  let mut remaining = call.reads() & temps;
  let mut expression = Stmt::Return {
    base: None,
    values: vec![call.clone()],
  };
  let mut captures_argument = false;
  let mut index = call_index;
  while index > 0 {
    index -= 1;
    let (target, value) = single_store(&body[index])?;
    let (slot, value) = match target {
      Reg(slot) => (*slot, Cow::Borrowed(value)),
      Field(table, _) => {
        let Reg(owner) = table.as_ref() else {
          return None;
        };
        if !remaining.contains(*owner) || blocked.contains(*owner) {
          return None;
        }
        // A record constructor has no SETLIST to trigger frame recovery.
        // Find its allocation without crossing a write to an older binding.
        let start = body[..index]
          .iter()
          .rposition(|stmt| match single_store(stmt) {
            Some((Reg(dst), _)) => dst <= owner,
            Some((Field(base, _), _)) => !matches!(base.as_ref(), Reg(dst) if dst >= owner),
            _ => true,
          })?;
        if body[start].table_destination() != Some(*owner) {
          return None;
        }
        let Stmt::Set(_, mut values) = constructor_frame(
          *owner,
          &body[start..=index],
          None,
          remaining | (after & !results),
          open[call_index] | cells,
          constants,
        )?
        else {
          return None;
        };
        index = start;
        (*owner, Cow::Owned(values.pop()?))
      }
      _ => return None,
    };
    if !remaining.contains(slot)
      || blocked.contains(slot)
      || !substitute_with_cells(&mut expression, slot, &value, open[call_index], cells)
    {
      return None;
    }
    // Substituting a SELF lookup ties its receiver to the first argument.
    let Stmt::Return { values, .. } = &mut expression else {
      unreachable!()
    };
    if matches!(value.as_ref(), Field(..)) {
      simplify_expr(&mut values[0], open[call_index], constants);
    }
    captures_argument |= expression_captures(&value) != Live::EMPTY;
    remaining = values[0].reads() & temps;
    if remaining == Live::EMPTY {
      return captures_argument.then(|| (index, values.pop().unwrap()));
    }
  }
  None
}

// Assemble calls with captured arguments before splitting the block by
// upvalue lifetime. Lua can reuse the callable's slot for a result that
// becomes captured later in the block.
fn fold_captured_calls(body: &mut Vec<Stmt>, constants: &[Constant], cells: Live) {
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
    if let Some((start, call)) =
      assemble_captured_call(body, index, &open_before, after, constants, cells)
    {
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

fn retain_surplus_initializers(body: &mut Vec<Stmt>, locals: Live, after: Live, on_break: Live) {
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

pub fn block(
  body: &mut Vec<Stmt>,
  constants: &[Constant],
  cells: Live,
  parameters: Live,
  optimization: OptimizationLevel,
  try_terminal_assignments: bool,
  try_register_lifetimes: bool,
) {
  let settings = Simplification {
    try_terminal_assignments,
    try_register_lifetimes,
    ..Simplification::new(constants, cells, parameters, optimization)
  };
  fold_captured_calls(body, constants, cells);
  if optimization == OptimizationLevel::Roundtrip {
    if let Some(init @ Stmt::Set(targets, _)) = body.first() {
      if matches!(targets.first(), Some(Reg(first)) if parameters == Live::below(*first)) {
        if let Some(locals) = init.local_initializer() {
          retain_surplus_initializers(body, locals, Live::EMPTY, Live::EMPTY);
        }
      }
    }
  }
  let mut segments = vec![(0, Live::EMPTY, Live::EMPTY)];
  let boundaries = window_boundaries(body);
  let split_long_block = !boundaries.is_empty();
  let mut boundaries = boundaries.into_iter().peekable();
  let mut pins = Live::EMPTY;
  let mut previous = Live::EMPTY;
  for (i, stmt) in body.iter().enumerate() {
    let prior_pins = pins;
    pins |= new_captures(stmt);
    // Split long table initializers into bounded optimization windows.
    let periodic = boundaries.next_if_eq(&i).is_some();
    let captures_changed = previous != pins;
    if captures_changed || periodic {
      let start = if captures_changed {
        let setup = match stmt {
          // The for header runs before the body creates its first captures.
          // Keep it with the preceding operands under their incoming pins.
          Stmt::For(_, bounds, ..) | Stmt::Each(_, _, bounds, ..)
            if operand_captures(bounds) & !prior_pins == Live::EMPTY =>
          {
            i + 1
          }
          _ => capture_setup_start(body, i, pins, &settings),
        };
        if segments
          .last()
          .is_some_and(|(previous, ..)| setup < *previous)
        {
          i
        } else {
          setup
        }
      } else {
        i
      };
      let mut starts_binding = Live::EMPTY;
      if let Stmt::Set(lhs, rhs) = stmt {
        starts_binding = closure_destination(lhs, rhs) & !prior_pins;
      }
      let closure_slots = starts_binding;
      if let Some(Stmt::Set(lhs, rhs)) = i.checked_sub(1).and_then(|prior| body.get(prior)) {
        // An explicit nil initialization is still part of the original
        // local declaration when it immediately precedes the closure.
        if matches!(rhs.as_slice(), [Nil]) {
          starts_binding &= !lhs.iter().fold(Live::EMPTY, |initialized, to| match to {
            Reg(r) => initialized | bit(*r),
            _ => initialized,
          });
        }
      }
      if segments.last().is_some_and(|(index, ..)| *index == start) {
        segments.pop();
      }
      let mut entry_pins = pins & !starts_binding;
      if optimization == OptimizationLevel::Roundtrip && start == i {
        if let Some(Stmt::Set(to, from)) = start.checked_sub(1).and_then(|at| body.get(at)) {
          // Keep the preceding initializer available to the reassignment
          // pass even when the two writes fall in different capture windows.
          if let ([Reg(reg)], [K(_) | Bool(_) | Nil]) = (to.as_slice(), from.as_slice()) {
            entry_pins |= closure_slots & bit(*reg);
          }
        }
      }
      segments.push((start, pins, entry_pins));
      previous = pins;
    }
    // Subsequent writes to this register can no longer affect the closure.
    if let Stmt::Close { slots, .. } = stmt {
      pins &= !*slots;
    }
  }
  let mut exit = pins;
  let mut optimized: Vec<(Live, Live, Vec<Stmt>)> = Vec::new();
  for (start, pins, entry_pins) in segments.into_iter().rev() {
    let mut part = body.split_off(start);
    simplify(&mut part, exit, Live::EMPTY, pins, &settings);
    // A window can end halfway through a list element. Rejoin neighboring
    // windows once they are small enough to recover a single Lua constructor.
    if let Some((right_pins, right_exit, right)) = optimized.last_mut() {
      if pins == *right_pins && part.len() + right.len() <= OPTIMIZATION_WINDOW {
        part.append(right);
        simplify(&mut part, *right_exit, Live::EMPTY, pins, &settings);
        exit = before(&part, *right_exit, Live::EMPTY) | entry_pins;
        *right = part;
        continue;
      }
    }
    let after = exit;
    exit = before(&part, exit, Live::EMPTY) | entry_pins;
    optimized.push((pins, after, part));
  }
  // A callback's first capture can split a table constructor or an argument
  // list. Finish simplifying each lifetime separately before joining them,
  // then protect all the captured slots while folding across the boundary.
  let mut windows = optimized.into_iter().rev().peekable();
  while let Some((initial_pins, mut exit, mut part)) = windows.next() {
    let mut pins = initial_pins;
    while let Some((more_pins, after, mut tail)) = windows.next_if(|(next, _, tail)| {
      *next != pins
        && pins & !*next == Live::EMPTY
        && part.len() + tail.len() <= OPTIMIZATION_WINDOW
    }) {
      // Finish earlier constructors before applying captures of reused
      // slots. Liveness still protects values read by the later closure.
      let fresh = more_pins & !pins;
      if optimization == OptimizationLevel::Roundtrip
        && pins != initial_pins
        && part.iter().any(|stmt| match stmt {
          Stmt::Set(to, values) => matches!((to.as_slice(), values.as_slice()),
            ([Reg(owner)], [Table {remaining_records, ..}])
              if fresh.contains(*owner) && *remaining_records > 0),
          Stmt::List(owner, _, values) => {
            fresh.contains(*owner) || reads(values) & fresh != Live::EMPTY
          }
          _ => false,
        })
      {
        simplify(&mut part, exit, Live::EMPTY, pins, &settings);
      }
      part.append(&mut tail);
      pins = more_pins;
      exit = after;
    }
    if pins != initial_pins {
      simplify(&mut part, exit, Live::EMPTY, pins, &settings);
    }
    body.append(&mut part);
  }
  if split_long_block {
    // Once the nested values have been simplified, adjacent writes can
    // finish the outer constructor across the original window boundaries.
    let captured = captures(body) | cells;
    constructors(body, captured, constants);
    if captured == Live::EMPTY {
      attach_exported_table(body);
    }
  }
  if body.iter().any(|s| matches!(s, Stmt::Close { .. })) {
    let mut later = cells;
    for stmt in body.iter_mut().rev() {
      if let Stmt::Close { slots, .. } = stmt {
        *slots &= later;
      } else {
        later |= stmt.free_registers();
      }
    }
    body.retain(|s| !matches!(s, Stmt::Close { slots, .. } if *slots == Live::EMPTY));
  }
  fold_returns(body, optimization == OptimizationLevel::Readable);
}
// Recover lazy value expressions while retaining explicit scalar assignments.
fn value_choice(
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

fn fold_returns(body: &mut Vec<Stmt>, fold_values: bool) {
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
// Lua creates the closure before SETTABLE reads the receiver and key.
// A literal key or a local key below the closure's result can still use
// that ordering. An explicit cell or computed operand needs its own read.
fn store_field_function(stmt: &mut Stmt, temp: usize, value: &Expr, cells: Live) -> bool {
  let Stmt::Set(dst, src) = stmt else {
    return false;
  };
  let ([Field(table, key)], [Reg(r)]) = (dst.as_slice(), src.as_slice()) else {
    return false;
  };
  let direct_key = match key.as_ref() {
    K(_) => true,
    Reg(slot) | RetainedLocal(slot) => *slot < temp && !cells.contains(*slot),
    _ => false,
  };
  if *r != temp
    || !matches!(value, Closure { .. })
    || !direct_key
    || !matches!(table.as_ref(), Reg(owner) if *owner != temp && !cells.contains(*owner))
  {
    return false;
  }
  src[0] = value.clone();
  true
}

fn copied_results(stmt: &Stmt, base: usize, count: usize) -> Option<&[Expr]> {
  let Stmt::Set(results, values) = stmt else {
    return None;
  };
  (results.len() == count
    && results
      .iter()
      .enumerate()
      .all(|(i, result)| matches!(result, Reg(slot) if *slot == base + i))
    && matches!(values.as_slice(), [Call(..) | Method(..) | Varargs]))
  .then_some(values)
}

fn is_staged_result(body: &[Stmt], result: usize, roundtrip: bool) -> bool {
  // Lua copies the highest result first. The producer of an unread lower
  // result can sit before several other copies from the same assignment.
  let producer = body.iter().rev().enumerate().find(|(offset, stmt)| {
    !roundtrip
      || !matches!(stmt, Stmt::Set(to, from) if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [Reg(src)]) if *dst < result && *src == result + offset + 1))
  });
  matches!(producer, Some((_, Stmt::Set(to, from)))
    if (to.len() == 1 || roundtrip)
      && (matches!(from.as_slice(), [Call(..) | Method(..)])
        || roundtrip && matches!(from.as_slice(), [Varargs]))
      && to.iter().any(|target| matches!(target, Reg(slot) if *slot == result)))
}

// Lua evaluates parallel assignment values from left to right and copies
// them to their destinations from right to left. Recover that assignment
// once each temporary is independent of the other values and dead afterward.
fn staged_assignment(body: &[Stmt], live: Live) -> Option<(usize, Stmt)> {
  fn assignment(stmt: &Stmt) -> Option<(usize, &Expr, &Expr)> {
    let (target @ (Reg(dst) | RetainedLocal(dst)), value) = single_store(stmt)? else {
      return None;
    };
    Some((*dst, target, value))
  }
  let (first_dst, _, Reg(base)) = assignment(body.last()?)? else {
    return None;
  };
  if first_dst >= *base || live.contains(*base) {
    return None;
  }
  let mut targets = Vec::new();
  let mut assigned = Live::EMPTY;
  for stmt in body.iter().rev() {
    let Some((dst, target, Reg(src))) = assignment(stmt) else {
      break;
    };
    if dst >= *base || assigned.contains(dst) || *src != *base + targets.len() {
      break;
    }
    assigned |= bit(dst);
    targets.push(target.clone());
  }
  let copied = targets.len();
  let temps = crate::registers::range(*base, *base + copied);
  if live & temps != Live::EMPTY {
    return None;
  }
  let before_copies = &body[..body.len() - copied];
  if copied > 1 {
    if let Some(values) = before_copies
      .last()
      .and_then(|stmt| copied_results(stmt, *base, copied))
      .filter(|values| reads(values) & temps == Live::EMPTY)
    {
      return Some((before_copies.len() - 1, Stmt::Set(targets, values.to_vec())));
    }
  }
  let staged_values = |statements: &[Stmt]| {
    statements
      .iter()
      .enumerate()
      .map(|(i, stmt)| {
        let (dst, _, value) = assignment(stmt)?;
        (dst == *base + i && value.reads() & temps == Live::EMPTY).then(|| value.clone())
      })
      .collect::<Option<Vec<Expr>>>()
  };
  let start = before_copies.len().checked_sub(copied)?;
  if copied > 1 {
    if let Some(values) = staged_values(&before_copies[start..]) {
      return Some((start, Stmt::Set(targets, values)));
    }
  }
  // The preceding pass may already have inlined the last value into its
  // destination, leaving only the copies of the earlier staged results.
  let (last, earlier) = before_copies.split_last()?;
  let (dst, target, value) = assignment(last)?;
  if dst >= *base || assigned.contains(dst) || value.reads() & temps != Live::EMPTY {
    return None;
  }
  let start = start.checked_sub(1)?;
  let mut values = staged_values(&earlier[start..])?;
  targets.push(target.clone());
  values.push(value.clone());
  Some((start, Stmt::Set(targets, values)))
}

// These statements can use Lua's existing registers and RK operands.
// A cell access or an expression that needs a temporary ends the scan.
fn lower_rk(operand: &Expr, limit: usize, cells: Live) -> bool {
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

fn uses_only_lower_registers(stmt: &Stmt, limit: usize, cells: Live) -> bool {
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
fn branch_allocates_at(body: &[Stmt], base: usize, cells: Live) -> bool {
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

// SETUPVAL and SETGLOBAL also store staged results from right to left.
// Keep every store, including repeated writes that can invoke a global
// setter and observe the state of the other destinations.
fn staged_nonlocal_assignment(body: &[Stmt], live: Live) -> Option<(usize, Stmt)> {
  let mut base = None;
  let mut targets = Vec::new();
  let mut has_nonlocal = false;
  for stmt in body.iter().rev() {
    let Stmt::Set(to, from) = stmt else { break };
    let ([target], [Reg(value)]) = (to.as_slice(), from.as_slice()) else {
      break;
    };
    let first = *base.get_or_insert(*value);
    if *value != first + targets.len() {
      break;
    }
    match target {
      Up(_) | Global(_) => has_nonlocal = true,
      Reg(slot) if *slot < first => {}
      _ => break,
    }
    targets.push(target.clone());
  }
  let base = base?;
  let count = targets.len();
  if !has_nonlocal || count < 2 {
    return None;
  }
  let producer = body.len().checked_sub(count + 1)?;
  let values = copied_results(&body[producer], base, count)?;
  let temps = crate::registers::range(base, base + count);
  if (live | reads(values)) & temps != Live::EMPTY {
    return None;
  }
  Some((producer, Stmt::Set(targets, values.to_vec())))
}

// With local receivers, Lua can stage the first value and write the second
// directly. The next expression must reuse the staging slot to establish
// where the temporary ends.
fn staged_local_field_pair(
  body: &[Stmt],
  following: &[(Stmt, Live)],
  live: Live,
  cells: Live,
) -> Option<(usize, Stmt)> {
  let [.., Stmt::Set(temporary, staged), Stmt::Set(right, right_value), Stmt::Set(left, left_value)] =
    body
  else {
    return None;
  };
  let ([Reg(slot)], [first]) = (temporary.as_slice(), staged.as_slice()) else {
    return None;
  };
  let ([Reg(result)], [last]) = (left_value.as_slice(), right_value.as_slice()) else {
    return None;
  };
  let ([left @ Field(left_table, left_key)], [right @ Field(right_table, right_key)]) =
    (left.as_slice(), right.as_slice())
  else {
    return None;
  };
  let (Reg(left_slot), K(left_index), Reg(right_slot), K(right_index)) = (
    left_table.as_ref(),
    left_key.as_ref(),
    right_table.as_ref(),
    right_key.as_ref(),
  ) else {
    return None;
  };
  let reuses_slot = match (first, following.last()) {
    (Nil, Some((Stmt::Each(index, ..), _))) => index.checked_sub(3) == Some(*slot),
    // A call returning into this slot declares a new local here. A call
    // with no result leaves the lifetime of a later write ambiguous.
    (Nil, Some((Stmt::Set(_, from), _))) => {
      matches!(from.as_slice(), [Call(_, _, base) | Method(_, _, _, base)] if base == slot)
        && following_call_at(following, *slot)
    }
    (Reg(r) | RetainedLocal(r), next) if r < slot => {
      following_call_at(following, *slot)
        || matches!(next, Some((Stmt::If(test, ..), _)) if guard_call_at(test, *slot))
    }
    _ => false,
  };
  if result != slot
    || left_slot >= slot
    || right_slot >= slot
    || left_index >= right_index
    || cells.contains(*left_slot)
    || cells.contains(*right_slot)
    || live.contains(*slot)
    || !reuses_slot
    || !matches!(last, K(_)) && !matches!(last, Reg(r) | RetainedLocal(r) if r < slot)
  {
    return None;
  }
  Some((
    body.len() - 3,
    Stmt::Set(
      vec![left.clone(), right.clone()],
      vec![first.clone(), last.clone()],
    ),
  ))
}

// The last call can supply all the results or follow scalar values that
// already occupy the first result slots.
fn staged_call_values(body: &[Stmt], base: usize, count: usize) -> Option<(usize, Vec<Expr>)> {
  let (last, before) = body.split_last()?;
  let Stmt::Set(results, _) = last else {
    return None;
  };
  let prefix = count.checked_sub(results.len())?;
  let start = before.len().checked_sub(prefix)?;
  let tail = copied_results(last, base + prefix, results.len())?;
  let mut values = Vec::with_capacity(prefix + tail.len());
  for (offset, stmt) in before[start..].iter().enumerate() {
    let Stmt::Set(to, from) = stmt else {
      return None;
    };
    let ([Reg(slot)], [value @ (Reg(_) | RetainedLocal(_) | K(_) | Nil | Bool(_))]) =
      (to.as_slice(), from.as_slice())
    else {
      return None;
    };
    if *slot != base + offset {
      return None;
    }
    values.push(value.clone());
  }
  values.extend_from_slice(tail);
  Some((start, values))
}

fn single_store(stmt: &Stmt) -> Option<(&Expr, &Expr)> {
  let Stmt::Set(to, from) = stmt else {
    return None;
  };
  let ([target], [value]) = (to.as_slice(), from.as_slice()) else {
    return None;
  };
  Some((target, value))
}

fn index_operands(target: &mut Expr) -> impl Iterator<Item = &mut Expr> {
  match target {
    Field(table, key) => [Some(table.as_mut()), Some(key.as_mut())],
    _ => [None, None],
  }
  .into_iter()
  .flatten()
}

// Replay the assignment's LHS preparation in source order. An indexed
// operand evaluates into the next temporary. Assigning to a local can
// instead save it for any earlier indexed destination that uses it.
fn prepared_assignment_targets(
  targets: &[&Expr],
  producers: &[&Expr],
  base: usize,
  cells: Live,
) -> Option<Vec<Expr>> {
  let first = base - producers.len();
  let temporaries = range(first, base);
  let mut next = first;
  let mut targets: Vec<_> = targets.iter().map(|target| (*target).clone()).collect();
  for index in 0..targets.len() {
    let (previous, current) = targets.split_at_mut(index);
    let target = &mut current[0];
    if let Reg(dst) = target {
      if *dst >= first || cells.contains(*dst) {
        return None;
      }
      let saved = producers.get(next - first);
      let mut used = false;
      for operand in previous.iter_mut().flat_map(index_operands) {
        if matches!(operand, Reg(local) | RetainedLocal(local) if local == dst) {
          return None;
        }
        if matches!(operand, Reg(slot) | RetainedLocal(slot) if *slot == next)
          && matches!(saved, Some(Reg(local) | RetainedLocal(local)) if local == dst)
        {
          // Retain the binding that the compiler copied for this conflict.
          *operand = RetainedLocal(*dst);
          used = true;
        }
      }
      next += usize::from(used);
    } else {
      for operand in index_operands(target) {
        let (Reg(slot) | RetainedLocal(slot)) = operand else {
          continue;
        };
        if !temporaries.contains(*slot) {
          continue;
        }
        let producer = producers[*slot - first];
        if matches!(producer, Reg(_) | RetainedLocal(_)) {
          continue;
        }
        if *slot != next || producer.reads() & (temporaries | cells) != Live::EMPTY {
          return None;
        }
        *operand = producer.clone();
        next += 1;
      }
    }
  }
  (next == base && reads(&targets) & (temporaries | cells) == Live::EMPTY).then_some(targets)
}

// Moving indexed operands into the left-hand side can change when Lua
// interns their constants. Keep the order of their first appearances.
pub(super) fn assignment_constants_in_order(
  prefix: &[Stmt],
  targets: &[Expr],
  values: &[Expr],
  constants: &[Constant],
  already_interned: impl Fn(usize) -> bool,
) -> bool {
  fn visit(expr: &Expr, constants: &[Constant], check: &mut impl FnMut(usize) -> bool) -> bool {
    match expr {
      K(index) | Global(index) => check(*index),
      Field(table, key) | Binary(_, table, key, _) => {
        visit(table, constants, check) && visit(key, constants, check)
      }
      Call(f, args, _) => {
        visit(f, constants, check) && args.iter().all(|arg| visit(arg, constants, check))
      }
      Method(receiver, name, args, _) => {
        visit(receiver, constants, check)
          && constants
            .iter()
            .position(|constant| {
              matches!(constant, Constant::String(bytes)
            if crate::source::identifier(bytes) == Some(name.as_str()))
            })
            .is_some_and(&mut *check)
          && args.iter().all(|arg| visit(arg, constants, check))
      }
      Unary(_, operand) | Spread(operand) | SingleResult(operand) => {
        visit(operand, constants, check)
      }
      Table { fields, .. } => fields.iter().all(|(key, value)| {
        key.as_ref().is_none_or(|key| visit(key, constants, check))
          && visit(value, constants, check)
      }),
      _ => true,
    }
  }
  let mut seen = HashSet::new();
  for stmt in prefix {
    if let Stmt::Set(lhs, rhs) = stmt {
      for expr in lhs.iter().chain(rhs) {
        visit(expr, constants, &mut |index| {
          seen.insert(index);
          true
        });
      }
    }
  }
  let mut last = None;
  targets.iter().chain(values).all(|expr| {
    visit(expr, constants, &mut |index| {
      if already_interned(index) || !seen.insert(index) {
        return true;
      }
      let ordered = last.is_none_or(|last| last < index);
      last = Some(index);
      ordered
    })
  })
}

// Decode the result slots before their stores are simplified separately.
// Each expression can supply one value, a final call's results, or nil padding.
fn staged_assignment_values(
  body: &[Stmt],
  base: usize,
  count: usize,
  at_entry: bool,
  last_staged_target: Option<&Expr>,
) -> Option<(usize, Vec<Expr>)> {
  let mut remaining = count;
  let mut values = Vec::with_capacity(count);
  let mut has_arity_adjustment = false;
  for (index, stmt) in body.iter().enumerate().rev() {
    let Stmt::Set(to, from) = stmt else {
      return None;
    };
    let [value] = from.as_slice() else {
      return None;
    };
    let value = if let RetainedLiteral(literal) = value {
      literal.as_ref()
    } else {
      value
    };
    let unfilled = remaining.checked_sub(to.len())?;
    let start = base + unfilled;
    if to.is_empty()
      || !to
        .iter()
        .enumerate()
        .all(|(i, dest)| matches!(dest, Reg(r) if *r == start + i))
    {
      return None;
    }
    match value {
      Nil => {
        has_arity_adjustment = true;
        values.extend(std::iter::repeat_n(Nil, to.len()));
      }
      Call(..) | Method(..) | Varargs => {
        has_arity_adjustment = true;
        if to.len() == 1 {
          values.push(value.clone());
        } else if remaining == count {
          values.push(Spread(Box::new(value.clone())));
        } else {
          return None;
        }
      }
      Spread(_) => return None,
      _ if to.len() == 1 => values.push(value.clone()),
      _ => return None,
    }
    remaining = unfilled;
    if remaining == 0 {
      // Lua stages every earlier RHS in a register, but stores the last
      // scalar directly when the target accepts its expression form.
      let scalar_uses_slot = match last_staged_target {
        None => true,
        Some(target @ (Field(..) | Global(_) | Up(_))) => match values.first() {
          Some(Field(..) | Global(_) | Up(_) | Table { .. }) => true,
          Some(Binary("+" | "-" | "*" | "/" | "%" | "^", left, right, _)) => {
            !matches!((&**left, &**right), (K(_), K(_)))
          }
          Some(K(index)) => *index >= 256 || !matches!(target, Field(..)),
          Some(Bool(_)) => !matches!(target, Field(..)),
          _ => false,
        },
        _ => false,
      };
      values.reverse();
      return (has_arity_adjustment || scalar_uses_slot).then_some((index, values));
    }
  }
  // The compiler omits nil initialization at instruction zero when
  // the destination is a fresh stack slot.
  if !at_entry {
    return None;
  }
  values.extend(std::iter::repeat_n(Nil, remaining));
  values.reverse();
  Some((0, values))
}

fn assignment_setup_start(body: &[Stmt], base: usize) -> usize {
  body
    .iter()
    .rposition(|stmt| {
      !matches!(stmt, Stmt::Set(to, _) if to.iter().all(|target|
        matches!(target, Reg(reg) if *reg >= base)))
    })
    .map_or(0, |index| index + 1)
}

fn simplify_assignment_setup(
  body: &[Stmt],
  base: usize,
  outputs: Live,
  captured: Live,
  constants: &[Constant],
) -> Vec<Stmt> {
  let mut setup = body
    .iter()
    .map(|stmt| match stmt {
      Stmt::Set(to, from) => Stmt::Set(to.clone(), from.clone()),
      _ => unreachable!(),
    })
    .collect();
  if !body.is_empty() {
    let settings = Simplification::new(
      constants,
      Live::EMPTY,
      Live::below(base),
      OptimizationLevel::Roundtrip,
    );
    simplify(&mut setup, outputs, Live::EMPTY, captured, &settings);
  }
  setup
}

fn valid_staged_target(target: &Expr, base: usize, first_temporary: usize) -> bool {
  match target {
    Reg(dst) => *dst < first_temporary,
    Field(..) => target.reads() & !Live::below(base) == Live::EMPTY,
    Global(_) | Up(_) => true,
    _ => false,
  }
}

fn staged_store_targets(
  body: &[Stmt],
  base: usize,
  first_temporary: usize,
  include_retained: bool,
) -> Vec<&Expr> {
  let mut targets = Vec::new();
  for stmt in body.iter().rev() {
    let Some((target, value)) = single_store(stmt) else {
      break;
    };
    let source = match value {
      Reg(slot) => *slot,
      RetainedLocal(slot) if include_retained => *slot,
      _ => break,
    };
    if source != base + targets.len() || !valid_staged_target(target, base, first_temporary) {
      break;
    }
    targets.push(target);
  }
  targets
}

pub(super) fn retained_staged_stores(
  body: &[Stmt],
  following_base: usize,
) -> Option<(usize, usize)> {
  let (_, Reg(base)) = single_store(body.last()?)? else {
    return None;
  };
  let base = *base;
  if following_base <= base {
    return None;
  }
  let count = staged_store_targets(body, base, base, false).len();
  if count < 2 || following_base != base + count {
    return None;
  }
  // All store operands remain below the next allocation. Their values
  // may be dead even though their local declarations still occupy slots.
  let stores = body.len() - count;
  let (start, values) = staged_assignment_values(&body[..stores], base, count, false, None)?;
  (reads(&values) & range(base, following_base) == Live::EMPTY).then_some((start, stores))
}

pub(super) fn parallel_assignment(
  body: &[Stmt],
  first_temporary: usize,
  at_entry: bool,
  registers_at_end: impl FnOnce() -> (Live, Live),
  constants: &[Constant],
) -> Option<(usize, Stmt)> {
  let (_, Reg(base)) = single_store(body.last()?)? else {
    return None;
  };
  let base = *base;
  if first_temporary > base {
    return None;
  }
  let mut targets = staged_store_targets(body, base, first_temporary, true);
  let staged_count = targets.len();
  if staged_count == 0 {
    return None;
  }
  let registers_at_end = std::cell::LazyCell::new(registers_at_end);
  if let [target @ (Field(..) | Global(_) | Up(_))] = targets.as_slice() {
    if first_temporary == base {
      let start = body.len().checked_sub(2)?;
      if let Some((Reg(dst), source @ (Reg(from) | RetainedLocal(from)))) =
        single_store(&body[start])
      {
        let slots = bit(base);
        let (live, captured) = *registers_at_end;
        if *dst == base && *from < base && (live | captured) & slots == Live::EMPTY {
          // When the last destination is an unchanged local, Lua emits
          // no store for it. Keep the staged copy used by the visible store.
          let stores = vec![
            Stmt::Set(vec![Reg(base)], vec![source.clone()]),
            Stmt::Set(vec![(*target).clone()], vec![RetainedLocal(base)]),
          ];
          return Some((
            start,
            Stmt::Locals(slots, stores, LocalScopeEnd::BeforeReuse),
          ));
        }
      }
    }
  }
  let scratch = range(first_temporary, base + staged_count);
  let may_omit_initial_nil = at_entry && first_temporary == base;
  let operands = |body: &[Stmt], last_staged_target: Option<&Expr>, last_value_reads: Live| {
    if let Some((start, values)) = staged_assignment_values(
      body,
      base,
      staged_count,
      may_omit_initial_nil,
      last_staged_target,
    ) {
      if reads(&values) & scratch == Live::EMPTY {
        return Some((start, values));
      }
    }
    let start = assignment_setup_start(body, base);
    let setup = &body[start..];
    // An operand can use several instructions in its own slot before the
    // assignment stores it, for example when reading a chain of fields.
    if !setup.iter().any(|stmt| {
      matches!(stmt, Stmt::Set(_, values)
      if reads(values) & scratch != Live::EMPTY
        || matches!(values.as_slice(), [Call(..) | Method(..)]))
    }) {
      return None;
    }
    let written = setup.iter().fold(Live::EMPTY, |slots, stmt| {
      let Stmt::Set(to, _) = stmt else {
        unreachable!()
      };
      slots | reads(to)
    });
    let (live, captured) = *registers_at_end;
    // Normalizing these operands must not remove a producer still read by
    // the final value stored directly to its destination.
    if written & (live | captured | last_value_reads) != Live::EMPTY {
      return None;
    }
    let normalized = simplify_assignment_setup(
      setup,
      base,
      range(base, base + staged_count),
      captured,
      constants,
    );
    let (0, values) = staged_assignment_values(
      &normalized,
      base,
      staged_count,
      may_omit_initial_nil && start == 0,
      last_staged_target,
    )?
    else {
      return None;
    };
    (reads(&values) & scratch == Live::EMPTY).then_some((start, values))
  };
  let before_stores = &body[..body.len() - staged_count];
  let staged = operands(before_stores, targets.last().copied(), Live::EMPTY);
  let (producer, mut values) = if let Some((producer, mut values)) = staged {
    // The compiler stores the padded values from registers. Supplying
    // an explicit last nil could instead make the final SETTABLE use RK.
    while values.len() > 1 && matches!(values.last(), Some(Nil)) {
      values.pop();
    }
    if values.len() < staged_count {
      if let Some(last @ (Call(..) | Method(..) | Varargs)) = values.last_mut() {
        *last = SingleResult(Box::new(std::mem::replace(last, Nil)));
      }
    }
    (producer, values)
  } else {
    let (last, before_last) = before_stores.split_last()?;
    let (target, value) = single_store(last)?;
    if !valid_staged_target(target, base, first_temporary) || matches!(value, Varargs | Spread(_)) {
      return None;
    }
    let (producer, mut values) = operands(before_last, None, value.reads())?;
    if matches!(values.last(), Some(Spread(_))) {
      return None;
    }
    targets.push(target);
    values.push(value.clone());
    (producer, values)
  };
  if targets.len() < 2 || reads(&values) & scratch != Live::EMPTY {
    return None;
  }
  let (live, captured) = *registers_at_end;
  if (live | captured) & scratch != Live::EMPTY {
    return None;
  }
  let setup_start = if first_temporary == base {
    producer
  } else {
    assignment_setup_start(&body[..producer], first_temporary)
  };
  let prepared_slots = range(first_temporary, base);
  let setup = simplify_assignment_setup(
    &body[setup_start..producer],
    first_temporary,
    prepared_slots,
    captured,
    constants,
  );
  if setup.len() != prepared_slots.count() {
    return None;
  }
  let prepared = setup
    .iter()
    .enumerate()
    .map(|(index, stmt)| {
      let (Reg(register), value) = single_store(stmt)? else {
        return None;
      };
      (*register == first_temporary + index).then_some(value)
    })
    .collect::<Option<Vec<_>>>()?;
  let mut targets = prepared_assignment_targets(&targets, &prepared, base, Live::EMPTY)?;
  for target in &mut targets {
    if let Reg(slot) = target {
      // The original stores moved into existing bindings below the
      // temporary range, even when their previous values were dead.
      *target = RetainedLocal(*slot);
    }
  }
  if matches!(values.as_slice(), [Nil]) {
    values[0] = PaddedNil;
  }
  Some((setup_start, Stmt::Set(targets, values)))
}

fn staged_indexed_assignment(
  body: &[Stmt],
  following: &[(Stmt, Live)],
  live: Live,
  settings: &Simplification<'_>,
) -> Option<(usize, Stmt)> {
  let (Field(..), Reg(base)) = single_store(body.last()?)? else {
    return None;
  };
  let base = *base;
  let valid_target = |target: &Expr| match target {
    Field(table, key) => {
      matches!(table.as_ref(), Reg(slot) if *slot < base)
        && matches!(key.as_ref(), Reg(_) | RetainedLocal(_) | K(_))
        && (target.reads() & !Live::below(base)) == Live::EMPTY
    }
    Reg(dst) => *dst < base,
    Global(_) | Up(_) => true,
    _ => false,
  };
  let mut targets = Vec::new();
  for stmt in body.iter().rev() {
    let Some((target, Reg(value))) = single_store(stmt) else {
      break;
    };
    if *value != base + targets.len() || !valid_target(target) {
      break;
    }
    targets.push(target);
  }
  let before_stores = &body[..body.len() - targets.len()];
  let (producer, values) =
    if let Some(results) = staged_call_values(before_stores, base, targets.len()) {
      results
    } else {
      let (last, staged) = before_stores.split_last()?;
      let (target, value) = single_store(last)?;
      if !valid_target(target)
        || !matches!(
          value,
          Reg(_) | RetainedLocal(_) | K(_) | Bool(_) | Nil | Call(..) | Method(..) | Table { .. }
        )
      {
        return None;
      }
      let producer = staged.len().checked_sub(targets.len())?;
      let mut values = staged[producer..]
        .iter()
        .enumerate()
        .map(|(offset, stmt)| {
          let (Reg(slot), value) = single_store(stmt)? else {
            return None;
          };
          (*slot == base + offset).then(|| value.clone())
        })
        .collect::<Option<Vec<_>>>()?;
      values.push(value.clone());
      targets.push(target);
      (producer, values)
    };
  if targets.len() < 2 {
    return None;
  }

  let indexed = targets.iter().fold(Live::EMPTY, |slots, target| {
    slots
      | match target {
        Field(..) => target.reads(),
        _ => Live::EMPTY,
      }
  });
  let reuses = |slot| {
    following_call_at(following, slot)
      || match following.last() {
        Some((Stmt::For(first, ..) | Stmt::Each(first, ..), _)) => {
          first.checked_sub(3) == Some(slot)
        }
        Some((Stmt::If(test, ..), _)) => guard_call_at(test, slot),
        Some((
          Stmt::Return {
            base: Some(start),
            values,
          },
          _,
        )) => *start == slot && (values.len() > 1 || matches!(values.as_slice(), [Spread(_)])),
        _ => false,
      }
  };
  let terminal = settings.try_terminal_assignments
    && matches!(following, [(Stmt::Return { values, .. }, _)]
      if matches!(values.as_slice(), [] | [Reg(_) | RetainedLocal(_)]));
  // An allocation at this base proves the prepared operands were temporary.
  // A direct return leaves no subsequent allocations to constrain the base.
  // In that case, try the contiguous indexed setup and check its live slots
  // and the constant order below.
  let staged = (0..base)
    .rev()
    .zip(before_stores[..producer].iter().rev())
    .map_while(|(slot, statement)| {
      let (Reg(dst), value) = single_store(statement)? else {
        return None;
      };
      (*dst == slot && indexed.contains(slot)).then_some((slot, value))
    });
  let mut prepared = Vec::new();
  let mut base_confirmed = false;
  for (slot, value) in staged {
    prepared.push(value);
    // A pair of nonlocal receivers also exposes the staging base without a
    // subsequent allocation. Lua loads both before storing either field.
    let nonlocal_pair = matches!(prepared.as_slice(), [Global(_) | Up(_), Global(_) | Up(_)])
      && matches!(targets.as_slice(), [Field(left, left_key), Field(right, right_key)]
        if matches!((&**left, &**right, &**left_key, &**right_key),
          (Reg(a), Reg(b), K(x), K(y)) if *a == slot && *b == slot + 1 && x < y));
    if reuses(slot) || nonlocal_pair {
      base_confirmed = true;
      break;
    }
  }
  if !base_confirmed {
    if !terminal {
      return None;
    }
    let start = producer - prepared.len();
    let occupied = body[..start].iter().fold(
      settings.parameters
        | settings.branch_inputs
        | settings.loop_outer_slots
        | settings.iterator_values,
      |slots, stmt| slots | stmt.free_registers(),
    );
    // Stop above a binding that already existed before these operands.
    if let Some(slot) = (base - prepared.len()..base).rfind(|&slot| occupied.contains(slot)) {
      prepared.truncate(base - slot - 1);
    }
  }
  if prepared.is_empty() {
    return None;
  }
  let slot = base - prepared.len();
  let temporaries = range(slot, base + targets.len());
  if (live | reads(&values) | settings.cells) & temporaries != Live::EMPTY {
    return None;
  }
  prepared.reverse();
  let recovered = prepared_assignment_targets(&targets, &prepared, base, settings.cells)?;
  let start = producer - prepared.len();
  assignment_constants_in_order(
    &body[..start],
    &recovered,
    &values,
    settings.constants,
    |_| false,
  )
  .then_some((start, Stmt::Set(recovered, values)))
}

// Lua interns the field keys on the left before it emits the method lookup
// on the right. A receiver already in a local slot needs no additional copy.
fn ordered_method_fields(targets: &[&Expr], values: &[Expr], constants: &[Constant]) -> bool {
  let [Method(receiver, name, args, _)] = values else {
    return false;
  };
  let (Reg(register) | RetainedLocal(register)) = receiver.as_ref() else {
    return false;
  };
  let Some(Field(_, first)) = targets.first() else {
    return false;
  };
  let K(key) = first.as_ref() else {
    return false;
  };
  args.is_empty()
    && matches!(constants.get(key + targets.len()), Some(Constant::String(bytes))
      if crate::source::identifier(bytes) == Some(name.as_str()))
    && targets.iter().enumerate().all(|(offset, target)| {
      matches!(target, Field(table, field)
        if matches!(table.as_ref(), Reg(slot) if slot == register)
          && matches!(field.as_ref(), K(index) if *index == key + offset))
    })
}

// Recover calls and stores without moving any receiver read past the call
// or changing the right-to-left order of the stores.
fn staged_field_assignment(
  body: &[Stmt],
  following: &[(Stmt, Live)],
  live: Live,
  settings: &Simplification<'_>,
  following_call_base: Option<usize>,
  terminal: bool,
) -> Option<(usize, Stmt, usize)> {
  let mut base = None;
  let mut targets = Vec::new();
  let mut fields = 0;
  for stmt in body.iter().rev() {
    let Stmt::Set(to, from) = stmt else { break };
    let ([target], [Reg(value)]) = (to.as_slice(), from.as_slice()) else {
      break;
    };
    let first = *base.get_or_insert(*value);
    if *value != first + targets.len() {
      break;
    }
    match target {
      Field(table, key)
        if matches!(table.as_ref(), Reg(slot) if *slot < first) && matches!(key.as_ref(), K(_)) =>
      {
        fields += 1;
      }
      Reg(slot) if *slot < first => {}
      Up(_) | Global(_) => {}
      _ => break,
    }
    targets.push(target);
  }
  let base = base?;
  let count = targets.len();
  if fields == 0 || count < 2 {
    return None;
  }
  let (producer, values) = staged_call_values(&body[..body.len() - count], base, count)?;
  let occupied = live | reads(&values);
  // The next call can reuse the first result slot. A table declaration there
  // followed by the loop's three hidden controls also rules out reserved result locals.
  let reused_for_loop = matches!(following,
    [.., (Stmt::For(index, ..) | Stmt::Each(index, ..), _), (next, _)]
      if next.table_destination() == Some(base) && index.checked_sub(3) == Some(base + 1));
  // Multiple return values and returned calls occupy temporary slots.
  // A single returned local can still refer directly to a reserved slot.
  let reused_for_return = matches!(following.last(),
    Some((Stmt::Return { base: Some(slot), values }, _)) if *slot == base
      && (values.len() > 1 || matches!(values.as_slice(), [Call(..) | Method(..) | Varargs | Spread(_)])));
  // An assigned call uses the same temporary base after its result has
  // been folded into the destination's existing local slot.
  let reused_for_assignment = matches!(following.last(), Some((Stmt::Set(to, from), _))
    if matches!((to.as_slice(), from.as_slice()),
      ([Reg(dst)], [Call(_, _, slot) | Method(_, _, _, slot)]) if *dst < base && *slot == base));
  let reused_for_arithmetic = matches!(following.last(), Some((Stmt::Set(to, from), _))
    if matches!((to.as_slice(), from.as_slice()),
      ([Field(..)], [Binary(_, _, _, Some(slot))]) if *slot == base));
  let receivers = if reused_for_loop
    || reused_for_return
    || reused_for_assignment
    || reused_for_arithmetic
    || following_call_base == Some(base)
    || following_call_at(following, base)
    || terminal && ordered_method_fields(&targets, &values, settings.constants)
  {
    !settings.cells
  } else {
    settings.parameters & !settings.cells
  };
  // Literal keys on these local receivers need no receiver temporaries.
  if fields == count
    && targets.iter().all(|target| {
      matches!(target, Field(table, _) if matches!(table.as_ref(), Reg(r) if receivers.contains(*r)))
    })
    && occupied & crate::registers::range(base, base + count) == Live::EMPTY
  {
    return Some((producer, Stmt::Set(targets.into_iter().cloned().collect(), values), base));
  }
  let first_table = base.checked_sub(fields)?;
  let start = producer.checked_sub(fields)?;
  let temporaries = crate::registers::range(first_table, base + count);
  if occupied & temporaries != Live::EMPTY {
    return None;
  }

  // Lua evaluates the indexed targets from left to right before the call,
  // even when only some destinations are fields.
  let lower_register =
    |expr: &Expr| matches!(expr, Reg(slot) | RetainedLocal(slot) if *slot < first_table);
  let mut staged = (first_table..base).zip(&body[start..producer]);
  let targets = targets
    .into_iter()
    .map(|target| match target {
      Field(table, key) => {
        let (slot, Stmt::Set(to, from)) = staged.next()? else {
          return None;
        };
        match (to.as_slice(), from.as_slice()) {
          ([Reg(dst)], [receiver])
            if *dst == slot
              && matches!(table.as_ref(), Reg(table) if *table == slot)
              && (matches!(receiver, Up(_) | Global(_))
                || matches!(receiver, Field(table, index) if lower_register(table)
                  && (lower_register(index) || matches!(index.as_ref(), K(k) if *k < 256)))) =>
          {
            Some(Field(Box::new(receiver.clone()), key.clone()))
          }
          _ => None,
        }
      }
      Reg(slot) if *slot >= first_table => None,
      _ => Some(target.clone()),
    })
    .collect::<Option<Vec<_>>>()?;
  Some((start, Stmt::Set(targets, values), base))
}

fn first_test(mut expression: &Expr) -> &Expr {
  while let Binary("and" | "or", first, _, _)
  | Unary(UnaryOp::Not | UnaryOp::MaterializedNot, first) = expression
  {
    expression = first;
  }
  expression
}

// Look for the register in the first test of the choice. A register used
// inside an operand's computation does not get its own slot for the test.
fn choice_tests_register(expression: &Expr, register: usize) -> bool {
  let reads_register =
    |operand: &Expr| matches!(operand, Reg(r) | RetainedLocal(r) if *r == register);
  match first_test(expression) {
    Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) => {
      reads_register(left) || reads_register(right)
    }
    operand => reads_register(operand),
  }
}

fn guard_call_at(test: &Expr, slot: usize) -> bool {
  let call =
    |value: &Expr| matches!(value, Call(_, _, base) | Method(_, _, _, base) if *base == slot);
  let existing = |value: &Expr| match value {
    Reg(r) | RetainedLocal(r) => *r < slot,
    K(index) => *index < 256,
    _ => false,
  };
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
fn locals_below_test_call(test: &Expr, preceding: Option<&Stmt>) -> Live {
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

fn guard_keeps_initializer(following: &[(Stmt, Live)], slot: usize, cells: Live) -> bool {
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

fn branch_updates_outer_local_before_call_results(arm: &[Stmt], guard: usize) -> bool {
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
fn loop_branch_reserves_guard(arm: &[Stmt], guard: usize, outer: Live, cells: Live) -> bool {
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
fn following_call_at(following: &[(Stmt, Live)], slot: usize) -> bool {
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
fn field_store_before_guarded_call(following: &[(Stmt, Live)], slot: usize) -> bool {
  let [.., (Stmt::If(test, yes, no), _), (Stmt::Set(to, from), _)] = following else {
    return false;
  };
  let is_lower = |expr: &Expr| match expr {
    Reg(r) | RetainedLocal(r) => *r < slot,
    K(index) => *index < 256,
    _ => false,
  };
  matches!((to.as_slice(), from.as_slice()), ([Field(table, key)], [value])
    if matches!(table.as_ref(), Up(_)) && is_lower(key) && is_lower(value))
    && matches!(test, Reg(r) | RetainedLocal(r) if *r < slot)
    && [(yes, no), (no, yes)].into_iter().any(|(arm, other)| {
      other.is_empty() && matches!(arm.as_slice(), [Stmt::Call { base, .. }] if *base == slot + 1)
    })
}

// A call with an open last argument may still have its argument setup
// between the callee lookup and the call in this simplification pass.
fn following_open_call_at(following: &[(Stmt, Live)], slot: usize) -> bool {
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

fn simplify_capture_scope(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  fresh_captures: Live,
  declared: Live,
  settings: &Simplification<'_>,
) {
  if fresh_captures != Live::EMPTY {
    fold_captured_calls(body, settings.constants, settings.cells);
    if settings.optimization == OptimizationLevel::Roundtrip && declared != Live::EMPTY {
      retain_surplus_initializers(body, declared, exit, on_break);
    }
    if let Some(first) = body
      .iter()
      .position(|stmt| new_captures(stmt) & fresh_captures != Live::EMPTY)
      .map(|index| capture_setup_start(body, index, pins, settings))
      .filter(|&index| index > 0)
    {
      // Finish initializers while fresh bindings are still private, then
      // rejoin the scope with its open bindings protected.
      let mut tail = body.split_off(first);
      simplify(&mut tail, exit, on_break, pins, settings);
      let required = before(&tail, exit, on_break);
      simplify(body, required, on_break, pins & !fresh_captures, settings);
      let suffix = body.len();
      body.append(&mut tail);
      simplify_with_prepared_suffix(body, exit, on_break, pins, settings, suffix);
      return;
    }
  }
  simplify(body, exit, on_break, pins, settings);
}

fn simplify(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
) {
  simplify_with_prepared_suffix(body, exit, on_break, pins, settings, body.len());
}

fn simplify_with_prepared_suffix(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
  suffix: usize,
) {
  let Simplification {
    cells,
    constants,
    parameters,
    loop_outer_slots,
    iterator_values,
    guard_slot,
    branch_inputs,
    try_register_lifetimes,
    optimization,
    ..
  } = *settings;
  let keep_unused_initializers = optimization == OptimizationLevel::Roundtrip;
  let mut live = exit;
  for index in (0..body.len()).rev() {
    let (preceding, remaining) = body.split_at_mut(index);
    let s = &mut remaining[0];
    // These children already saw the same live-out values and captures.
    // A guard at the splice can now see its preceding operand setup.
    if index >= suffix && (index != suffix || !matches!(s, Stmt::If(..))) {
      live = live_in(s, live, on_break) | pins;
      continue;
    }
    let across = through(s, live, on_break);
    let preceding = match s {
      Stmt::If(..) => preceding.last(),
      _ => None,
    };
    let visible_iterators = match s {
      Stmt::For(index, ..) => bit(*index),
      Stmt::Each(index, count, ..) => range(*index, *index + *count),
      _ => Live::EMPTY,
    };
    let simplify_arm = |arm: &mut Vec<Stmt>, test: Option<&Expr>| {
      // Keep an unused scalar write on a simple branch. A flag update
      // can share the arm with a write to a live outer local.
      if keep_unused_initializers {
        let needed = live | pins | parameters;
        match arm.as_slice() {
          [Stmt::Set(to, from)]
            if matches!((to.as_slice(), from.as_slice()), ([Reg(slot)], [K(_) | Bool(_)])
              if !needed.contains(*slot)) =>
          {
            return;
          }
          [Stmt::Set(flag, state), Stmt::Set(to, from)]
            if matches!((flag.as_slice(), state.as_slice(), to.as_slice(), from.as_slice()),
              ([Reg(slot)], [Bool(_)], [Reg(outer)], [K(_) | Bool(_) | Nil])
              if *outer < *slot && needed.contains(*outer) && !needed.contains(*slot)) =>
          {
            return;
          }
          _ => {}
        }
      }
      let tested = match test {
        Some(Unary(UnaryOp::Not | UnaryOp::MaterializedNot, operand)) => Some(operand.as_ref()),
        test => test,
      };
      let branch_inputs = if keep_unused_initializers {
        across | tested.map_or(Live::EMPTY, |test| locals_below_test_call(test, preceding))
      } else {
        across
      };
      let inner = Simplification {
        branch_inputs,
        guard_slot: match tested {
          Some(Reg(slot) | RetainedLocal(slot)) => Some(*slot),
          _ => None,
        },
        ..*settings
      };
      simplify(arm, live, on_break, pins, &inner);
    };
    match s {
      Stmt::If(test, a, b) => {
        if keep_unused_initializers && loop_outer_slots != Live::EMPTY {
          if let Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) = test {
            for operand in [left, right] {
              if let Reg(slot) = operand.as_ref() {
                if [&*a, &*b]
                  .iter()
                  .any(|arm| loop_branch_reserves_guard(arm, *slot, loop_outer_slots, cells))
                {
                  **operand = RetainedLocal(*slot);
                }
              }
            }
          }
        }
        simplify_arm(a, Some(test));
        simplify_arm(b, Some(test));
      }
      Stmt::ElseIf(arms, tail) => {
        for (test, b) in arms {
          simplify_expr(test, pins, constants);
          simplify_arm(b, Some(test));
        }
        simplify_arm(tail, None);
      }
      Stmt::Locals(_, _, LocalScopeEnd::BeforeReuse) => {}
      Stmt::Locals(slots, b, ..) => {
        let captured = captures(b);
        simplify_capture_scope(
          b,
          live & !*slots,
          on_break,
          pins | captured,
          captured & *slots & !pins,
          *slots,
          settings,
        );
      }
      Stmt::For(index, _, b, local) | Stmt::Each(index, _, _, b, local) => {
        // The three loop controls sit above the enclosing locals and
        // immediately below the first visible loop variable.
        let inner = Simplification {
          loop_outer_slots: loop_outer_slots | Live::below(index.saturating_sub(3)),
          iterator_values: iterator_values | visible_iterators,
          ..*settings
        };
        // Captures created by the body can already be open on a back edge.
        let body_pins = pins | captures(b) | local.lexical;
        simplify_capture_scope(
          b,
          across,
          live,
          body_pins,
          local.lexical & !pins,
          Live::EMPTY,
          &inner,
        );
      }
      Stmt::Repeat(b, c, _, base) => {
        // A terminal body cannot reach the test at runtime, but its
        // local initializers still determine the test's register frame.
        let bindings = c.reads() & base.map_or(Live::EMPTY, Live::below);
        for stmt in b.iter_mut() {
          if let Stmt::Set(targets, values) = stmt {
            if let [value @ (K(_) | Bool(_) | Nil)] = values.as_mut_slice() {
              if !targets.is_empty()
                && targets
                  .iter()
                  .all(|target| matches!(target, Reg(r) if bindings.contains(*r)))
              {
                *value = RetainedLiteral(Box::new(std::mem::replace(value, Nil)));
              }
            }
          }
        }
        b.push(Stmt::If(std::mem::replace(c, Nil), vec![], vec![]));
        simplify(b, across | live, live, pins, settings);
        let Some(Stmt::If(value, _, _)) = b.pop() else {
          unreachable!()
        };
        if keep_unused_initializers && base.is_none() {
          let mut operand = &value;
          while let Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) = operand {
            operand = inner;
          }
          if let Call(_, _, call_base) | Method(_, _, _, call_base) = operand {
            // The until call is prepared while the iteration's local
            // declarations are still in scope.
            *base = Some(*call_base);
          }
        }
        *c = value;
      }
      Stmt::While(setup, c, b, ..) => {
        simplify(b, across, live, pins, settings);
        // Optimize the operand and its setup together. The temporary return
        // represents one condition evaluation each time around the loop.
        let tail = before(b, across, live) | live;
        setup.push(Stmt::If(std::mem::replace(c, Nil), vec![], vec![]));
        simplify(setup, tail, live, pins, settings);
        if let Some(Stmt::If(value, _, _)) = setup.pop() {
          *c = value
        } else {
          unreachable!()
        }
      }
      _ => {}
    }
    if let Stmt::If(test, yes, no) = s {
      if let Some(choice) = value_choice(test, yes, no, pins, parameters, optimization) {
        *s = choice;
      }
    }
    live = live_in(s, live, on_break) | pins;
  }
  for _ in 0..12 {
    let mut changed = constructors(body, pins, constants);
    let mut rev: Vec<(Stmt, Live)> = Vec::with_capacity(body.len());
    let mut live = exit;
    let mut remaining = std::mem::take(body);
    let mut recovered_call_base = None;
    while !remaining.is_empty() {
      // Once a field assignment is recovered, its destinations are fields
      // and no longer expose the call's original result registers.
      let following_call_base = recovered_call_base.take();
      let mut call_base = None;
      let assignment = staged_indexed_assignment(&remaining, &rev, live | pins, settings)
        .or_else(|| staged_assignment(&remaining, live | pins))
        .or_else(|| staged_nonlocal_assignment(&remaining, live | pins))
        .or_else(|| {
          staged_field_assignment(
            &remaining,
            &rev,
            live | pins,
            settings,
            following_call_base,
            false,
          )
          .map(|(start, assignment, base)| {
            call_base = Some(base);
            (start, assignment)
          })
        })
        .or_else(|| staged_local_field_pair(&remaining, &rev, live | pins, cells));
      let mut s = if let Some((start, assignment)) = assignment {
        remaining.truncate(start);
        changed = true;
        assignment
      } else {
        remaining.pop().unwrap()
      };
      operands(&mut s, |e| changed |= simplify_expr(e, pins, constants));
      if let Some(after) = staged_constructor(&mut s, &mut rev, pins, constants) {
        live = after;
        changed = true;
      }
      if let (Stmt::Set(to, from), Some((Stmt::Each(i, _, iter, b, _), after))) =
        (&s, rev.last_mut())
      {
        let base = *i - 3;
        let hidden = bit(base) | bit(base + 1) | bit(base + 2);
        if matches!(&to[..],[Reg(a),Reg(b),Reg(c)] if *a==base && *b==base+1 && *c==base+2)
          && matches!(&iter[..],[Reg(a),Reg(b),Reg(c)] if *a==base && *b==base+1 && *c==base+2)
          && matches!(&from[..], [Call(..) | Method(..) | Varargs])
          && (before(b, *after, *after) | pins) & hidden == Live::EMPTY
        {
          *iter = vec![Spread(Box::new(from[0].clone()))];
          let (next, after) = rev.last().unwrap();
          live = live_in(next, *after, on_break) | pins;
          changed = true;
          continue;
        }
      }
      // LOADNIL can fill several arguments or list fields in one instruction.
      // Keep any slots that are captured or still needed after this consumer.
      // Consecutive scalar assignments can overwrite a whole local group.
      let nil_group_reset = keep_unused_initializers
        && matches!(&s, Stmt::Set(slots, values) if slots.len() > 1
          && matches!(values.as_slice(), [Nil])
          && rev.len() >= slots.len()
          && slots.iter().zip(rev.iter().rev()).all(|(slot, (stmt, _))|
            matches!(stmt, Stmt::Set(to, from) if matches!((slot, to.as_slice(), from.as_slice()),
              (Reg(initial), [Reg(dst)], [K(_) | Bool(_)]) if initial == dst))));
      if let (Stmt::Set(slots, values), Some(((next, after), later))) =
        (&mut s, rev.split_last_mut())
      {
        let nil_group = slots.len() > 1 && matches!(values.as_slice(), [Nil]);
        // A following branch or adjacent initializer can mark the nil group
        // as a local declaration whose slots affect later register allocation.
        let declared_locals = keep_unused_initializers
          && nil_group
          && match &*next {
            // Both loop forms allocate three hidden control slots before
            // the first visible variable. A preceding declaration can
            // reserve the entire range below those controls.
            Stmt::For(index, ..) | Stmt::Each(index, ..) => {
              matches!(slots.last(), Some(Reg(last)) if index.checked_sub(3) == Some(*last + 1))
            }
            Stmt::If(test, ..) => {
              let inputs = test.reads();
              slots
                .iter()
                .all(|slot| matches!(slot, Reg(r) if !inputs.contains(*r)))
            }
            Stmt::ElseIf(arms, _) => arms.first().is_some_and(|(test, _)| {
              let inputs = test.reads();
              slots
                .iter()
                .all(|slot| matches!(slot, Reg(r) if !inputs.contains(*r)))
            }),
            Stmt::Set(to, from) => {
              let used = next.free_registers();
              let initial_values_unused = slots
                .iter()
                .all(|slot| matches!(slot, Reg(r) if !live.contains(*r)));
              // A multi-value return packs its operands above the active
              // locals. The return can read a member of this declaration
              // while other members only reserve their slots.
              let terminal = later.iter().find(
                |(stmt, _)| !matches!(stmt, Stmt::Return { values, .. } if values.is_empty()),
              );
              let returned_from_group = initial_values_unused
                && match (slots.last(), terminal) {
                  (
                    Some(Reg(last)),
                    Some((
                      Stmt::Return {
                        base: Some(base),
                        values,
                      },
                      _,
                    )),
                  ) if *base == *last + 1 && values.len() > 1 => {
                    let returned = reads(values);
                    slots
                      .iter()
                      .any(|slot| matches!(slot, Reg(reg) if returned.contains(*reg)))
                  }
                  _ => false,
                };
              // A field can fill the first declared slot while another
              // member of the same group still carries its initial nil.
              let fills_first = matches!((slots.first(), slots.last(), to.as_slice(), from.as_slice()),
                (Some(Reg(first)), Some(Reg(last)), [Reg(dst)], [Field(receiver, _)])
                  if dst == first && live.contains(*last)
                    && matches!(receiver.as_ref(), Reg(table) | RetainedLocal(table) if table < first));
              let reserves_next_slot = matches!((slots.last(), to.as_slice(), from.as_slice()),
                (Some(Reg(last)), [Reg(dst)], [K(_) | Bool(_) | RetainedLiteral(_) | Field(..) | Call(..) | Method(..)]) if *dst == *last + 1);
              let before_table = matches!((slots.last(), to.as_slice(), from.as_slice()),
                (Some(Reg(last)), [Reg(dst)], [Table { base, .. }]) if *dst == *last + 1 && base == dst);
              let before_stored_value = matches!(
                (slots.last(), to.as_slice(), from.as_slice()),
                (Some(Reg(last)), [Global(_) | Up(_) | Field(..)],
                  [Table { base, .. } | Closure { base, .. }]) if *base == *last + 1
              );
              // Copies directly above the nil group can mark where the
              // branch allocated locals that receive their values later.
              let before_copies = matches!(slots.last(), Some(Reg(last)) if
                to.iter().enumerate().all(|(offset, target)| matches!(target, Reg(dst) if *dst == *last + 1 + offset)))
                && !to.is_empty()
                && to.len() == from.len()
                && from
                  .iter()
                  .all(|value| matches!(value, Reg(_) | RetainedLocal(_)))
                && initial_values_unused;
              // Lower-slot updates leave the group reserved. If the next
              // branch writes the whole group before it is read, keep its
              // declaration at the original position.
              let before_branch_results = matches!(slots.first(), Some(Reg(first))
                if uses_only_lower_registers(next, *first, cells)
                  && matches!(later.iter().rev().find(|(stmt, _)|
                    !uses_only_lower_registers(stmt, *first, cells)),
                    Some((Stmt::If(..) | Stmt::ElseIf(..), after_branch))
                    if slots.iter().all(|slot| matches!(slot,
                      Reg(r) if after_branch.contains(*r) && !live.contains(*r)))));
              fills_first
                || returned_from_group
                || before_branch_results
                || (reserves_next_slot || before_table || before_stored_value || before_copies)
                  && slots
                    .iter()
                    .all(|slot| matches!(slot, Reg(r) if !used.contains(*r)))
            }
            _ => false,
          };
        if nil_group && !declared_locals && !nil_group_reset {
          let across = through(next, *after, on_break) | pins | parameters;
          let count = slots.len();
          slots.retain(|slot| match slot {
            Reg(r) => {
              across.contains(*r) || (live.contains(*r) && !substitute(next, *r, &Nil, pins))
            }
            _ => true,
          });
          if slots.len() != count {
            changed = true;
            live = live_in(next, *after, on_break) | pins;
            if slots.is_empty() {
              continue;
            }
          }
        }
      }
      if let Stmt::Set(lhs, rhs) = &s {
        if let ([Reg(r)], [value]) = (&lhs[..], &rhs[..]) {
          // Parameter slots remain lexical locals for the function's lifetime.
          if (pins | parameters) & bit(*r) == Live::EMPTY {
            if live & bit(*r) == Live::EMPTY {
              // The readability mode can discard a dead scalar even when
              // its declaration would keep the original register allocation.
              if !keep_unused_initializers && matches!(value, K(_) | Bool(_) | Nil) {
                changed = true;
                continue;
              }
              let empty_table = matches!(value, Table { fields, .. } if fields.is_empty());
              // A constructor built in a higher slot and then moved was an
              // assignment to an existing local. Keep the write before and
              // after folding the constructor into the assignment.
              let reassigns_empty_table = keep_unused_initializers
                && match value {
                  Table { base, .. } => empty_table && *base > *r,
                  Reg(source) if source > r => matches!(remaining.last(), Some(Stmt::Set(to, from))
                    if matches!((to.as_slice(), from.as_slice()),
                      ([Reg(dst)], [Table { base, fields, .. }])
                        if dst == source && base == source && fields.is_empty())),
                  _ => false,
                };
              let preserve_slot =
                matches!(value, K(_) | Bool(_) | Nil) || (keep_unused_initializers && empty_table);
              // A call assignment requests a result even when the local is
              // unread. Keep it distinct from a zero-result call statement.
              // Keep the declaration when the branches overwrite its value
              // and the code after them still uses the slot. Earlier
              // statements can operate entirely below that local.
              let overwritten_in_branches = preserve_slot
                && {
                  let next_use = rev.iter().rev().find(|(stmt, _)| {
                    !matches!(value, K(_) | Bool(_)) || !uses_only_lower_registers(stmt, *r, cells)
                  });
                  matches!(next_use, Some((Stmt::If(..) | Stmt::ElseIf(..), after)) if after.contains(*r))
                };
              // Preserve staged copies until the parallel assignment can be
              // recovered, even when a destination has no later read.
              let assigned_result = matches!(value, Reg(src) if *src > *r
                && is_staged_result(&remaining, *src, keep_unused_initializers));
              // Keep explicit writes to locals below the loop controls or
              // live at the branch entry.
              // A copy from a known local can also reserve an unread slot.
              let preserve_local_write = keep_unused_initializers
                && (matches!(value, RetainedLocal(_))
                  || (loop_outer_slots | branch_inputs).contains(*r)
                    && matches!(value, K(_) | Bool(_) | Nil)
                  || loop_outer_slots.contains(*r)
                    && matches!(value, Reg(source) if (iterator_values | branch_inputs).contains(*source)));
              // The receiver copy from SELF remains until the method call is folded.
              let following_assignment = match rev.as_slice() {
                [.., (call @ Stmt::Set(to, from), _), (Stmt::Set(receiver, _), _)]
                  if matches!((to.as_slice(), from.as_slice(), receiver.as_slice()),
                    ([Reg(next), ..], [Call(callee, args, _)], [Reg(saved)])
                      if (to.len() == 1 || keep_unused_initializers)
                        && (*next == *r || *next == *r + 1) && *saved == *r + 2
                        && matches!(&**callee, Field(base, _) if matches!(&**base, Reg(reg) if reg == saved))
                        && matches!(args.first(), Some(Reg(reg)) if reg == saved)) =>
                {
                  Some(call)
                }
                [.., (stmt, _)] => Some(stmt),
                _ => None,
              };
              // Preserve the local when the next initializer or call starts
              // in the slot immediately above it.
              let adjacent_local = preserve_slot
                && match following_assignment {
                  Some(Stmt::Set(to, from)) => match (to.as_slice(), from.as_slice()) {
                    // LOADNIL can initialize several locals in one instruction.
                    ([Reg(next), _, ..], [initial])
                      if keep_unused_initializers
                        && matches!(value, K(_) | Bool(_) | Nil)
                        && (matches!(initial, Nil)
                          || matches!(initial, RetainedLiteral(value) if matches!(value.as_ref(), Nil))) =>
                    {
                      *next == *r + 1
                        && to.iter().enumerate().all(
                          |(offset, into)| matches!(into, Reg(slot) if *slot == *next + offset),
                        )
                    }
                    (
                      [Reg(next)],
                      [K(_)
                      | Bool(_)
                      | Nil
                      | RetainedLiteral(_)
                      | Table { .. }
                      | Field(..)
                      | Unary(..)
                      | Binary(..)],
                    ) => *next == *r + 1,
                    // A call's first result reveals the same boundary
                    // when its other results occupy adjacent slots.
                    ([Reg(next), ..], [Call(_, _, base) | Method(_, _, _, base)]) => {
                      *next == *r + 1 && (to.len() == 1 || keep_unused_initializers && base == next)
                    }
                    ([Reg(next)], [Closure { base, .. }]) => {
                      keep_unused_initializers && *base == *r + 1 && base == next
                    }
                    // A folded assignment still records where its value was allocated.
                    ([Global(_) | Up(_)], [Table { base, .. } | Closure { base, .. }]) => {
                      *base == *r + 1
                    }
                    _ => false,
                  },
                  Some(Stmt::Call { base, .. }) => {
                    keep_unused_initializers && !empty_table && *base == *r + 1
                  }
                  // A returned constructor uses the first slot above
                  // the locals even when its fields never read them.
                  Some(Stmt::Return {
                    base: Some(base),
                    values,
                  }) => {
                    keep_unused_initializers
                      && *base == *r + 1
                      && matches!(values.as_slice(), [Table { base: table, .. }] if table == base)
                  }
                  _ => false,
                };
              // A lexical slot can be initialized and then assigned again
              // before the first read. Keep the original initialization.
              let next_write = rev
                .iter()
                .rev()
                .find(|(stmt, _)| !uses_only_lower_registers(stmt, *r, cells))
                .map(|(stmt, _)| stmt);
              // Direct stores can leave an unread local allocated before a
              // call computes a new value for one of the reserved slots.
              let before_call_reassignment = try_register_lifetimes
                && preserve_slot
                && matches!(next_write, Some(Stmt::Set(to, from))
                  if matches!((to.as_slice(), from.as_slice()),
                    ([Reg(dst)], [Call(_, _, base) | Method(_, _, _, base)])
                      if *dst <= *r && *base == *r + 1));
              // The field's receiver is evaluated before its value. A global
              // or upvalue uses one temporary above the enclosing locals.
              let before_field_allocation = try_register_lifetimes
                && preserve_slot
                && next_write.is_some_and(|stmt| {
                  let Some((Field(receiver, key), Table { base, .. } | Closure { base, .. })) =
                    single_store(stmt)
                  else {
                    return false;
                  };
                  let next = *r + 1;
                  lower_rk(key, next, cells)
                    && match receiver.as_ref() {
                      Reg(owner) | RetainedLocal(owner) => {
                        *owner < next && !cells.contains(*owner) && *base == next
                      }
                      Global(_) | Up(_) => *base == next + 1,
                      _ => false,
                    }
                });
              let initialized_before_assignment = preserve_slot && (
                keep_unused_initializers && next_write.is_some_and(|stmt| {
                  stmt.local_initializer() == Some(bit(*r))
                    || matches!(stmt, Stmt::Set(to, from) if closure_destination(to, from) == bit(*r))
                })
                || following_assignment.is_some_and(|stmt| {
                  let Stmt::Set(to, from) = stmt else {
                    return false;
                  };
                  match (to.as_slice(), from.as_slice()) {
                    (targets, [Call(_, _, base) | Method(_, _, _, base)]) => {
                      (targets.len() == 1 || keep_unused_initializers && base > r)
                        && targets
                          .iter()
                          .any(|target| matches!(target, Reg(dst) if dst == r))
                    }
                    _ => false,
                  }
                }));
              // A nil write can clear an iterator or a local already read
              // by the guard or this block. A preceding write alone can
              // instead be a reused temporary.
              let clears_local = keep_unused_initializers
                && matches!(value, Nil)
                && (iterator_values.contains(*r)
                  || match remaining
                    .iter()
                    .rfind(|stmt| stmt.free_registers().contains(*r))
                  {
                    Some(stmt) => live_in(stmt, Live::EMPTY, Live::EMPTY).contains(*r),
                    None => guard_slot == Some(*r),
                  });
              // An intervening effect can leave the nil local reserved for
              // the following call even when its initial value is unused.
              let initialized_before_effect = keep_unused_initializers
                && matches!(value, Nil)
                && match rev.as_slice() {
                  [.., (Stmt::Set(to, from), _), (Stmt::Call { .. }, _)] => {
                    matches!((to.as_slice(), from.as_slice()),
                      ([Reg(dst)], [Call(..) | Method(..)]) if dst == r)
                  }
                  [.., (Stmt::Set(to, from), _), (Stmt::Set(target, scalar), _)] => {
                    matches!(
                      (target.as_slice(), scalar.as_slice()),
                      ([Up(_)], [K(_) | Bool(_)])
                    ) && matches!((to.as_slice(), from.as_slice()),
                        ([Reg(dst)], [Call(_, _, base) | Method(_, _, _, base)])
                          if *dst == *r + 1 && base == dst)
                  }
                  _ => false,
                };
              // After a call frees its base, a declaration can reserve that
              // slot and make the next call use the higher base.
              let between_calls = keep_unused_initializers
                && matches!(value, K(_) | Bool(_))
                && matches!(remaining.last(), Some(Stmt::Call { base, .. }) if base == r)
                && matches!(rev.last(), Some((Stmt::Call { base, .. }, _)) if *base == *r + 1);
              // A scalar write below the preceding call's frame updates a
              // slot that was already allocated when the call ran.
              let updates_local_after_call =
                keep_unused_initializers && matches!(value, K(_) | Bool(_)) && {
                  let mut preceding = remaining.iter().rev();
                  match preceding.next() {
                    Some(Stmt::Call { base, .. }) => *base > *r,
                    Some(Stmt::If(test, ..)) => {
                      locals_below_test_call(test, preceding.next()).contains(*r)
                    }
                    _ => false,
                  }
                };
              // Two direct stores use existing operands. The intervening
              // flag write does not supply a temporary to either store.
              let direct_field_store = |stmt: &Stmt| {
                uses_only_lower_registers(stmt, *r, cells)
                  && matches!(stmt, Stmt::Set(to, _) if matches!(to.as_slice(), [Field(..)]))
              };
              let between_field_stores = keep_unused_initializers
                && matches!(value, Bool(_))
                && remaining.last().is_some_and(direct_field_store)
                && rev.last().is_some_and(|(stmt, _)| direct_field_store(stmt));
              // A terminal scalar write can be an unused local initializer.
              let before_empty_return = keep_unused_initializers
                && matches!(value, K(_) | Bool(_))
                && matches!(following_assignment, Some(Stmt::Return { base: Some(_), values })
                  if values.is_empty());
              // A scalar initialized above a call result can go unread when
              // the next branch assigns it.
              let after_call_result = keep_unused_initializers
                && matches!(value, K(_) | Bool(_))
                && matches!(remaining.last(), Some(Stmt::Set(to, from))
                  if matches!((to.as_slice(), from.as_slice()),
                    ([Reg(dst)], [Call(..) | Method(..)]) if *dst + 1 == *r))
                && match following_assignment {
                  Some(Stmt::If(test, yes, no)) if !test.reads().contains(*r) => {
                    [yes, no].iter().any(|arm| {
                      matches!(arm.iter().find(|stmt| stmt.free_registers().contains(*r)),
                      Some(Stmt::Set(to, from)) if matches!(to.as_slice(), [Reg(dst)] if dst == r)
                        && !reads(from).contains(*r))
                    })
                  }
                  _ => false,
                };
              // A declaration can reserve the slot below the hidden loop
              // controls or below a call's multiple results.
              let before_iterator_or_results = keep_unused_initializers
                && match rev.last() {
                  Some((Stmt::For(index, ..) | Stmt::Each(index, ..), _)) => {
                    preserve_slot && index.checked_sub(3) == Some(*r + 1)
                  }
                  Some((Stmt::Set(to, from), _)) if to.len() > 1 => {
                    matches!(value, Nil | K(_) | Bool(_))
                      && matches!(to.first(), Some(Reg(next)) if *next == *r + 1)
                      && matches!(from.as_slice(), [Call(..) | Method(..)])
                  }
                  _ => false,
                };
              let reserved_across_guard = keep_unused_initializers
                && preserve_slot
                && guard_keeps_initializer(&rev, *r, cells);
              // The constructor and guarded call both start above this
              // captured value, even though neither reads it.
              let reserved_before_guarded_call = keep_unused_initializers
                && matches!(value, Up(_))
                && matches!(rev.as_slice(), [.., (Stmt::If(test, yes, no), _), (Stmt::Set(to, from), _)]
                if matches!(test, Reg(test) | RetainedLocal(test) if test < r)
                  && matches!((to.as_slice(), from.as_slice()),
                    ([Field(..)], [Table { base, .. }]) if base > r)
                  && [(yes, no), (no, yes)].into_iter().any(|(arm, other)| {
                    other.is_empty()
                      && matches!(arm.as_slice(), [Stmt::Call { base, .. }] if *base == *r + 1)
                  }));
              // A local can reserve the slot below a branch-local result
              // even when its value is ignored by the condition and body.
              let before_guard_results = keep_unused_initializers
                && matches!(value, Nil | Bool(_) | K(_))
                && match rev.last() {
                  Some((Stmt::If(test, yes, no), _)) if !test.reads().contains(*r) => {
                    [yes, no].iter().any(|arm| {
                      let first = arm.iter().find(|stmt| stmt.free_registers().contains(*r));
                      let assigns_call_result = |stmt: &Stmt| matches!(stmt, Stmt::Set(to, from)
                        if matches!((to.as_slice(), from.as_slice()),
                          ([Reg(dst)], [Call(..) | Method(..)]) if dst == r));
                      // Both arms can overwrite the same reserved local
                      // before any statement reads its initial value.
                      matches!(value, Nil)
                        && (first.is_some_and(assigns_call_result)
                          || matches!(first, Some(Stmt::If(nested_test, left, right))
                          if !nested_test.reads().contains(*r)
                            && [left, right].iter().all(|arm| arm.first().is_some_and(assigns_call_result)))
                        )
                        || {
                          let next = *r + 1;
                          let first = arm.iter().find(|stmt| {
                            let registers = stmt.free_registers();
                            registers.contains(*r) || registers.contains(next)
                          });
                          matches!(first, Some(Stmt::Set(to, from))
                            if matches!((to.as_slice(), from.as_slice()),
                              ([Reg(dst)], [Call(_, _, base) | Method(_, _, _, base)])
                                if *dst == next && (matches!(value, Nil) || *base == next)))
                        }
                    })
                  }
                  _ => false,
                };
              // A branch can overwrite an outer local with a concatenation
              // built in the free slots above it.
              let before_guard_concat = keep_unused_initializers
                && matches!(value, K(_))
                && matches!(rev.last(), Some((Stmt::If(test, yes, no), _)) if !test.reads().contains(*r)
                  && [yes, no].iter().any(|arm| matches!(arm.first(), Some(Stmt::Set(to, from))
                    if matches!((to.as_slice(), from.as_slice()),
                      ([Reg(dst)], [Binary("..", _, _, _)]) if dst == r))));
              // A returning guard can leave a slot unread until both
              // branches of the next test assign a field into it.
              let before_returning_guard = keep_unused_initializers
                && matches!(value, Nil)
                && matches!(rev.as_slice(),
                  [.., (Stmt::If(_, left, right), _), (Stmt::If(test, yes, no), _)]
                    if !test.reads().contains(*r)
                      && ((yes.is_empty() && matches!(no.as_slice(), [Stmt::Return { .. }]))
                        || (no.is_empty() && matches!(yes.as_slice(), [Stmt::Return { .. }])))
                      && [left, right].into_iter().all(|arm| matches!(arm.as_slice(),
                        [Stmt::Set(to, from)] if matches!((to.as_slice(), from.as_slice()),
                          ([Reg(dst)], [Field(..)]) if dst == r))));
              if !overwritten_in_branches
                && !reassigns_empty_table
                && !initialized_before_assignment
                && !assigned_result
                && !preserve_local_write
                && !adjacent_local
                && !before_field_allocation
                && !before_call_reassignment
                && !clears_local
                && !initialized_before_effect
                && !between_calls
                && !updates_local_after_call
                && !between_field_stores
                && !before_empty_return
                && !after_call_result
                && !before_iterator_or_results
                && !reserved_across_guard
                && !reserved_before_guarded_call
                && !before_guard_results
                && !before_guard_concat
                && !before_returning_guard
                && (value.inert() || empty_table)
              {
                changed = true;
                continue;
              }
            } else if let Some(((next, after), following)) = rev.split_last_mut() {
              // A call allocates results in temporary slots. A copy to a
              // lower slot is a separate assignment to an existing local,
              // whose lifetime continues after the temporaries are released.
              let assigns_call_result = keep_unused_initializers
                && matches!(&*next, Stmt::Set(_, values) if matches!(values.as_slice(),
                  [Binary("+" | "-" | "*" | "/" | "%" | "^", ..)]))
                && match value {
                  Call(_, _, base) | Method(_, _, _, base) => base > r,
                  Reg(source) => source > r && is_staged_result(&remaining, *source, true),
                  _ => false,
                };
              // Reuse a local already returned by the preceding guard.
              let returns_slot = |stmt: &Stmt| matches!(stmt, Stmt::Return { values: v, .. } if matches!(v.as_slice(), [Reg(dst)] if dst == r));
              let returned_early = returns_slot(next)
                && matches!(remaining.last(), Some(Stmt::If(_, yes, no))
                  if [yes, no].into_iter().any(|arm| matches!(arm.as_slice(), [stmt] if returns_slot(stmt))));
              // A completed call result takes this slot. The next write can
              // replace it directly before the return reads the same slot.
              let overwrites_call_result = keep_unused_initializers
                && returns_slot(next)
                && !value.reads().contains(*r)
                && matches!(remaining.last(), Some(Stmt::Set(to, from))
                  if matches!((to.as_slice(), from.as_slice()),
                    ([Reg(dst)], [Call(_, _, base) | Method(_, _, _, base)])
                      if dst == r && base == r));
              // A call can overwrite a local just before returning it.
              // Keep that assignment so the compiler reserves the original slot.
              let outer_slot = loop_outer_slots.contains(*r);
              let returns_reassigned_local = keep_unused_initializers
                && returns_slot(next)
                && (matches!(value, Call(..) | Method(..))
                  || matches!((value, remaining.last()), (Reg(src), Some(Stmt::Set(to, from)))
                    if (*src == *r + 1 || outer_slot && *src > *r)
                      && matches!((to.as_slice(), from.as_slice()),
                        ([Reg(dst)], [Call(..) | Method(..)]) if dst == src)))
                && (outer_slot
                  || matches!(remaining.iter().rfind(|stmt| stmt.free_registers().contains(*r)),
                    Some(Stmt::Set(to, from)) if matches!((to.as_slice(), from.as_slice()),
                      ([Reg(dst)], [initial]) if dst == r && (matches!(initial, K(_) | Bool(_))
                        || matches!(initial, Table { fields, .. } if fields.is_empty())))));
              let uses_next_slot = |stmt: &Stmt| match stmt {
                Stmt::For(index, ..) | Stmt::Each(index, ..) => {
                  index.checked_sub(3) == Some(*r + 1)
                }
                Stmt::Return {
                  base: Some(base),
                  values,
                } => *base == *r + 1 && !values.is_empty(),
                // A computed assignment target can use the guard's slot as
                // its own temporary before the constructor allocates a slot.
                Stmt::Set(to, values) => matches!((to.as_slice(), values.as_slice()),
                  ([Field(receiver, key)], [Table {base, ..}]) if *base == *r + 1
                    && matches!(receiver.as_ref(), Reg(_) | RetainedLocal(_))
                    && matches!(key.as_ref(), K(_) | Reg(_) | RetainedLocal(_))),
                _ => false,
              };
              // A boolean or short-circuit value has already met at its
              // result slot. Inlining the next truth test, including the
              // first term of a compound guard, would remove that join.
              let before_stored_guard = keep_unused_initializers
                && matches!(
                  value,
                  Binary("and" | "or" | "==" | "~=" | "<" | "<=" | ">" | ">=", ..)
                )
                && matches!(&*next, Stmt::If(test, ..)
                  if matches!(first_test(test), Reg(tested) | RetainedLocal(tested) if tested == r));
              // Before the constant pool fills, the compiler can encode a
              // literal directly here. A separate load preserves its slot.
              let before_rk_operand = keep_unused_initializers
                && constants.len() <= 256
                && matches!(value, K(_))
                && match &*next {
                  Stmt::Set(to, from) => matches!((to.as_slice(), from.as_slice()),
                    ([Field(..)], [Reg(source)]) if source == r),
                  Stmt::If(test, ..) => matches!(first_test(test),
                    Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _)
                      if [left, right].iter().any(|value| matches!(value.as_ref(), Reg(slot) if slot == r))),
                  _ => false,
                };
              // A branch can reuse a temporary above the guard's local
              // after writing a call result back into an outer local.
              let guard_local = matches!(value, Call(..) | Method(..)) || value.is_boolean();
              let before_branch_slot = keep_unused_initializers
                && guard_local
                && matches!(&*next, Stmt::If(test, yes, no) if test.reads().contains(*r)
                && [yes, no].into_iter().any(|arm| arm.first().is_some_and(|stmt| {
                  matches!(stmt, Stmt::Set(to, _) if matches!(to.as_slice(), [Reg(dst)] if *dst == *r + 1))
                    || uses_next_slot(stmt)
                    || (matches!(value, Call(..) | Method(..))
                      && choice_tests_register(test, *r)
                      && branch_updates_outer_local_before_call_results(arm, *r))
                })));
              // The following statement can still use a slot above the
              // guard's local, including after an arm updates an outer local.
              let before_following_slot = keep_unused_initializers
                && match (&*next, following.last()) {
                  (Stmt::If(test, yes, no), Some((stmt, _))) if test.reads().contains(*r) => {
                    let adjacent_call = matches!(stmt, Stmt::Call { base, .. } if *base == *r + 1);
                    let adjacent_results = matches!(value, Call(..) | Method(..))
                      && matches!(stmt, Stmt::Set(to, from)
                        if matches!(from.as_slice(), [Call(..) | Method(..)])
                          && to.len() > 1 && to.iter().enumerate().all(|(offset, target)|
                            matches!(target, Reg(dst) if *dst == *r + 1 + offset)));
                    let updates_outer_local = (adjacent_call || adjacent_results)
                      && [yes, no].into_iter().any(|arm| {
                        matches!(arm.as_slice(), [Stmt::Set(to, from)]
                        if matches!((to.as_slice(), from.as_slice()),
                          ([Reg(dst)], [K(_) | Bool(_) | Nil]) if *dst < *r))
                      });
                    let adjacent_table = matches!(stmt, Stmt::Set(to, from)
                      if matches!((to.as_slice(), from.as_slice()),
                        ([Reg(dst)], [Table { fields, .. }]) if *dst == *r + 1 && fields.is_empty()));
                    let returning_guard = (yes.is_empty()
                      && matches!(no.as_slice(), [Stmt::Return { .. }]))
                      || (no.is_empty() && matches!(yes.as_slice(), [Stmt::Return { .. }]));
                    // The later condition or its first call can read the
                    // value assigned by this guard. The call base shows
                    // that the guard's result slot is still reserved.
                    let before_flag_guard = if let Stmt::If(later, left, right) = stmt {
                      let adjacent_call = [left, right].iter().any(|arm| {
                        matches!(arm.first(), Some(Stmt::Call { base, .. }) if *base == *r + 1)
                      });
                      adjacent_call
                        && [yes, no].iter().any(|arm| {
                          let [Stmt::Set(to, from)] = arm.as_slice() else {
                            return false;
                          };
                          match (to.as_slice(), from.as_slice()) {
                            ([Reg(flag)], [Bool(_)])
                              if *flag < *r && later.reads().contains(*flag) =>
                            {
                              true
                            }
                            ([Reg(flag)], [K(_) | Bool(_)])
                              if *flag < *r && !later.reads().contains(*r) =>
                            {
                              [left, right].iter().any(|arm| {
                                matches!(arm.first(),
                                Some(Stmt::Call { base, expression })
                                  if *base == *r + 1 && expression.reads().contains(*flag))
                              })
                            }
                            _ => false,
                          }
                        })
                    } else {
                      false
                    };
                    // A later branch can reserve its temporaries above the
                    // result of the call checked by the returning guard.
                    let before_following_branch = matches!(stmt, Stmt::If(later, left, right)
                    if !later.reads().contains(*r) && [left, right].into_iter().any(|arm| {
                      arm.first().is_some_and(|entry| uses_next_slot(entry)
                        || matches!(entry, Stmt::Call { base, .. } if *base == *r + 1)
                        || matches!(entry, Stmt::Set(to, from) if matches!((to.as_slice(), from.as_slice()),
                          ([Reg(dst)], [Call(..) | Method(..)]) if *dst == *r + 1)))
                    }));
                    // A return can still start above the guard result after
                    // statements that did not allocate over it.
                    let before_later_return = matches!(value, Call(..) | Method(..))
                      && yes
                        .iter()
                        .chain(no)
                        .all(|stmt| uses_only_lower_registers(stmt, *r, cells))
                      && following
                        .iter()
                        .rev()
                        .find(|(stmt, _)| !uses_only_lower_registers(stmt, *r, cells))
                        .is_some_and(|(stmt, _)| {
                          matches!(stmt,
                          Stmt::Return { base: Some(base), values }
                            if *base == *r + 1 && values.len() > 1)
                        });
                    updates_outer_local
                      || before_later_return
                      || matches!(value, Call(..) | Method(..))
                        && (adjacent_table
                          || before_flag_guard
                          || returning_guard
                            && (matches!(stmt, Stmt::Set(to, _) if matches!(to.as_slice(), [Reg(dst)] if *dst == *r + 1))
                              || adjacent_call
                              || uses_next_slot(stmt)
                              || before_following_branch))
                  }
                  // A value read by the store can still reserve a local below
                  // the next call, even though the store is its last use.
                  (Stmt::Set(to, from), following_stmt) => {
                    let receiver_used = matches!(to.as_slice(), [Field(receiver, _)]
                      if matches!(receiver.as_ref(), Reg(src) if src == r));
                    let receiver_before_loop = try_register_lifetimes
                      && receiver_used
                      && following_stmt.is_some_and(|(stmt, _)| {
                        matches!(stmt, Stmt::For(..) | Stmt::Each(..)) && uses_next_slot(stmt)
                      });
                    // The next statement can allocate above the table
                    // even when the field store is the table's last read.
                    let table_still_allocated = matches!(value, Table { base, .. } if base == r)
                      && following_stmt.is_some_and(|(stmt, _)| {
                        uses_next_slot(stmt)
                          || matches!(stmt, Stmt::Call { base, .. } if *base == *r + 1)
                          || stmt.local_initializer().is_some_and(|slots| {
                            slots.contains(*r + 1) && slots & Live::below(*r + 1) == Live::EMPTY
                          })
                      });
                    (following_call_at(following, *r + 1)
                      || following_open_call_at(following, *r + 1)
                      || receiver_before_loop)
                      && (matches!(value, Call(..) | Method(..) | Field(..) | Global(_) | Up(_))
                        || try_register_lifetimes && matches!(value, Binary("and" | "or", ..)))
                      && (matches!((to.as_slice(), from.as_slice()),
                        ([Up(_) | Global(_) | Field(..)], [Reg(src)]) if src == r)
                        || receiver_used)
                      || receiver_used
                        && (table_still_allocated
                          || matches!(value, Up(_))
                            && field_store_before_guarded_call(following, *r))
                  }
                  _ => false,
                };
              // Field stores can precede a call without declaring a local.
              // Use the original call base to keep the guard's slot reserved.
              let before_branch_call = keep_unused_initializers
                && guard_local
                && matches!(&*next, Stmt::If(test, yes, no) if test.reads().contains(*r)
                && [yes, no].into_iter().any(|arm| {
                  let first = arm.iter().find(|stmt| !matches!(stmt, Stmt::Set(to, _)
                    if to.iter().all(|target| matches!(target, Field(..)))
                      && !stmt.free_registers().contains(*r)));
                  matches!(first, Some(Stmt::Call { base, .. }) if *base == *r + 1)
                }));
              let before_branch_allocation = try_register_lifetimes
                && (guard_local || matches!(value, Binary("and" | "or", ..)))
                && matches!(&*next, Stmt::If(test, yes, no) if choice_tests_register(test, *r)
                && [yes, no].into_iter().any(|arm| {
                  branch_allocates_at(arm, *r + 1, cells)
                }));
              // A comparison or scalar update can be the last use of a
              // calculated local. Its slot is still occupied when a later
              // call starts immediately above it.
              let before_arithmetic_use = try_register_lifetimes
                && matches!(value, Binary("+" | "-" | "*" | "/" | "%" | "^", ..))
                && match &*next {
                  Stmt::If(test, ..) => choice_tests_register(test, *r),
                  Stmt::Set(to, from) => matches!((to.as_slice(), from.as_slice()),
                    ([Reg(dst)], [value]) if *dst < *r && value.reads().contains(*r)),
                  _ => false,
                }
                && uses_only_lower_registers(next, *r + 1, cells)
                && following
                  .iter()
                  .rposition(|(stmt, _)| !uses_only_lower_registers(stmt, *r + 1, cells))
                  .is_some_and(|index| {
                    following_call_at(&following[..=index], *r + 1)
                      || matches!(&following[index].0, Stmt::Set(to, from)
                        if matches!((to.as_slice(), from.as_slice()),
                          ([Reg(dst)], [Call(_, _, base) | Method(_, _, _, base)])
                            if *dst < *r && *base == *r + 1))
                  });
              // A callback receiver can still reserve a local below the
              // next call, even when the callback store is its last use.
              let before_callback_setup = keep_unused_initializers
                && matches!(value, Call(..) | Method(..))
                && matches!(&*next, Stmt::Set(to, from)
                  if matches!((to.as_slice(), from.as_slice()),
                    ([Field(receiver, key)], [Closure { base, .. }])
                      if matches!(&**receiver, Reg(dst) if dst == r)
                        && matches!(&**key, K(_)) && *base == *r + 1))
                && following_call_at(following, *r + 1);
              // A table allocated one slot above this copy can read a
              // separate local that records the original value.
              let before_constructor = keep_unused_initializers
                && matches!(value, RetainedLocal(source) if *source < *r)
                && matches!(&*next, Stmt::Set(_, values)
                  if matches!(values.as_slice(), [table @ Table { base, .. }]
                    if *base == *r + 1 && table.reads().contains(*r)));
              // The choice is written one slot above its controlling operand.
              // Keep that operand reserved while the choice is evaluated.
              let before_choice = keep_unused_initializers
                && (matches!(
                  value,
                  Call(..)
                    | Method(..)
                    | Field(..)
                    | Global(_)
                    | Up(_)
                    | Reg(_)
                    | RetainedLocal(_)
                    | Binary("and" | "or", ..)
                ) || value.is_boolean())
                && matches!(&*next, Stmt::Set(to, from)
                  if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [choice @ Binary("and" | "or", ..)])
                    if *dst == *r + 1 && choice_tests_register(choice, *r)));
              // The fallback can read the previous value of the destination.
              let before_call_choice_reassignment = keep_unused_initializers
                && matches!(value, K(_) | Bool(_) | Nil)
                && matches!(&*next, Stmt::Set(to, from)
                  if matches!((to.as_slice(), from.as_slice()),
                    ([Reg(dst)], [Binary("or" | "and", left, right, _)])
                      if dst == r && matches!(&**left, Call(..) | Method(..))
                        && matches!(&**right, Reg(fallback) if fallback == r)));
              // A direct return can read a local updated by a choice, or a
              // separate result compiled above its prepared operand.
              let before_choice_return = matches!(&*next, Stmt::Return { base: Some(base), values }
                  if *base == *r && matches!(values.as_slice(), [Reg(dst)] if dst == r))
                && match value {
                  Binary("and" | "or", _, fallback, _) if matches!(fallback.as_ref(), RetainedLocal(dst) if dst == r) => {
                    true
                  }
                  Binary("and" | "or", ..) if keep_unused_initializers => {
                    matches!(remaining.last(), Some(Stmt::Set(to, _))
                      if matches!(to.as_slice(), [Reg(prior)] if *prior + 1 == *r && value.reads().contains(*prior)))
                  }
                  _ => false,
                };
              if !assigns_call_result
                && !returned_early
                && !returns_reassigned_local
                && !overwrites_call_result
                && !before_choice
                && !before_call_choice_reassignment
                && !before_choice_return
                && !before_constructor
                && !before_stored_guard
                && !before_rk_operand
                && !before_branch_slot
                && !before_following_slot
                && !before_branch_call
                && !before_branch_allocation
                && !before_arithmetic_use
                && !before_callback_setup
                && through(next, *after, on_break) & bit(*r) == Live::EMPTY
                && (store_field_function(next, *r, value, cells)
                  || substitute_with_cells(next, *r, value, pins, cells))
              {
                live = live_in(next, *after, on_break) | pins;
                changed = true;
                continue;
              }
            }
          }
        }
      }
      let after = live;
      live = live_in(&s, after, on_break) | pins;
      rev.push((s, after));
      recovered_call_base = call_base;
    }
    body.extend(rev.into_iter().rev().map(|(s, _)| s));
    if !changed {
      // Give staged constructors a chance to preserve where each list
      // operand was evaluated before folding literals into a later flush.
      if list_literals(body, pins) {
        continue;
      }
      // Keep the next call's original slots available to earlier assignments
      // until the main pass has finished. At block end, field ordering can
      // recover a final snapshot without reserving slots for later statements.
      let (end, live) = match body.last() {
        Some(ret @ Stmt::Return { values, .. }) if values.is_empty() => {
          (body.len() - 1, live_in(ret, exit, on_break))
        }
        _ => (body.len(), exit),
      };
      if let Some((start, assignment, _)) =
        staged_field_assignment(&body[..end], &[], live | pins, settings, None, true)
      {
        body.splice(start..end, [assignment]);
      }
      break;
    }
  }
}

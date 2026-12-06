//! Backwards register liveness and local expression propagation. An effectful
//! expression can move into its immediate consumer only in VM evaluation order.
mod assignments;
mod constructors;
mod scopes;

pub(super) use assignments::{
  assignment_constants_in_order, parallel_assignment, retained_staged_stores,
};
use assignments::{
  assignment_setup_start, copied_results, is_staged_result, single_store, staged_assignment,
  staged_field_assignment, staged_indexed_assignment, staged_local_field_pair,
  staged_nonlocal_assignment, store_field_function,
};
pub(super) use constructors::constructor_frame;
use constructors::{constructors, list_literals, staged_constructor};
pub(super) use scopes::{
  count_scoped_nil, recover_close_scopes, restore_literal_initializers, scope_initializers,
  scope_terminal_captures, ScopeReservations,
};

use crate::func::Constant;
use crate::ir::{
  binary, boolean, invert_guard, negate, Capture, Expr, LocalScopeEnd, Stmt, UnaryOp,
};
use crate::registers::{range, slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use std::borrow::Cow;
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

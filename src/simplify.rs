//! Backwards register liveness and local expression propagation. An effectful
//! expression can move into its immediate consumer only in VM evaluation order.
mod assignments;
mod binding_layout;
mod bindings;
mod children;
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
use bindings::{BindingChange, BindingWindow};
use children::simplify_children;
pub(super) use constructors::constructor_frame;
use constructors::{constructors, list_literals, staged_constructor};
pub(super) use scopes::{
  count_scoped_nil, recover_close_scopes, restore_literal_initializers, scope_initializers,
  scope_terminal_captures, ScopeReservations,
};

use crate::func::Constant;
use crate::ir::{binary, boolean, invert_guard, negate, Capture, Expr, Stmt, UnaryOp};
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
  simplify_children(body, exit, on_break, pins, settings, suffix);
  rewrite_block(body, exit, on_break, pins, settings);
}

fn rewrite_block(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
) {
  let Simplification {
    cells, constants, ..
  } = *settings;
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
      let binding = BindingWindow {
        prefix: &remaining,
        live,
        on_break,
        pins,
        settings,
      };
      match binding.rewrite(&mut s, &mut rev) {
        BindingChange::Unchanged => {}
        BindingChange::Trimmed(updated) => {
          live = updated;
          changed = true;
        }
        BindingChange::Remove(updated) => {
          live = updated;
          changed = true;
          continue;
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

//! Lift Lua 5.1 instructions into expressions, statements and single-entry regions.
//! Registers remain explicit until the value/liveness pass can eliminate them.
pub(crate) mod compare;
pub(crate) mod flow;
mod guards;
mod names;
mod nodes;
mod prototype;
mod region;
mod repeat;
mod values;

pub(crate) use crate::bytecode::Capture;
pub(crate) use guards::invert_guard;
pub(super) use nodes::bindings_reach_repeat_test;
use nodes::retained_repeat_test_base;
pub(crate) use nodes::{
  CloseKind, ConditionalScope, Expr, IterationCaptures, LocalScopeEnd, Node, Stmt, UnaryOp,
};
use prototype::entry_method_setup;
pub(crate) use prototype::LiftAlternatives;

use crate::bytecode::{fields, jump_target, InstructionGraph};
use crate::func::{Constant, Function};
use crate::registers::{range, slot, Registers};
use crate::source::OptimizationLevel;
use crate::structure::RepeatRegion;
use std::collections::HashSet;

pub(super) fn closed_slots(stmt: &Stmt) -> Registers {
  explicit_closes(stmt, false)
}

pub(super) fn explicit_closes(stmt: &Stmt, allow_loop_breaks: bool) -> Registers {
  let block = |b: &[Stmt], allow_loop_breaks| {
    b.iter().fold(Registers::EMPTY, |m, s| {
      m | explicit_closes(s, allow_loop_breaks)
    })
  };
  match stmt {
    Stmt::Close {
      slots,
      kind: CloseKind::Break(implicit),
      ..
    } if allow_loop_breaks => *slots & !*implicit,
    Stmt::Close { slots, .. } => *slots,
    Stmt::Locals(slots, b, ..) => block(b, allow_loop_breaks) & !*slots,
    Stmt::If(_, a, b) => block(a, allow_loop_breaks) | block(b, allow_loop_breaks),
    Stmt::ElseIf(arms, tail) => arms
      .iter()
      .fold(block(tail, allow_loop_breaks), |m, (_, b)| {
        m | block(b, allow_loop_breaks)
      }),
    Stmt::While(a, _, b, ..) => block(a, false) | block(b, false),
    Stmt::For(_, _, b, _) | Stmt::Each(_, _, _, b, _) | Stmt::Repeat(b, _, ..) => block(b, false),
    _ => Registers::EMPTY,
  }
}

use Expr::{Reg, K};
fn rk(x: usize) -> Expr {
  if x < 256 {
    Reg(x)
  } else {
    K(x - 256)
  }
}
fn retain_local_operand(operand: usize, dest: usize) -> Expr {
  if operand < dest {
    Expr::RetainedLocal(operand)
  } else {
    rk(operand)
  }
}
fn regs(start: usize, n: usize) -> Vec<Expr> {
  (start..start + n).map(Reg).collect()
}
pub(crate) fn binary(op: &'static str, a: Expr, b: Expr) -> Expr {
  Expr::Binary(op, Box::new(a), Box::new(b), None)
}
pub(crate) fn negate(e: Expr) -> Expr {
  match e {
    Expr::Unary(UnaryOp::Not, x) => *x,
    Expr::Binary("==", a, b, _) => Expr::Binary("~=", a, b, None),
    Expr::Binary("~=", a, b, _) => Expr::Binary("==", a, b, None),
    e => Expr::Unary(UnaryOp::Not, Box::new(e)),
  }
}
pub(super) fn boolean(e: Expr) -> Expr {
  if e.is_boolean() {
    e
  } else {
    Expr::Unary(
      UnaryOp::Not,
      Box::new(Expr::Unary(UnaryOp::Not, Box::new(e))),
    )
  }
}
// A backwards branch can wrap statements already lifted in the outer loop.
pub(super) fn has_free_break(body: &[Stmt]) -> bool {
  body.iter().any(|stmt| match stmt {
    Stmt::Break => true,
    Stmt::If(_, yes, no) => has_free_break(yes) || has_free_break(no),
    Stmt::ElseIf(arms, tail) => has_free_break(tail) || arms.iter().any(|(_, b)| has_free_break(b)),
    Stmt::Locals(_, b, ..) => has_free_break(b),
    _ => false,
  })
}

// A close at the end of a break arm can be implicit in the enclosing loop.
// Breaks in nested loops do not exit this iteration's scope.
fn loop_break_closes<'a>(
  body: &'a mut [Stmt],
  exits: &mut Vec<(usize, &'a mut Registers, &'a mut CloseKind)>,
  approaching: &impl Fn(usize) -> Registers,
) -> Registers {
  let body = match body {
    [prefix @ .., Stmt::Close {
      slots, pc, kind, ..
    }, Stmt::Break] => {
      exits.push((*pc, slots, kind));
      prefix
    }
    _ => body,
  };
  body.iter_mut().fold(Registers::EMPTY, |closed, stmt| {
    closed
      | match stmt {
        Stmt::If(_, yes, no) => {
          loop_break_closes(yes, exits, approaching) | loop_break_closes(no, exits, approaching)
        }
        Stmt::ElseIf(arms, tail) => arms
          .iter_mut()
          .fold(loop_break_closes(tail, exits, approaching), |m, (_, b)| {
            m | loop_break_closes(b, exits, approaching)
          }),
        Stmt::Close {
          slots, pc, kind, ..
        } => {
          record_scope_close(slots, kind, approaching(*pc));
          *slots
        }
        _ => closed_slots(stmt),
      }
  })
}

fn record_scope_close(slots: &mut Registers, kind: &mut CloseKind, open: Registers) {
  let physical = *slots & open;
  if physical == Registers::EMPTY {
    *kind = CloseKind::Scope(*slots);
  }
  *slots = physical;
}

fn loop_close_base(body: &[Stmt]) -> Option<usize> {
  body
    .iter()
    .filter_map(|stmt| match stmt {
      Stmt::Close { base, .. } => Some(*base),
      Stmt::If(_, yes, no) => loop_close_base(yes)
        .into_iter()
        .chain(loop_close_base(no))
        .min(),
      Stmt::ElseIf(arms, tail) => arms
        .iter()
        .filter_map(|(_, arm)| loop_close_base(arm))
        .chain(loop_close_base(tail))
        .min(),
      Stmt::Locals(_, body, ..) => loop_close_base(body),
      _ => None,
    })
    .min()
}

// A loop with several back edges can still have one entry condition.
// Peel its first break guard, keeping any receiver or call setup inside
// the loop so it runs again on every iteration.
fn while_loop(mut body: Vec<Stmt>, scope: Option<ConditionalScope>, has_entry_break: bool) -> Stmt {
  fn break_guard(stmt: &Stmt) -> Option<Expr> {
    let Stmt::If(test, yes, no) = stmt else {
      return None;
    };
    let (test, arm) = match (&yes[..], &no[..]) {
      ([inner], []) => (test.clone(), inner),
      ([], [inner]) => (negate(test.clone()), inner),
      _ => return None,
    };
    if matches!(arm, Stmt::Break) {
      Some(test)
    } else {
      Some(binary("and", test, break_guard(arm)?))
    }
  }
  if let Some(i) = body
    .iter()
    .position(|stmt| !matches!(stmt, Stmt::Set(..) | Stmt::Call { .. }))
    .filter(|_| !has_entry_break)
  {
    if let Some(guard) = break_guard(&body[i]) {
      let rest = &body[i + 1..];
      let captures_a_binding = scope.as_ref().is_some_and(|scope| {
        let private = crate::simplify::captures(rest)
          & crate::simplify::before(rest, Registers::EMPTY, Registers::EMPTY)
          & !(Registers::below(scope.first_local) | scope.captures.carried);
        body[..i].iter().any(|stmt| {
          matches!(stmt, Stmt::Set(to, _) if to.iter().any(|value|
            matches!(value, Reg(reg) if private.contains(*reg))))
        })
      });
      // An early break may follow the initializer of a local that spans
      // the rest of the body. Keep that initializer in the loop's scope.
      if !captures_a_binding {
        let rest = body.split_off(i + 1);
        body.pop();
        return Stmt::While(body, guards::invert_guard(guard), rest, scope);
      }
    }
  }
  Stmt::While(Vec::new(), Expr::Bool(true), body, scope)
}
struct FirstReferences {
  constants: Vec<usize>,
  upvalues: Vec<usize>,
}

struct Lift<'a> {
  f: &'a Function,
  graph: InstructionGraph<'a>,
  optimization: OptimizationLevel,
  all_captures: Registers,
  open_at: std::cell::OnceCell<Vec<Registers>>,
  loop_headers: std::cell::OnceCell<std::collections::BTreeMap<usize, usize>>,
  repeat_regions: std::collections::BTreeMap<usize, RepeatRegion>,
  next_control: std::cell::OnceCell<Vec<usize>>,
  live_before: std::cell::OnceCell<Vec<Registers>>,
  first_references: std::cell::OnceCell<FirstReferences>,
  assignment_nils: HashSet<usize>,
  entry_assignment_base: Option<usize>,
  graph_budget: Option<usize>,
}
impl<'a> Lift<'a> {
  fn new(f: &'a Function, optimization: OptimizationLevel) -> Self {
    let graph = InstructionGraph::new(f);
    Self {
      f,
      all_captures: graph.captures_in(0..f.code.len()),
      graph,
      optimization,
      open_at: std::cell::OnceCell::new(),
      loop_headers: std::cell::OnceCell::new(),
      repeat_regions: std::collections::BTreeMap::new(),
      next_control: std::cell::OnceCell::new(),
      live_before: std::cell::OnceCell::new(),
      first_references: std::cell::OnceCell::new(),
      assignment_nils: HashSet::new(),
      entry_assignment_base: None,
      graph_budget: None,
    }
  }
  fn ins(&self, pc: usize) -> Option<(usize, usize, usize, usize, usize)> {
    Some(fields(*self.f.code.get(pc)?))
  }
  fn first_constant_references(&self) -> &[usize] {
    &self.first_references().constants
  }
  fn first_references(&self) -> &FirstReferences {
    self.first_references.get_or_init(|| {
      let mut constants = vec![usize::MAX; self.f.constants.len()];
      let mut upvalues = vec![usize::MAX; usize::from(self.f.signature[0])];
      let mut code = self.f.code.iter().copied().enumerate();
      while let Some((pc, word)) = code.next() {
        let (op, _, b, c, bx) = fields(word);
        let mut mark = |index: usize| {
          if let Some(first) = constants.get_mut(index) {
            *first = (*first).min(pc);
          }
        };
        match op {
          1 | 5 | 7 => mark(bx),
          4 | 8 => {
            // GETUPVAL after a CLOSURE can be the first reference too.
            if let Some(first) = upvalues.get_mut(b) {
              *first = (*first).min(pc);
            }
          }
          6 | 11 if c >= 256 => mark(c - 256),
          9 | 12..=17 | 23..=25 => {
            if b >= 256 {
              mark(b - 256);
            }
            if c >= 256 {
              mark(c - 256);
            }
          }
          34 if c == 0 => {
            code.next(); // An extended SETLIST block number is data.
          }
          _ => {}
        }
      }
      FirstReferences {
        constants,
        upvalues,
      }
    })
  }
  fn retain_call_before_global_store(&self, pc: usize, slot: usize, target: usize) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip {
      return false;
    }
    if self.call_constant_before_store(pc, slot, target) {
      return true;
    }
    if pc < 2 || !matches!(self.ins(pc - 1), Some((28, a, 2, 2, _)) if a == slot) {
      return false;
    }
    let reference = match self.ins(pc - 2) {
      Some((5, argument_slot, _, _, argument)) if argument_slot == slot + 1 => {
        Some((argument, pc - 2))
      }
      Some((0, argument_slot, _, _, _)) if argument_slot == slot + 1 && pc >= 3 => {
        match self.ins(pc - 3) {
          Some((5, callee_slot, _, _, callee)) if callee_slot == slot => Some((callee, pc - 3)),
          _ => None,
        }
      }
      _ => None,
    };
    let Some((constant, reference_pc)) = reference else {
      return false;
    };
    // A direct assignment interns its global target before parsing the call.
    // Keep the result in a local when these first references show the reverse order.
    let first = self.first_constant_references();
    constant < target
      && first.get(constant) == Some(&reference_pc)
      && first.get(target) == Some(&pc)
  }
  fn assigned_call_result_before_store(&self, pc: usize) -> Option<usize> {
    // The call fills a temporary, then a MOVE updates the binding that
    // supplies an operand to the store.
    if self.optimization != OptimizationLevel::Roundtrip || pc < 2 {
      return None;
    }
    let (28, base, _, 2, _) = self.ins(pc - 2)? else {
      return None;
    };
    let (0, dst, src, ..) = self.ins(pc - 1)? else {
      return None;
    };
    (base == src && dst < src).then_some(dst)
  }
  fn retains_assigned_field_receiver(&self, pc: usize, table: usize, result: usize) -> bool {
    // The first call assigns its result to an existing local. The next
    // call reuses the temporary for the field value.
    table < result
      && result < 256
      && pc >= 4
      && matches!(self.ins(pc - 4), Some((28, slot, _, 2, _)) if slot == result)
      && matches!(self.ins(pc - 3), Some((0, dst, src, ..)) if dst == table && src == result)
      && matches!(self.ins(pc - 2), Some((4 | 5, slot, ..)) if slot == result)
      && matches!(self.ins(pc - 1), Some((28, slot, 1, 2, _)) if slot == result)
  }

  fn retains_constructor_receiver(
    &self,
    body: &[Stmt],
    table: usize,
    pc: usize,
    end: usize,
  ) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip
      || !self
        .prepared_value_base(pc + 1, end)
        .is_some_and(|base| base > table)
      || self.captured_at(pc).contains(table)
    {
      return false;
    }

    let mut records = 0;
    for statement in body.iter().rev().take(64) {
      match statement {
        Stmt::Set(targets, values) => {
          if targets
            .iter()
            .any(|target| matches!(target, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table))
          {
            // NEWTABLE encodes an upper bound on the record count. A store
            // beyond that count must follow the initializer, even for a mixed
            // constructor whose list fields are flushed separately.
            return matches!(
              (targets.as_slice(), values.as_slice()),
              ([Expr::Reg(slot)], [Expr::Table { base, remaining_records, .. }])
                if *slot == table && *base == table && records >= *remaining_records
            );
          }
          if matches!(targets.as_slice(), [Expr::Field(receiver, _)]
            if matches!(&**receiver, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table))
          {
            records += 1;
          }
        }
        Stmt::List(..) => {}
        Stmt::Call { base, .. } if *base > table => {}
        _ => break,
      }
    }
    false
  }

  fn retain_call_before_direct_field_store(
    &self,
    pc: usize,
    table: usize,
    key: usize,
    result: usize,
  ) -> bool {
    self.optimization == OptimizationLevel::Roundtrip
      && key >= 256
      && result > table
      && result < 256
      && self.call_constant_before_store(pc, result, key - 256)
  }

  fn retain_field_read_before_next_store(&self, pc: usize, table: usize, result: usize) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip || !(table < result && result < 255) {
      return false;
    }
    // The next field read allocates above this store's value. Inlining the
    // first read would free its slot and shift the second read down.
    pc.checked_sub(1).is_some_and(|read| {
      matches!(self.ins(read), Some((6, dst, receiver, key, _))
        if dst == result && receiver < result && key >= 256)
    }) && matches!(self.ins(pc + 1), Some((6, dst, receiver, key, _))
      if dst == result + 1 && receiver < result && key >= 256)
      && matches!(self.ins(pc + 2), Some((9, dst, key, value, _))
        if dst < result && key >= 256 && value == result + 1)
  }

  fn call_constant_before_store(&self, pc: usize, result: usize, target: usize) -> bool {
    if pc < 2 {
      return false;
    }
    let Some((28, function, count @ 1.., 2, _)) = self.ins(pc - 1) else {
      return false;
    };
    if function != result {
      return false;
    }
    // Inline assignments intern the destination before parsing the call.
    // Earlier first references in the call setup distinguish a saved result.
    let references = self.first_constant_references();
    if references.get(target) != Some(&pc) {
      return false;
    }
    let before_target =
      |constant, reference| constant < target && references.get(constant) == Some(&reference);
    let mut setup = pc - 2;
    let mut remaining_arguments = count - 1;
    let mut earlier_argument = false;
    // Walk back through the fixed arguments. SELF prepares the receiver
    // together with the callee, leaving one argument to account for.
    while remaining_arguments > 0 {
      let Some((op, destination, source, c, bx)) = self.ins(setup) else {
        return false;
      };
      if destination != result + remaining_arguments {
        break;
      }
      match op {
        0 if source < result => {}
        1 | 5 => earlier_argument |= before_target(bx, setup),
        2 if source <= 1 && c == 0 => {}
        4 => {}
        6 if source < result && c >= 256 => earlier_argument |= before_target(c - 256, setup),
        6 if source == destination && c >= 256 => {
          earlier_argument |= before_target(c - 256, setup);
          let Some(receiver) = setup.checked_sub(1) else {
            return false;
          };
          match self.ins(receiver) {
            Some((5, dst, _, _, global)) if dst == destination => {
              earlier_argument |= before_target(global, receiver);
            }
            Some((4, dst, ..)) if dst == destination => {}
            _ => return false,
          }
          setup = receiver;
        }
        _ => break,
      }
      let Some(previous) = setup.checked_sub(1) else {
        return false;
      };
      setup = previous;
      remaining_arguments -= 1;
    }
    match (remaining_arguments, self.ins(setup)) {
      (0, Some((0, function, source, ..))) if function == result && source < result => {
        earlier_argument
      }
      (0, Some((4, function, ..))) if function == result => earlier_argument,
      (0, Some((5, function, _, _, callee))) if function == result => {
        earlier_argument || before_target(callee, setup)
      }
      (0, Some((6, function, receiver, member, _)))
      | (1, Some((11, function, receiver, member, _)))
        if function == result && receiver < result && member >= 256 =>
      {
        earlier_argument || before_target(member - 256, setup)
      }
      (0, Some((6, function, receiver, member, _)))
        if function == result && receiver == result && member >= 256 =>
      {
        // A global or captured table can be loaded into the callee's own slot.
        let Some(load) = setup.checked_sub(1) else {
          return false;
        };
        let earlier_receiver = match self.ins(load) {
          Some((5, dst, _, _, global)) if dst == result => before_target(global, load),
          Some((4, dst, ..)) if dst == result => false,
          _ => return false,
        };
        earlier_receiver || before_target(member - 256, setup) || earlier_argument
      }
      _ => false,
    }
  }
  fn retains_key_before_next_store(
    &self,
    pc: usize,
    table: usize,
    key: usize,
    value: usize,
  ) -> bool {
    // The second store still uses the slot above the first key after the
    // first assignment has completed. Keep that key's slot reserved.
    if self.optimization != OptimizationLevel::Roundtrip
      || key >= 256
      || key <= table
      || value != key + 1
      || pc < 2
      || !matches!(self.ins(pc - 2), Some((28, a, _, 2, _)) if a == key)
      || !matches!(self.ins(pc - 1), Some((6, a, _, _, _)) if a == value)
      || !matches!(self.ins(pc + 1), Some((5, a, _, _, _)) if a == value)
      || !matches!(self.ins(pc + 2), Some((6, a, b, _, _)) if a == value && b == value)
    {
      return false;
    }
    if matches!(self.ins(pc + 3), Some((9, a, b, _, _)) if a == table && b == value) {
      return true;
    }

    // A short-circuit value can keep the computed key live until either
    // operand has supplied the value for the second store.
    let result = value + 1;
    let supplies_result = |at| {
      self
        .f
        .code
        .get(at)
        .is_some_and(|&word| fields(word).1 == result && values::value_instruction(word))
    };
    supplies_result(pc + 3)
      && matches!(self.ins(pc + 4), Some((26, tested, _, _, _)) if tested == result)
      && matches!(self.ins(pc + 5), Some((22, ..)))
      && self.target(pc + 5) == Some(pc + 7)
      && supplies_result(pc + 6)
      && matches!(self.ins(pc + 7), Some((9, a, b, c, _)) if a == table && b == value && c == result)
  }
  fn target(&self, pc: usize) -> Option<usize> {
    jump_target(&self.f.code, pc)
  }
  fn assignment_reuse_base(
    &self,
    pc: usize,
    end: usize,
    include_field_receiver: bool,
  ) -> Option<usize> {
    let (op, base, _, skip, _) = self.ins(pc)?;
    match op {
      10 | 11 => Some(base),
      1..=3 if op != 2 || skip == 0 => {
        // A following return can consume a single literal from this slot.
        matches!(self.ins(pc + 1), Some((30, returned, 2, ..)) if returned == base).then_some(base)
      }
      0 | 4..=6 => {
        // A load can also assign to a local directly. Look for a consumer
        // that uses the loaded slot as the base of its operand frame.
        for at in pc + 1..end {
          match self.ins(at)? {
            (28 | 29, callee, ..) if callee == base => return Some(base),
            (30, returned, count, ..) if returned == base && count > 2 => return Some(base),
            (9, receiver, ..) if receiver == base => {
              // The receiver's slot is temporary if the expression after
              // this store starts its own operand frame at the same base.
              return (include_field_receiver
                || self.prepared_value_base(at + 1, end) == Some(base))
              .then_some(base);
            }
            (6 | 11, dst, receiver, ..) if dst == base && receiver == base => {}
            (0 | 1 | 3..=6 | 10..=21 | 28, dst, ..) if dst > base => {}
            (2, dst, _, 0, _) if dst > base => {}
            (9, table, ..) | (34, table, _, 1.., _) if table > base => {}
            _ => break,
          }
        }
        None
      }
      _ => None,
    }
  }
  fn guarded_assignment_reuse_base(&self, pc: usize, end: usize) -> Option<usize> {
    let (op, tested, left, right, _) = self.ins(pc)?;
    if !matches!(op, 23..=26) || self.ins(pc + 1)?.0 != 22 {
      return None;
    }
    let start = pc + 2;
    let stop = end.min(self.target(pc + 1)?);
    if start >= stop {
      return None;
    }
    // A guard over existing operands leaves the assignment's frame free
    // for the first assignment or call in its fallthrough block.
    let base = self
      .assignment_reuse_base(start, stop, false)
      .or_else(|| self.prepared_assignment_base(start, stop))?;
    let existing = |operand| operand < base || operand >= 256;
    (if op == 26 {
      tested < base
    } else {
      existing(left) && existing(right)
    })
    .then_some(base)
  }
  fn assignment_successor(&self, mut next: usize, end: usize) -> (usize, Registers, bool) {
    let mut reads = Registers::EMPTY;
    let mut constant_stores = true;
    let limit = end.min(next + 32);
    // These stores can run between two operand frames without allocating.
    // Remember their operands to rule out reuse across a live temporary.
    while next < limit {
      match self.ins(next) {
        Some((7 | 8, value, ..)) => {
          reads |= slot(value);
          constant_stores = false;
        }
        Some((9, table, key, value, _)) => {
          reads |= slot(table) | slot(key) | slot(value);
          constant_stores &= value >= 256;
        }
        _ => break,
      }
      next += 1;
    }
    (next, reads, constant_stores)
  }
  fn nil_store_reuses_top_slot(&self, pc: usize, end: usize, last: usize) -> bool {
    let following = pc + 2;
    (following < end)
      && matches!(self.ins(pc + 1), Some((7 | 8, source, ..)) if source == last)
      && self.assignment_reuse_base(following, end, false) == Some(last)
      && !self.captured_at(pc).contains(last)
      && !self.live_at(following).contains(last)
      && !self.has_external_entry(pc, following + 1)
  }
  fn terminal_assignment_base(&self, pc: usize, next: usize, end: usize) -> Option<usize> {
    let base = match self.ins(pc)? {
      (0, dst, source, ..) if dst < source => source,
      (9, _, _, source, _) if source < 256 => source,
      (7 | 8, source, ..) => source,
      _ => return None,
    };
    let existing = |operand| operand < base || operand >= 256;
    if next == end {
      return Some(base);
    }
    match self.ins(next)? {
      (30, _, 1, ..) => Some(base),
      (30, returned, 2, ..) if returned < base => Some(base),
      // An edge leaving a block may consume no temporary registers. The
      // staged source of the final store supplies a candidate in this case.
      (22, ..) if self.target(next)? >= end => Some(base),
      (23..=25, _, left, right, _) if existing(left) && existing(right) => Some(base),
      (26, tested, ..) if tested < base => Some(base),
      (31 | 33 | 35, ..) => Some(base),
      (1 | 3, dst, ..) if dst == base => Some(base),
      _ => None,
    }
  }
  fn reversed_assignment_names(&self, start: usize, end: usize) -> bool {
    // The parser visits the targets from left to right, interning names
    // and numbering upvalues before the compiler emits the reversed stores.
    let references = self.first_references();
    let mut constant = None;
    let mut upvalue = None;
    for pc in start..end {
      let (index, first, previous) = match self.ins(pc) {
        Some((7, _, _, _, name)) => (name, &references.constants, &mut constant),
        Some((9, _, key @ 256.., _, _)) => (key - 256, &references.constants, &mut constant),
        Some((8, _, index, _, _)) => (index, &references.upvalues, &mut upvalue),
        _ => continue,
      };
      if first.get(index) == Some(&pc) {
        if previous.is_some_and(|higher| higher > index) {
          return true;
        }
        *previous = Some(index);
      }
    }
    false
  }
  fn preserve_guard_bindings(
    &self,
    prefix: &mut [Stmt],
    branch: &mut Stmt,
    next: usize,
    end: usize,
  ) {
    let Stmt::If(test, yes, no) = branch else {
      return;
    };
    if next >= end {
      return;
    }
    let allocation = self.assignment_reuse_base(next, end, false).or_else(|| {
      // A following simple guard can return or call on its fallthrough.
      // Its test does not release any of the active locals.
      let (op, ..) = self.ins(next)?;
      (matches!(op, 23..=26) && next + 2 < end && self.ins(next + 1)?.0 == 22)
        .then(|| self.assignment_reuse_base(next + 2, end, false))
        .flatten()
    });
    let Some(allocation) = allocation else {
      return;
    };
    // Consecutive initializers below the join's temporary base can
    // belong to the enclosing block even if both arms overwrite them.
    let mut first = allocation;
    let mut prefix_start = prefix.len();
    for (index, stmt) in prefix.iter().enumerate().rev() {
      let Stmt::Set(targets, values) = stmt else {
        break;
      };
      let Some(start) = first
        .checked_sub(targets.len())
        .filter(|_| !targets.is_empty())
      else {
        break;
      };
      let slots = range(start, first);
      if stmt.local_initializer() != Some(slots)
        // The call can read its callee and arguments from the same
        // slots that its results initialize.
        && !(matches!(values.as_slice(), [Expr::Call(_, _, base) | Expr::Method(_, _, _, base)] if *base == start)
          && targets
            .iter()
            .zip(start..first)
            .all(|(target, reg)| matches!(target, Reg(r) if *r == reg)))
      {
        break;
      }
      first = start;
      prefix_start = index;
    }
    // Value liveness and choice reconstruction already handle slots
    // consumed by the test or by the code after the branch.
    let locals = range(first, allocation) & !test.reads();
    if locals == Registers::EMPTY {
      return;
    }
    let locals = locals & !self.live_at(next);
    if locals == Registers::EMPTY {
      return;
    }
    fn retain_writes(body: &mut [Stmt], locals: Registers) {
      for stmt in body {
        match stmt {
          Stmt::Set(targets, _) => {
            for target in targets {
              if let Reg(reg) = target {
                if locals.contains(*reg) {
                  *target = Expr::RetainedLocal(*reg);
                }
              }
            }
          }
          Stmt::If(_, yes, no) => {
            retain_writes(yes, locals);
            retain_writes(no, locals);
          }
          _ => {}
        }
      }
    }
    retain_writes(yes, locals);
    retain_writes(no, locals);
    for stmt in &mut prefix[prefix_start..] {
      if stmt
        .local_initializer()
        .is_some_and(|slots| slots & !locals == Registers::EMPTY)
      {
        if let Stmt::Set(_, values) = stmt {
          if let [value @ (Expr::Nil | Expr::Bool(_) | Expr::K(_))] = values.as_mut_slice() {
            *value = Expr::RetainedLiteral(Box::new(std::mem::replace(value, Expr::Nil)));
          }
        }
      }
    }
  }
  fn push_statement(&self, body: &mut Vec<Stmt>, mut statement: Stmt, next: usize, end: usize) {
    if self.optimization == OptimizationLevel::Roundtrip {
      self.preserve_guard_bindings(body, &mut statement, next, end);
    }
    body.push(statement);
  }
  fn nil_expression_operands(&self, pc: usize, first: usize, last: usize) -> bool {
    // The false operand of `value or nil` writes into the tested slot.
    if first == last
      && pc >= 2
      && matches!(self.ins(pc - 2), Some((26, test, _, 1, _)) if test == first)
      && matches!(self.ins(pc - 1), Some((22, ..)))
      && self.target(pc - 1) == Some(pc + 1)
    {
      return true;
    }
    // One LOADNIL can supply several argument slots. The argument setup
    // above the range can end in a nested call with open results.
    let mut call = pc + 1;
    while self.ins(call).is_some_and(|(op, dst, _, skip, _)| {
      dst > last && (matches!(op, 0 | 1 | 4..=6 | 11..=21) || op == 2 && skip == 0)
    }) {
      call += 1;
    }
    // A leading nil can share the return range with literals above it.
    if last >= first
      && call > pc + 1
      && matches!(self.ins(call), Some((30, base, count, ..))
        if base == first && count == last - first + call - pc + 1)
      && (pc + 1..call).enumerate().all(|(offset, pc)| {
        matches!(self.ins(pc), Some((1, dst, ..) | (2, dst, 0..=1, 0, _))
          if dst == last + 1 + offset)
      })
    {
      return true;
    }
    let consumer = match self.ins(call) {
      Some((28 | 29, base, b, _, _)) if base < first && last < base + b => Some(call),
      Some((28, base, b, 0, _))
        if base == last + 1
          && b != 0
          && matches!(self.ins(pc + 1), Some((0 | 4 | 5 | 6 | 11, dst, ..)) if dst == base)
          && matches!(self.ins(call + 1), Some((28 | 29, outer, 0, _, _)) if outer < first) =>
      {
        Some(call + 1)
      }
      _ => None,
    };
    let slots = range(first, last + 1);
    if slots & self.captured_at(pc) == Registers::EMPTY
      && consumer.is_some_and(|end| {
        // Fixed call results overwrite argument slots in their range.
        let overwritten = match self.ins(end) {
          Some((28, base, _, count, _)) if count > 1 => range(base, base + count - 1),
          _ => Registers::EMPTY,
        };
        self.dead_from(vec![(end + 1, slots & !overwritten)])
      })
    {
      return true;
    }
    // The first operand of `x, y = nil, table.field[key]` stays in a
    // temporary until the indexed second value has been stored into `y`.
    first == last
      && matches!(
        (self.ins(pc + 1), self.ins(pc + 2), self.ins(pc + 3)),
        (Some((6, scratch, table, key, _)), Some((6, lookup, base, index, _)),
          Some((0, clear, source, ..)))
          if scratch == first + 1 && base == scratch && source == first
            && clear < first && lookup < first && clear != lookup
            && table != first && key != first && index != first
      )
  }
  fn for_body(
    &mut self,
    start: usize,
    latch: usize,
    exit: usize,
    bindings: Registers,
    depth: usize,
  ) -> Option<(Vec<Stmt>, IterationCaptures)> {
    let mut body = self.region(start, latch, depth, Some(exit))?;
    if self.optimization == OptimizationLevel::Roundtrip {
      if let Some(reserved) = self.iteration_reserves_nil(start, latch, bindings) {
        if let Some(Stmt::Set(_, values)) = body
          .first_mut()
          .filter(|stmt| stmt.local_initializer() == Some(reserved))
        {
          if let [value @ Expr::Nil] = values.as_mut_slice() {
            *value = Expr::RetainedLiteral(Box::new(Expr::Nil));
          }
        }
      }
    }
    let (_, base, ..) = self.ins(latch)?;
    let captures = self.iteration_captures(&mut body, start..latch, exit, base, bindings);
    Some((body, captures))
  }
  fn conditional_scope(
    &self,
    body: &mut Vec<Stmt>,
    start: usize,
    latch: usize,
    exit: usize,
  ) -> Option<ConditionalScope> {
    if self.all_captures == Registers::EMPTY {
      return None;
    }
    let base = loop_close_base(body)?;
    let captures = self.iteration_captures(body, start..latch, exit, base, Registers::EMPTY);
    Some(ConditionalScope {
      first_local: base,
      captures,
      closes_after_test: self.closes_after_loop_test(latch, exit),
    })
  }
  fn closes_after_loop_test(&self, latch: usize, exit: usize) -> bool {
    let Some(test) = latch.checked_sub(5) else {
      return false;
    };
    // Lua emits one close for a true until test and another for a false
    // test. The false edge lands on its CLOSE before going around again.
    matches!(
      (self.ins(test), self.ins(latch - 3), self.ins(latch - 1)),
      (Some((23..=26, ..)), Some((35, exit_base, ..)), Some((35, repeat_base, ..)))
        if exit_base == repeat_base
    ) && self.target(test + 1) == Some(latch - 1)
      && self.ins(test + 1).is_some_and(|ins| ins.0 == 22)
      && self.ins(latch - 2).is_some_and(|ins| ins.0 == 22)
      && self.target(latch - 2) == Some(exit)
  }
  fn iteration_captures(
    &self,
    body: &mut Vec<Stmt>,
    region: std::ops::Range<usize>,
    exit: usize,
    base: usize,
    bindings: Registers,
  ) -> IterationCaptures {
    let (start, latch) = (region.start, region.end);
    let mut captures = IterationCaptures {
      lexical: Registers::EMPTY,
      carried: self.captured_at(start),
    };
    if self.all_captures == Registers::EMPTY {
      return captures;
    }
    let targets = if self.graph_budget.is_some() {
      self.exit_targets(exit)
    } else {
      vec![exit]
    };
    if targets.iter().any(|&target| target >= self.f.code.len()) {
      return captures;
    }
    let open = targets.iter().fold(
      captures.carried | self.captured_at(latch),
      |open, &target| open | self.captured_at(target),
    );
    let private = self.all_captures & !(open | self.live_at(exit));
    // A close at the latch may end the visible iterator bindings. Other
    // close instructions can end a body-local scope anywhere in the loop.
    let at_latch = matches!(body.last(), Some(Stmt::Close { pc, .. }) if *pc + 1 == latch);
    let split = body.len() - usize::from(at_latch);
    let (statements, tail) = body.split_at_mut(split);
    let approaching = |pc| self.captured_at(pc);
    let mut native = match tail {
      [Stmt::Close { slots, .. }] => *slots & bindings & private,
      _ => Registers::EMPTY,
    };
    // Lua's breakstat closes at the base of the loop, including its
    // hidden control registers, then jumps to the loop's exit.
    let exits_loop = |pc| {
      self.ins(pc).is_some_and(|i| i.0 == 35 && i.1 == base)
        && self.ins(pc + 1).is_some_and(|i| i.0 == 22)
        && self
          .target(pc + 1)
          .is_some_and(|target| targets.contains(&target))
    };
    for (pc, word) in self.f.code.iter().enumerate().take(latch - 1).skip(start) {
      let (op, a, _, _, _) = fields(*word);
      if op == 35 && !exits_loop(pc) {
        native &= !(self.captured_at(pc) & !Registers::below(a));
      }
    }
    let mut break_closes = Vec::new();
    native &= !loop_break_closes(statements, &mut break_closes, &approaching);
    for (pc, slots, kind) in break_closes {
      if exits_loop(pc) {
        // An earlier arm can make the compiler emit CLOSE even when the
        // captured slot is never open along this particular break path.
        *kind = CloseKind::Break(*slots & private & !bindings);
        *slots &= self.captured_at(pc) & !native;
      } else {
        record_scope_close(slots, kind, approaching(pc));
      }
    }
    if let [stmt @ Stmt::Close { .. }] = tail {
      let Stmt::Close { slots, kind, .. } = stmt else {
        unreachable!();
      };
      *slots &= !native;
      record_scope_close(slots, kind, approaching(latch - 1));
      if stmt.empty_close() {
        body.pop();
      }
    }
    captures.lexical = native;
    captures
  }
  fn else_arms(
    &mut self,
    fallthrough: usize,
    otherwise: usize,
    join: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<(Vec<Stmt>, Vec<Stmt>)> {
    let yes = self.region(fallthrough, otherwise - 1, depth, loop_exit)?;
    let no = if otherwise == join {
      vec![Stmt::Empty]
    } else {
      self.else_region(otherwise, join, depth, loop_exit)?
    };
    Some((yes, no))
  }
  // With more values than targets Lua evaluates the entire expression
  // list in consecutive slots, then stores only the assigned prefix.
  fn retain_discarded_assignment_values(
    &self,
    pc: usize,
    end: usize,
    body: &mut Vec<Stmt>,
    stmt: &mut Stmt,
  ) -> Option<()> {
    let Stmt::Set(to, from) = stmt else {
      return None;
    };
    let ([target @ (Expr::Global(_) | Expr::Up(_) | Expr::Field(..))], [Reg(base)]) =
      (to.as_slice(), from.as_slice())
    else {
      return None;
    };
    let (_, last, ..) = self.ins(pc.checked_sub(1)?)?;
    if last <= *base || target.reads() & !Registers::below(*base) != Registers::EMPTY {
      return None;
    }
    let count = last - *base + 1;
    let first = pc.checked_sub(count)?;
    let previous = body.len().checked_sub(count)?;
    let next = pc + 1;
    if next >= end
      || !matches!(self.ins(next),
        Some((4..=6 | 10 | 11, allocation, ..)) if allocation <= *base
      )
      || (self.live_at(next) | self.captured_at(pc)) & range(*base, last + 1) != Registers::EMPTY
    {
      return None;
    }
    let mut values = Vec::with_capacity(count);
    for (offset, producer) in body[previous..].iter().enumerate() {
      let register = *base + offset;
      let (op, a, b, c, _) = self.ins(first + offset)?;
      if a != register || !(matches!(op, 0 | 1 | 4..=6) || op == 2 && c == 0 || op == 3 && a == b) {
        return None;
      }
      let Stmt::Set(lhs, rhs) = producer else {
        return None;
      };
      let ([Reg(dst)], [value]) = (lhs.as_slice(), rhs.as_slice()) else {
        return None;
      };
      if *dst != register || value.reads() & !Registers::below(*base) != Registers::EMPTY {
        return None;
      }
      values.push(value.clone());
    }
    if self.has_external_entry(first, pc + 1) {
      return None;
    }
    body.truncate(previous);
    *from = values;
    Some(())
  }
  fn skipped_arm_end(
    &self,
    jump: usize,
    end: usize,
    local_target: impl FnOnce(usize) -> usize,
  ) -> Option<usize> {
    let (22, ..) = self.ins(jump)? else {
      return None;
    };
    let target = local_target(self.target(jump)?);
    (jump + 1 < target && target <= end && !self.has_external_entry(jump, target)).then_some(target)
  }

  fn threaded_arm_join(&self, end: usize, loop_exit: Option<usize>) -> Option<usize> {
    let (22, ..) = self.ins(end)? else {
      return None;
    };
    let target = self.target(end)?;
    (target > end
      || loop_exit == Some(end + 1) && self.unconditional_back_edge(end) == Some(target))
    .then_some(target)
  }

  // Lua interns truthy string tests even when the condition emits no code.
  fn folded_string_condition(&self, arm: std::ops::Range<usize>) -> Option<Expr> {
    let references = self.first_constant_references();
    let first = references
      .iter()
      .position(|pc| arm.contains(pc))
      .or_else(|| (arm.end == self.f.code.len()).then_some(references.len()))?;
    let count = (0..first)
      .rev()
      .take_while(|&index| {
        references[index] == usize::MAX && matches!(self.f.constants[index], Constant::String(_))
      })
      .count();
    (first - count..first)
      .map(Expr::K)
      .reduce(|a, b| binary("and", a, b))
  }

  fn folded_string_anchor(&self, arm: std::ops::Range<usize>) -> Option<usize> {
    self
      .first_constant_references()
      .windows(2)
      .zip(&self.f.constants)
      .filter_map(|(pcs, constant)| {
        (pcs[0] == usize::MAX && matches!(constant, Constant::String(_)) && arm.contains(&pcs[1]))
          .then_some(pcs[1])
      })
      .max()
  }

  fn else_region(
    &mut self,
    start: usize,
    join: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<Vec<Stmt>> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return self.region(start, join, depth, loop_exit);
    }
    let (body, next) = self.region_with_end(start, join, depth, loop_exit)?;
    let skips_suffix = self.skipped_arm_end(next, join, |target| target) == Some(join);
    if !skips_suffix && next < join {
      return Some(body);
    }
    let literal = self.folded_string_condition(start..next);
    if skips_suffix {
      // An elseif with an always-true condition still ends with a jump
      // over the subsequent arms, which Lua keeps in the prototype.
      let budget = self.graph_budget;
      if let Some(tail) = self.else_region(next + 1, join, depth + 1, loop_exit) {
        return Some(vec![Stmt::If(
          literal.unwrap_or(Expr::Bool(true)),
          body,
          tail,
        )]);
      }
      self.graph_budget = budget;
    } else if let Some(literal) = literal {
      return Some(vec![Stmt::If(literal, body, Vec::new())]);
    }
    Some(body)
  }
  fn region(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<Vec<Stmt>> {
    let (mut body, next) = self.region_with_end(start, end, depth, loop_exit)?;
    self.append_dead_block(&mut body, next, end, depth, loop_exit);
    Some(body)
  }

  fn append_dead_block(
    &mut self,
    body: &mut Vec<Stmt>,
    next: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) {
    if self.optimization == OptimizationLevel::Roundtrip
      && next < end
      && matches!(body.last(), Some(Stmt::Return { .. } | Stmt::Break))
      && !self.has_edge((0..next).chain(end..self.f.code.len()), next..end)
    {
      let threaded = self.threaded_arm_join(end, loop_exit);
      let mut statements_end = end;
      while statements_end > next && self.ins(statements_end - 1).is_some_and(|ins| ins.0 == 35) {
        // The enclosing block will emit its own closes. A close skipped
        // by a forward arm belongs to that arm and must be lifted with it.
        let close = statements_end - 1;
        if close == next && statements_end == end {
          let base = self.ins(close).unwrap().1;
          if matches!(body.last(), Some(Stmt::Return { .. }))
            && crate::simplify::captures(body).contains(base)
            && !self.live_at(end).contains(base)
          {
            // Keep the scope boundary when the return captures a local
            // whose register is available again at the branch join.
            break;
          }
        }
        let closes_skipped_arm = (next..close).any(|jump| {
          self
            .skipped_arm_end(jump, end, |target| {
              if threaded == Some(target) {
                end
              } else {
                target
              }
            })
            .is_some_and(|target| target > close)
        });
        if closes_skipped_arm {
          break;
        }
        statements_end -= 1;
      }
      let budget = self.graph_budget;
      if let Some(suffix) = self.sequential_regions(next, statements_end, depth, loop_exit) {
        body.extend(suffix);
      } else {
        self.graph_budget = budget;
      }
    }
  }

  fn function_region(&mut self) -> Option<(Vec<Stmt>, bool)> {
    let end = self.f.code.len();
    let (mut body, next) = self.region_with_end(0, end, 0, None)?;
    let implicit_return = end.saturating_sub(1);
    if self.optimization != OptimizationLevel::Roundtrip
      || next >= implicit_return
      || !matches!(body.last(), Some(Stmt::Return { .. }))
      || !matches!(self.ins(implicit_return), Some((30, 0, 1, 0, _)))
      || !self.graph.stays_in_prefix(next)
    {
      return Some((body, false));
    }

    // The compiler keeps code after `do return ... end`. Lift each remaining
    // region in order, leaving the final implicit return for recompilation.
    if let Some(suffix) = self.sequential_regions(next, implicit_return, 0, None) {
      body.extend(suffix);
      return Some((body, true));
    }
    Some((body, false))
  }

  // A return ends one source block. The compiler can still emit
  // subsequent blocks before the end of the surrounding region.
  fn sequential_regions(
    &mut self,
    mut start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<Vec<Stmt>> {
    let mut body = Vec::new();
    while start < end {
      let (statements, next) = match self.region_with_end(start, end, depth, loop_exit) {
        Some(region) => region,
        None if self.graph_budget.is_none() => {
          // A dead block can still contain a branch threaded directly
          // to its enclosing loop's latch.
          self.graph_budget = Some(256 + 8 * (end - start));
          let lifted = self.region_with_end(start, end, depth, loop_exit);
          self.graph_budget = None;
          lifted?
        }
        None => return None,
      };
      if next <= start {
        return None;
      }
      body.extend(statements);
      start = next;
    }
    Some(body)
  }

  fn loop_after_terminal(
    &mut self,
    body: &mut Vec<Stmt>,
    index: usize,
    head: usize,
    continuation: std::ops::Range<usize>,
    latch: usize,
    depth: usize,
  ) -> Option<Stmt> {
    let exit = latch + 1;
    let after = continuation.end;
    if self.has_external_entry(head, exit)
      || self.has_edge(head..continuation.start, continuation.start..exit)
    {
      return None;
    }
    // Find the earliest suffix entirely consumed by the until test.
    // Any preceding instructions remain in the repeat's lexical body.
    let scope = |lift: &Self, body: &mut Vec<Stmt>| {
      lift.conditional_scope(body, head, latch, exit).or_else(|| {
        // A nested loop can close its own captures before this loop's
        // latch. Preserve the bindings open at this entry independently.
        (lift.all_captures != Registers::EMPTY).then(|| ConditionalScope {
          first_local: lift.f.signature[1] as usize + usize::from(lift.f.signature[2] & 4 != 0),
          captures: IterationCaptures {
            lexical: Registers::EMPTY,
            carried: lift.captured_at(head),
          },
          closes_after_test: false,
        })
      })
    };
    if self.unconditional_back_edge(latch) == Some(head) {
      let suffix = self.sequential_regions(after, latch, depth + 1, Some(exit))?;
      let mut repeated = body.split_off(index);
      repeated.extend(suffix);
      let scope = scope(self, &mut repeated);
      return Some(Stmt::While(Vec::new(), Expr::Bool(true), repeated, scope));
    }
    for start in after..latch {
      let budget = self.graph_budget;
      let recovered = self
        .repeat_condition(start, head, latch, depth + 1)
        .and_then(|(condition, base)| {
          let suffix = self.sequential_regions(after, start, depth + 1, Some(exit))?;
          let mut repeated = body.split_off(index);
          repeated.extend(suffix);
          let scope = scope(self, &mut repeated);
          Some(Stmt::Repeat(repeated, condition, scope, base))
        });
      if recovered.is_some() {
        return recovered;
      }
      self.graph_budget = budget;
    }
    None
  }

  fn compound_repeat(&mut self, head: usize, latch: usize, depth: usize) -> Option<Stmt> {
    let exit = latch + 1;
    let (test_jump, restart) = if self.closes_after_loop_test(latch, exit) {
      (latch - 4, latch - 1)
    } else {
      (latch, head)
    };
    if test_jump <= head || !matches!(self.ins(test_jump - 1)?.0, 23..=26) {
      return None;
    }
    for start in self.compound_repeat_starts(head, test_jump, restart)? {
      let budget = self.graph_budget;
      let recovered = self
        .repeat_condition(start, restart, test_jump, depth)
        .filter(|_| !self.has_external_entry(start, exit))
        .and_then(|(condition, base)| {
          let mut body = self.region(head, start, depth, Some(exit))?;
          if test_jump == latch {
            let scope = self.conditional_scope(&mut body, head, start, exit);
            return Some(Stmt::Repeat(body, condition, scope, base));
          }
          // Keep both explicit closes for the existing iteration scope
          // analysis. It can make the condition part of that lexical block.
          let done = self.region(test_jump + 1, restart, depth, Some(exit))?;
          body.push(Stmt::If(condition, done, Vec::new()));
          body.extend(self.region(restart, latch, depth, Some(exit))?);
          let scope = self.conditional_scope(&mut body, head, latch, exit);
          Some(Stmt::While(Vec::new(), Expr::Bool(true), body, scope))
        });
      if recovered.is_some() {
        return recovered;
      }
      self.graph_budget = budget;
    }
    None
  }
}

pub(crate) fn global_name(f: &Function, k: usize) -> Option<&str> {
  let Constant::String(s) = f.constants.get(k)? else {
    return None;
  };
  crate::source::identifier(s)
}

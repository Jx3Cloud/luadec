//! Lift a function and its children, then recover lexical scope and entry locals.

use super::lowering::{FunctionOutput, LowerFunction};
use super::{closed_slots, global_name, names, AssignmentWindowRecovery, Expr, Lift, Node, Stmt};
use crate::bytecode::{fields, Arity, InstructionGraph, Operation, RegisterValue, Store, Values};
use crate::func::Function;
use crate::pass::{Analyze, Transform};
use crate::registers::{range, slot, Registers};
use crate::simplify::{PropagateInitialNil, RecoverCloseScopes, ScopeTerminalCaptures};
use crate::source::OptimizationLevel;
use crate::structure::{AnalyzeLoopRegions, ControlFlowGraph};
use std::collections::{HashMap, HashSet};
use Expr::Reg;

mod reservations;

pub(crate) type LiftAlternatives = HashMap<String, LiftOptions>;

#[derive(Clone, Copy, Default)]
pub(crate) struct LiftOptions {
  pub terminal_assignments: bool,
  pub capture_scopes: bool,
  pub register_lifetimes: bool,
  pub assignment_windows: AssignmentWindowRecovery,
}

impl<'a> Node<'a> {
  pub fn lift(f: &'a Function, optimization: OptimizationLevel) -> Self {
    Self::lift_with_alternatives(f, optimization, None)
  }

  pub(crate) fn lift_with_alternatives(
    f: &'a Function,
    optimization: OptimizationLevel,
    choices: Option<(&LiftAlternatives, &str)>,
  ) -> Self {
    let children: Vec<_> = f
      .children
      .iter()
      .enumerate()
      .map(|(index, child)| match choices {
        Some((enabled, path)) => Self::lift_with_alternatives(
          child,
          optimization,
          Some((enabled, &format!("{path}.{index}"))),
        ),
        None => Self::lift(child, optimization),
      })
      .collect();
    let mut globals: HashSet<_> = children
      .iter()
      .flat_map(|child| child.globals.iter().copied())
      .collect();
    let options = choices
      .and_then(|(enabled, path)| enabled.get(path))
      .copied()
      .unwrap_or_default();
    let mut lift = Lift::new(f, optimization);
    if options.assignment_windows != AssignmentWindowRecovery::Disabled {
      lift.assignment_windows = options.assignment_windows;
    }
    let mut has_explicit_close = false;
    for (pc, _) in lift.graph.iter() {
      if let Ok(instruction) = lift.graph.lift(pc) {
        match instruction.operation {
          Operation::Load {
            value: RegisterValue::Global(name),
            ..
          }
          | Operation::Store(Store::Global { name, .. }) => globals.extend(global_name(f, name)),
          Operation::Close(_) => has_explicit_close = true,
          _ => {}
        }
      }
    }
    let incoming = usize::from(f.signature[1]) + usize::from(f.signature[2] & 4 != 0);
    let (mut body, retained_suffix) = match recover_function_body(&mut lift) {
      Some(body) => (Some(body.statements), body.retained_suffix),
      None => (None, false),
    };
    let layout = PrototypeLayout {
      incoming,
      optimization,
      terminal_assignments: options.terminal_assignments,
      capture_scopes: options.capture_scopes,
      register_lifetimes: options.register_lifetimes,
    };
    let cells = body.as_mut().map_or(Registers::EMPTY, |body| {
      layout.prepare_captures(&lift, body, has_explicit_close)
    });
    // Record field stores while constructors still consist of individual writes.
    let parameter_names = body
      .as_deref()
      .map(|b| names::parameter_names(f, b, lift.all_captures))
      .unwrap_or_default();
    let mut node = Self {
      f,
      body,
      children,
      cells,
      captured: lift.all_captures,
      has_explicit_close,
      entry_locals: Registers::EMPTY,
      parameter_names,
      globals,
    };
    let returned_local = node.body.as_deref().map_or(Registers::EMPTY, |body| {
      returned_entry_locals(f, body, optimization)
    });
    let entry_after_prefix = reservations::AnalyzeEntryNilAfterPrefix.analyze(&lift);
    if let Some(body) = &mut node.body {
      layout.simplify_body(&lift, body, cells, returned_local, entry_after_prefix);
    }
    if let Some(body) = &node.body {
      node.entry_locals = node.entry_nil_slots(
        body,
        returned_local,
        lift.entry_assignment_base,
        entry_after_prefix,
        optimization,
      );
    }
    if let Some(body) = &mut node.body {
      if f.signature[3] > 100 && !fits_wide_frame(f, body, cells, node.entry_locals) {
        node.body = None;
        node.cells = Registers::EMPTY;
        node.entry_locals = Registers::EMPTY;
      } else if !retained_suffix {
        trim_implicit_return(f, body, optimization);
        if optimization == OptimizationLevel::Roundtrip && node.captured == Registers::EMPTY {
          reservations::ReleaseEntryLocals.apply((body, &mut node.entry_locals));
          scope_locals_before_tail_call(f, body, &mut node.entry_locals);
        }
      }
    }
    node
  }

  fn entry_nil_slots(
    &self,
    body: &[Stmt],
    returned_local: Registers,
    entry_assignment_base: Option<usize>,
    entry_after_prefix: Option<usize>,
    optimization: OptimizationLevel,
  ) -> Registers {
    // A closure allocated above the incoming parameters can follow
    // nil declarations that the compiler leaves to the VM at entry.
    let closure_base = match self.f.code.first().copied().map(fields) {
      Some((36, base, ..))
        if optimization == OptimizationLevel::Roundtrip && self.f.signature[2] & 4 == 0 =>
      {
        Some(base)
      }
      _ => None,
    };
    let first_write = entry_assignment_base
      .or(entry_after_prefix)
      .or_else(|| self.f.initial_write_base(0))
      .or(closure_base);
    let entry = first_write.or_else(|| {
      if optimization == OptimizationLevel::Roundtrip {
        guarded_entry_write_base(self.f, body)
      } else {
        None
      }
    });
    let Some(mut end) = entry else {
      return Registers::EMPTY;
    };
    if let [Stmt::Return {
      base: Some(base),
      values,
    }, ..] = body
    {
      // Lua returns multiple values from the first temporary slot. At
      // entry, leading nil operands need no instruction to clear them.
      // Their registers precede the first write without reserving locals.
      if values.len() > 1 && matches!(values.first(), Some(Expr::Nil)) {
        end = end.min(*base);
      }
    }
    let parameters = self.f.signature[1] as usize;
    // Lua 5.1 can reserve the compatibility `arg` slot even when `...`
    // disables the argument table. The compiler supplies that unused slot
    // when it recompiles the function, so it is not a source declaration.
    let unused_compat_arg = optimization == OptimizationLevel::Roundtrip
      && self.f.signature[2] == 3
      && !self.captured.contains(parameters)
      && body
        .iter()
        .all(|stmt| !stmt.free_registers().contains(parameters));
    let mut declared = Registers::below(parameters + usize::from(unused_compat_arg));
    let candidates = Registers::below(end) & !declared;
    if self.cells != Registers::EMPTY || candidates == Registers::EMPTY {
      return Registers::EMPTY;
    }
    let mut bare = Registers::EMPTY;
    for stmt in body {
      let needed = stmt.free_registers() & !declared;
      declared |= needed;
      if !self.can_initialize(stmt, needed) {
        bare |= needed;
      }
    }
    // Lua clears entry locals implicitly. A first write above the parameters
    // leaves an allocated prefix even if no later statement reads it.
    let bare = candidates & (bare | returned_local);
    let preserve_prefix = optimization == OptimizationLevel::Roundtrip
      && (self.f.signature[2] == 0 || self.f.signature[2] == 2 && closure_base.is_some());
    if bare == candidates || preserve_prefix && (bare != Registers::EMPTY || first_write.is_some())
    {
      candidates
    } else {
      Registers::EMPTY
    }
  }
}

fn recover_function_body(lift: &mut Lift<'_>) -> Option<FunctionOutput> {
  let f = lift.f;
  if f.signature[1] > f.signature[3]
    || (f.signature[2] & 4 != 0 && (f.signature[2] & 7 != 7 || f.signature[1] >= f.signature[3]))
    || f.signature[1] > 200
  {
    return None;
  }
  // Large data initializers can contain thousands of words and few branches.
  if f.code.len() > 12000
    && lift
      .graph
      .iter()
      .filter(|(pc, _)| {
        lift.graph.lift(*pc).is_ok_and(|instruction| {
          matches!(
            instruction.operation,
            Operation::Jump
              | Operation::Test(_)
              | Operation::TestSet(_)
              | Operation::ForStep(_)
              | Operation::ForPrepare(_)
              | Operation::IteratorStep { .. },
          )
        })
      })
      .take(12001)
      .count()
      > 12000
  {
    return None;
  }
  if let Some(blocks) = ControlFlowGraph::for_regions(&lift.graph) {
    lift.loop_regions = AnalyzeLoopRegions.analyze(&blocks);
    lift.blocks = Some(blocks);
  }
  LowerFunction.apply(lift).or_else(|| {
    // Shared branch tails can need more than one copy. Bound that work.
    lift.graph_budget = Some(256 + 8 * f.code.len());
    LowerFunction.apply(lift)
  })
}

struct PrototypeLayout {
  incoming: usize,
  optimization: OptimizationLevel,
  terminal_assignments: bool,
  capture_scopes: bool,
  register_lifetimes: bool,
}

impl PrototypeLayout {
  fn prepare_captures(
    &self,
    lift: &Lift<'_>,
    body: &mut Vec<Stmt>,
    has_explicit_close: bool,
  ) -> Registers {
    let f = lift.f;
    if f.signature[2] & 4 != 0 {
      body.insert(
        0,
        Stmt::Set(
          vec![Reg(usize::from(f.signature[1]))],
          vec![Expr::LegacyArgs],
        ),
      );
    }
    if lift.all_captures != Registers::EMPTY && has_explicit_close {
      let parameters = Registers::below(self.incoming);
      // Trim nested close scopes only after locating their local declarations.
      if ends_with_nested_closes(lift) {
        ScopeTerminalCaptures {
          incoming: parameters,
          constants: &f.constants,
          optimization: self.optimization,
          revisit_nested: false,
        }
        .apply(body.as_mut_slice());
      }
      RecoverCloseScopes {
        incoming: parameters,
        constants: &f.constants,
        optimization: self.optimization,
        try_capture_scopes: self.capture_scopes,
      }
      .apply(body);
    }
    let (shadows, mut cells) = body
      .iter()
      .fold((0, Registers::EMPTY), |(shadows, cells), stmt| match stmt {
        Stmt::Close { slots, .. } => (shadows + slots.count(), cells),
        _ => (shadows, cells | closed_slots(stmt)),
      });
    // Keep room beneath Lua's local limit for hidden controls and the prelude.
    if shadows + usize::from(f.signature[3]) > 145 {
      cells |= body
        .iter()
        .fold(Registers::EMPTY, |cells, stmt| cells | closed_slots(stmt));
    }
    cells
  }

  fn simplify_body(
    &self,
    lift: &Lift<'_>,
    body: &mut Vec<Stmt>,
    cells: Registers,
    returned_local: Registers,
    entry_after_prefix: Option<usize>,
  ) {
    let f = lift.f;
    let Self {
      incoming,
      optimization,
      ..
    } = *self;
    if let Some(length) = entry_method_setup(f, incoming).filter(|&length| {
      lift.all_captures.contains(incoming + 1)
        && matches!(body.get(length - 3..length), Some([
          Stmt::Set(saved, _), Stmt::Set(lookup, field), Stmt::Set(to, from)
        ]) if matches!((saved.as_slice(), lookup.as_slice(), field.as_slice(), to.as_slice(), from.as_slice()),
            ([Reg(receiver)], [Reg(callee)], [Expr::Field(object, _)], [Reg(result)], [Expr::Call(method, args, _)])
            if *receiver == incoming + 1 && *callee == incoming && *result == incoming
              && matches!(object.as_ref(), Reg(r) if r == receiver)
              && matches!(method.as_ref(), Reg(r) if r == callee)
              && matches!(args.as_slice(), [Reg(r)] if r == receiver)))
    }) {
      // Fold the receiver copy before scoping branches that reuse its slot.
      let mut setup = body.drain(..length).collect();
      crate::simplify::block(
        &mut setup,
        &f.constants,
        cells,
        Registers::below(incoming),
        optimization,
        false,
        false,
      );
      body.splice(..0, setup);
    }
    // Close trimming can already have put a capture inside a lexical
    // scope. A sibling arm is free to reuse that register.
    let unscoped_captures = crate::simplify::captures(body);
    let mut branch_captures = ScopeTerminalCaptures {
      incoming: Registers::below(incoming),
      constants: &f.constants,
      optimization,
      revisit_nested: false,
    }
    .apply(body.as_mut_slice());
    let count = unused_entry_locals(f, body, incoming, optimization);
    let initial = body.drain(..count).collect::<Vec<_>>();
    crate::simplify::block(
      body,
      &f.constants,
      cells,
      Registers::below(f.signature[1] as usize) | returned_local,
      optimization,
      self.terminal_assignments,
      self.register_lifetimes,
    );
    body.splice(..0, initial);
    crate::simplify::restore_retained_initializers(body);
    // At entry Lua clears every non-argument stack slot. A captured slot
    // can be changed indirectly. The legacy vararg table and recovered
    // entry bindings keep their own names.
    let entry = entry_after_prefix.map_or(Registers::EMPTY, |end| range(incoming, end));
    PropagateInitialNil {
      fresh: range(incoming, f.signature[3] as usize) & !(lift.all_captures | entry),
    }
    .apply(body);
    if optimization == OptimizationLevel::Roundtrip
      && unscoped_captures & !branch_captures != Registers::EMPTY
    {
      // Folding the arm's operands can expose its original local
      // initializers for a capture that could not be placed earlier.
      branch_captures |= ScopeTerminalCaptures {
        incoming: Registers::below(incoming),
        constants: &f.constants,
        optimization,
        revisit_nested: true,
      }
      .apply(body.as_mut_slice());
    }
    let incoming_slots = Registers::below(incoming) | cells | returned_local;
    let outer = incoming_slots | (unscoped_captures & !branch_captures);
    let reserved = reservations::AnalyzeNilReservations {
      lift,
      incoming,
      entry_after_prefix,
    }
    .analyze(body.as_slice());
    reservations::RecoverDeclarations {
      lift,
      outer,
      incoming: incoming_slots,
    }
    .apply((body, reserved));
  }
}

pub(super) fn ends_with_nested_closes(lift: &Lift<'_>) -> bool {
  let Some(start) = lift.f.code.len().checked_sub(3) else {
    return false;
  };
  let operation = |pc| {
    lift
      .graph
      .lift(pc)
      .ok()
      .map(|instruction| instruction.operation)
  };
  matches!(
    (operation(start), operation(start + 1), operation(start + 2)),
    (Some(Operation::Close(nested)), Some(Operation::Close(enclosing)),
      Some(Operation::Return(Values { count: Arity::Fixed(0), .. }))) if nested > enclosing
  )
}

fn scope_locals_before_tail_call(f: &Function, body: &mut Vec<Stmt>, entry: &mut Registers) {
  let incoming = Registers::below(usize::from(f.signature[1]));
  let Some((
    Stmt::Return {
      base: Some(base),
      values,
    },
    preceding,
  )) = body.split_last()
  else {
    return;
  };
  let [Expr::Spread(call)] = values.as_slice() else {
    return;
  };
  if f.signature[2] != 0
    || *base != usize::from(f.signature[1])
    || !matches!(call.as_ref(), Expr::Call(..) | Expr::Method(..))
    || call.reads() & !incoming != Registers::EMPTY
  {
    return;
  }
  // The compiler puts a tail call above every active local. When it starts
  // at the first non-parameter slot, preceding locals have left scope.
  let mut declared = incoming | *entry;
  let declarations: Vec<_> = preceding
    .iter()
    .enumerate()
    .filter_map(|(index, stmt)| {
      let locals = stmt.free_registers() & !declared;
      declared |= locals;
      (locals != Registers::EMPTY).then_some((index, locals))
    })
    .collect();
  if declarations.is_empty() && *entry == Registers::EMPTY {
    return;
  }
  let mut prefix: Vec<_> = body.drain(..body.len() - 1).collect();
  for (index, locals) in declarations.into_iter().rev() {
    let suffix = prefix.split_off(index);
    prefix.push(Stmt::locals(locals, suffix));
  }
  body.insert(0, Stmt::locals(std::mem::take(entry), prefix));
}

// A first guard can compare parameters before either arm writes an existing
// local. The two arms' first temporaries show how many slots were reserved.
fn guarded_entry_write_base(f: &Function, body: &[Stmt]) -> Option<usize> {
  let [Stmt::If(_, yes, no), ..] = body else {
    return None;
  };
  let ([Stmt::Set(yes, _)], [Stmt::Set(no, _)]) = (yes.as_slice(), no.as_slice()) else {
    return None;
  };
  let ([Reg(dest)], [Reg(other)]) = (yes.as_slice(), no.as_slice()) else {
    return None;
  };
  let parameters = f.signature[1] as usize;
  if f.signature[2] != 0 || dest != other || *dest < parameters {
    return None;
  }
  let [test, jump, ..] = f.code.as_slice() else {
    return None;
  };
  let parameter_or_constant = |operand| operand < parameters || operand >= 256;
  match fields(*test) {
    (23..=25, _, left, right, _) if parameter_or_constant(left) && parameter_or_constant(right) => {
    }
    (26, input, ..) if input < parameters => {}
    _ => return None,
  }
  let (22, _, _, _, offset) = fields(*jump) else {
    return None;
  };
  let target = 2usize.checked_add_signed(offset as isize - 131071)?;
  let first = f.initial_write_base(2)?;
  (target > 2 && *dest < first && f.initial_write_base(target) == Some(first)).then_some(first)
}

pub(super) fn entry_local_slots(f: &Function, optimization: OptimizationLevel) -> Registers {
  if optimization != OptimizationLevel::Roundtrip || f.signature[2] != 0 {
    return Registers::EMPTY;
  }
  let params = usize::from(f.signature[1]);
  range(params, f.initial_write_base(0).unwrap_or(params))
}

// Return operands marked by the lifter can refer to locals initialized at
// entry even when the assignments and returns occur inside loops or branches.
fn returned_entry_locals(
  f: &Function,
  body: &[Stmt],
  optimization: OptimizationLevel,
) -> Registers {
  fn returned(body: &[Stmt], candidates: Registers) -> Registers {
    if candidates == Registers::EMPTY {
      return Registers::EMPTY;
    }
    body.iter().fold(Registers::EMPTY, |locals, stmt| {
      locals
        | match stmt {
          Stmt::Return { values, .. } => match values.as_slice() {
            [Expr::RetainedLocal(reg)] => candidates & slot(*reg),
            _ => Registers::EMPTY,
          },
          Stmt::If(_, yes, no) => returned(yes, candidates) | returned(no, candidates),
          Stmt::ElseIf(arms, tail) => arms
            .iter()
            .fold(returned(tail, candidates), |locals, (_, arm)| {
              locals | returned(arm, candidates)
            }),
          Stmt::Locals(slots, inner, ..) => returned(inner, candidates & !*slots),
          Stmt::For(_, _, inner, _)
          | Stmt::Each(_, _, _, inner, _)
          | Stmt::Repeat(inner, _, ..) => returned(inner, candidates),
          Stmt::While(setup, _, inner, ..) => {
            returned(setup, candidates) | returned(inner, candidates)
          }
          _ => Registers::EMPTY,
        }
    })
  }
  returned(body, entry_local_slots(f, optimization))
}

fn trim_implicit_return(f: &Function, body: &mut Vec<Stmt>, optimization: OptimizationLevel) {
  let Some((Stmt::Return { values, .. }, preceding)) = body.split_last() else {
    return;
  };
  if !values.is_empty() {
    return;
  }
  fn ends_with_return(body: &[Stmt]) -> bool {
    match body.last() {
      Some(Stmt::Return { .. }) => true,
      Some(Stmt::If(_, yes, no)) => ends_with_return(yes) && ends_with_return(no),
      Some(Stmt::ElseIf(arms, tail)) => {
        ends_with_return(tail) && arms.iter().all(|(_, arm)| ends_with_return(arm))
      }
      Some(Stmt::Locals(_, scoped, ..)) => ends_with_return(scoped),
      _ => false,
    }
  }
  let is_bare_return = |word| {
    let (op, _, results, _, _) = fields(word);
    op == 30 && results == 1
  };
  // Lua appends an implicit return even after an explicit bare return.
  let explicit = optimization == OptimizationLevel::Roundtrip
    && matches!(f.code.as_slice(), [.., a, b] if is_bare_return(*a) && is_bare_return(*b))
    && {
      let implicit = f.code.len() - 1;
      let graph = InstructionGraph::new(f);
      // An unreachable branch exit can still target the implicit return.
      // Otherwise the preceding bare return can be the explicit join.
      graph.stays_in_prefix(implicit)
        && (!ends_with_return(preceding)
          || !graph.iter().any(|(_, instruction)| {
            instruction
              .flow
              .successors
              .into_iter()
              .flatten()
              .any(|(next, _)| next == implicit)
          }))
    };
  if !explicit {
    body.pop();
  }
}

pub(super) fn entry_method_setup(f: &Function, incoming: usize) -> Option<usize> {
  if f.signature[2] & 4 != 0 {
    return None;
  }
  let (op, dest, ..) = fields(*f.code.first()?);
  let loads_receiver = matches!(op, 4..=6) && dest == incoming;
  let start = usize::from(loads_receiver);
  let [method, call] = f.code.get(start..start + 2)? else {
    return None;
  };
  let (11, base, receiver, ..) = fields(*method) else {
    return None;
  };
  let (28, called, 2, 2, _) = fields(*call) else {
    return None;
  };
  let receiver_ready = if loads_receiver {
    receiver == base
  } else {
    receiver < base
  };
  (base == incoming && called == base && receiver_ready).then_some(start + 3)
}

// Consecutive entry assignments can reserve low local slots even when the
// initial values are never read.
fn unused_entry_locals(
  f: &Function,
  body: &[Stmt],
  incoming: usize,
  optimization: OptimizationLevel,
) -> usize {
  let parameters = f.signature[1] as usize;
  let roundtrip = optimization == OptimizationLevel::Roundtrip;
  let mut preserve = 0;
  for (pc, (stmt, word)) in body.iter().zip(&f.code).enumerate() {
    let register = incoming + pc;
    let (op, dest, b, c, _) = fields(*word);
    let inert = (op == 0 && b < register)
      || op == 1
      || (op == 2 && c == 0)
      || (roundtrip && op == 10 && b == 0 && c == 0);
    // A direct constant store into a parameter allocates no temporaries.
    // The preceding parameter copy still has its own slot.
    let direct_store_after_copy = roundtrip
      && op == 0
      && b < parameters
      && f.code.get(pc + 1).is_some_and(|word| {
        matches!(fields(*word), (9, table, key, value, _)
          if table < parameters && key >= 256 && value >= 256)
      });
    let before_closure_or_return = roundtrip
      && inert
      && f.code.get(pc + 1).is_some_and(|word| match fields(*word) {
        (36, base, ..) => base > register,
        (30, _, 1, _, _) => true,
        _ => false,
      });
    // Constant field writes need no temporary. A following allocation above
    // the initializer shows that the intervening writes kept its slot live.
    let mut after_stores = pc + 1;
    if roundtrip && inert {
      while let Some(&word) = f.code.get(after_stores) {
        match fields(word) {
          (9, table, key, value, _) if table < register && key >= 256 && value >= 256 => {}
          (7 | 8, value, ..) if value == register => {}
          _ => break,
        }
        after_stores += 1;
      }
    }
    let stores_keep_slot = after_stores > pc + 1
      && f
        .initial_write_base(after_stores)
        .is_some_and(|next| next > register);
    // Testing an earlier local uses its existing register. A new operand
    // above this initializer on the fallthrough still needs the slot.
    let guard_keeps_slot = roundtrip
      && matches!(op, 1 | 2)
      && matches!(f.code.get(pc + 1..pc + 3), Some([test, jump])
        if matches!(fields(*test), (26, tested, ..) if tested < register)
          && matches!(fields(*jump), (22, _, _, _, offset) if offset > 131071))
      && f.initial_write_base(pc + 3) == Some(register + 1);
    if dest != register
      || !(inert || matches!(op, 5 | 6))
      || stmt.local_initializer() != Some(slot(register))
      || !(direct_store_after_copy
        || before_closure_or_return
        || stores_keep_slot
        || guard_keeps_slot
        || f
          .initial_write_base(pc + 1)
          .is_some_and(|next| next > register))
    {
      break;
    }
    let rest = &body[pc + 1..];
    let used = rest
      .iter()
      .any(|stmt| stmt.free_registers().contains(register));
    if used
      && !stores_keep_slot
      && (!roundtrip
        || !inert
        || crate::simplify::before(rest, Registers::EMPTY, Registers::EMPTY).contains(register))
    {
      break;
    }
    if inert {
      preserve = pc + 1;
    }
  }
  preserve
}

// The VM can reuse stack slots that become distinct locals or temporary
// argument lists in source. Check wide frames after eliminating temporaries.
fn fits_wide_frame(f: &Function, body: &[Stmt], cells: Registers, entry_locals: Registers) -> bool {
  fn scoped_locals(body: &[Stmt], cells: Registers) -> usize {
    let mut shadows = 0;
    let mut peak = 0;
    for stmt in body {
      let nested = match stmt {
        Stmt::Close { slots, .. } => {
          shadows += (*slots & !cells).count();
          0
        }
        Stmt::Locals(slots, b, ..) => slots.count() + scoped_locals(b, cells & !*slots),
        Stmt::For(_, _, b, _) => 4 + scoped_locals(b, cells),
        Stmt::Each(_, n, _, b, _) => 3 + n + scoped_locals(b, cells),
        Stmt::If(_, a, b) | Stmt::While(a, _, b, ..) => {
          scoped_locals(a, cells).max(scoped_locals(b, cells))
        }
        Stmt::ElseIf(arms, tail) => arms.iter().fold(scoped_locals(tail, cells), |n, (_, b)| {
          n.max(scoped_locals(b, cells))
        }),
        Stmt::Repeat(b, _, ..) => scoped_locals(b, cells),
        _ => 0,
      };
      peak = peak.max(shadows + nested);
    }
    peak
  }
  let params = Registers::below(f.signature[1] as usize);
  let declared = body.iter().fold(params | cells | entry_locals, |set, s| {
    set | s.free_registers()
  });
  // A captured parameter can have both an incoming name and a cell.
  // Reserve three locals for the chunk prelude and one for implicit arg.
  let locals = declared.count() + (params & cells).count() + scoped_locals(body, cells) + 4;
  let span = f
    .code
    .iter()
    .map(|w| {
      let (op, _, b, c, _) = fields(*w);
      match op {
        28 => b.max(c.saturating_sub(1)),
        29 | 30 | 37 => b,
        34 => b + 3, // the list helper also receives the table and offset
        _ => 0,
      }
    })
    .max()
    .unwrap_or(0);
  locals <= 200 && locals + span < 250
}

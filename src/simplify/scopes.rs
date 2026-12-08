//! Recover lexical scopes and local declarations from captures and register reuse.

mod capture_prefix;
mod declaration_setup;

use super::allocation::{choice_tests_register, operand_frame_base};
use super::{
  before, block, captures, captures_reusing_branch_slots, expression_captures, fold_captured_calls,
  live_in, new_captures, simplify, Simplification,
};
use crate::func::Constant;
use crate::ir::{CloseKind, Expr, IterationCaptures, LocalScopeEnd, Stmt};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{range, slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use Expr::*;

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
pub(crate) struct ScopeTerminalCaptures<'a> {
  pub incoming: Live,
  pub constants: &'a [Constant],
  pub optimization: OptimizationLevel,
  pub revisit_nested: bool,
}

impl Transform<&mut [Stmt]> for ScopeTerminalCaptures<'_> {
  type Output = Live;

  fn apply(&self, body: &mut [Stmt]) -> Self::Output {
    let Self {
      incoming: mut used,
      constants,
      optimization,
      revisit_nested,
    } = *self;
    let mut scoped = Live::EMPTY;
    let last_guard = if matches!(body.last(), Some(Stmt::Return { values, .. }) if values.is_empty())
    {
      body.len().checked_sub(2)
    } else {
      None
    };
    for (index, stmt) in body.iter_mut().enumerate() {
      let ends_function = Some(index) == last_guard;
      let scope = |arm: &mut Vec<Stmt>, incoming| {
        if revisit_nested
          && (ends_function || !matches!(arm.as_slice(), [Stmt::If(..) | Stmt::Locals(..)]))
        {
          return Live::EMPTY;
        }
        scope_terminal_arm(arm, incoming, constants, optimization, ends_function)
      };
      match stmt {
        Stmt::If(test, yes, no) => {
          let incoming = used | test.reads();
          scoped |= scope(yes, incoming) | scope(no, incoming);
        }
        Stmt::ElseIf(arms, tail) => {
          let incoming = arms
            .iter()
            .fold(used, |live, (test, _)| live | test.reads());
          for (_, arm) in arms {
            scoped |= scope(arm, incoming);
          }
          scoped |= scope(tail, incoming);
        }
        _ => {}
      }
      used |= stmt.free_registers();
    }
    scoped & !captures(body)
  }
}

fn scope_terminal_arm(
  arm: &mut Vec<Stmt>,
  incoming: Live,
  constants: &[Constant],
  optimization: OptimizationLevel,
  ends_function: bool,
) -> Live {
  match arm.as_mut_slice() {
    [Stmt::If(test, yes, no)] => {
      // An elseif is still a nested if here. Each arm can end independently.
      let incoming = incoming | test.reads();
      return scope_terminal_arm(yes, incoming, constants, optimization, ends_function)
        | scope_terminal_arm(no, incoming, constants, optimization, ends_function);
    }
    [Stmt::Locals(locals, inner, ..)] => {
      return scope_terminal_arm(
        inner,
        incoming | *locals,
        constants,
        optimization,
        ends_function,
      );
    }
    _ => {}
  }
  let mut tail = arm.as_slice();
  while let Some(Stmt::Locals(_, inner, ..)) = tail.last() {
    tail = inner;
  }
  if !ends_function
    && !matches!(
      tail,
      [.., Stmt::Return { .. }] | [.., Stmt::Return { .. }, Stmt::Close { .. }]
    )
  {
    return Live::EMPTY;
  }
  let captured = capture_prefix::AnalyzeTerminalCaptures.analyze(arm.as_slice());
  if captured == Live::EMPTY {
    return Live::EMPTY;
  }
  fold_terminal_call_setups(arm, incoming, captured, constants, optimization);
  capture_prefix::FoldPrivateCaptureSetup {
    incoming,
    captured,
    constants,
    optimization,
  }
  .apply(arm);
  let plan = PlanTerminalBindings {
    incoming,
    captured,
    ends_function,
    optimization,
  }
  .plan(arm);
  plan.apply(arm)
}

fn fold_terminal_call_setups(
  arm: &mut Vec<Stmt>,
  incoming: Live,
  captured: Live,
  constants: &[Constant],
  optimization: OptimizationLevel,
) {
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
}

struct PlanTerminalBindings {
  incoming: Live,
  captured: Live,
  ends_function: bool,
  optimization: OptimizationLevel,
}

struct TerminalBindings {
  initializers: Vec<(usize, Live)>,
  remove_trailing_close: bool,
}

impl Plan<&[Stmt]> for PlanTerminalBindings {
  type Output = TerminalBindings;

  fn plan(&self, arm: &[Stmt]) -> Self::Output {
    let mut seen = self.incoming | before(arm, Live::EMPTY, Live::ALL);
    let reused = if self.optimization == OptimizationLevel::Roundtrip {
      captures_reusing_branch_slots(arm, seen, self.captured)
    } else {
      Live::EMPTY
    };
    let initializers: Vec<_> = arm
      .iter()
      .enumerate()
      .filter_map(|(index, stmt)| {
        let fresh = stmt
          .local_initializer()
          .filter(|slots| *slots & seen == Live::EMPTY && *slots & self.captured != Live::EMPTY);
        seen |= match stmt {
          Stmt::If(..)
          | Stmt::ElseIf(..)
          | Stmt::For(..)
          | Stmt::Each(..)
          | Stmt::While(..)
          | Stmt::Repeat(..) => stmt.free_registers() & !reused,
          _ => stmt.free_registers(),
        };
        fresh.map(|slots| (index, slots))
      })
      .collect();
    // At function exit the inferred scopes can discharge the trailing CLOSE.
    let inferred = initializers
      .iter()
      .fold(Live::EMPTY, |slots, (_, more)| slots | *more);
    let remove_trailing_close = self.ends_function
      && matches!(arm.last(), Some(Stmt::Close { slots, .. }) if *slots & !inferred == Live::EMPTY);
    TerminalBindings {
      initializers,
      remove_trailing_close,
    }
  }
}

impl Transform<&mut Vec<Stmt>> for TerminalBindings {
  type Output = Live;

  fn apply(&self, arm: &mut Vec<Stmt>) -> Self::Output {
    if self.remove_trailing_close {
      arm.pop();
    }
    // Keep the whole initializer together, including any uncaptured results.
    let mut scoped = Live::EMPTY;
    for &(index, slots) in self.initializers.iter().rev() {
      let suffix = arm.split_off(index);
      arm.push(Stmt::locals(slots, suffix));
      scoped |= slots;
    }
    scoped
  }
}

pub(crate) struct RecoverCloseScopes<'a> {
  pub incoming: Live,
  pub constants: &'a [Constant],
  pub optimization: OptimizationLevel,
  pub try_capture_scopes: bool,
}

impl Transform<&mut Vec<Stmt>> for RecoverCloseScopes<'_> {
  type Output = ();

  fn apply(&self, body: &mut Vec<Stmt>) {
    let Self {
      incoming,
      constants,
      optimization,
      try_capture_scopes,
    } = *self;
    let settings = Simplification {
      try_capture_scopes,
      ..Simplification::new(constants, Live::EMPTY, Live::EMPTY, optimization)
    };
    if try_capture_scopes {
      fold_captured_calls(body, constants, Live::EMPTY);
    }
    trim_closes(body, Live::EMPTY, Live::EMPTY, None, &settings);
    if optimization == OptimizationLevel::Roundtrip {
      scope_closes(body, incoming, ClosePosition::Function, &settings);
      discard_unused_return_joins(body);
    }
  }
}

fn discard_unused_return_joins(body: &mut Vec<Stmt>) {
  body.retain_mut(|stmt| {
    match stmt {
      Stmt::Close {
        kind: CloseKind::ReturnJoin,
        ..
      } => return false,
      Stmt::If(_, yes, no) | Stmt::While(yes, _, no, ..) => {
        discard_unused_return_joins(yes);
        discard_unused_return_joins(no);
      }
      Stmt::ElseIf(arms, tail) => {
        for (_, arm) in arms {
          discard_unused_return_joins(arm);
        }
        discard_unused_return_joins(tail);
      }
      Stmt::Locals(_, body, ..)
      | Stmt::For(_, _, body, _)
      | Stmt::Each(_, _, _, body, _)
      | Stmt::Repeat(body, ..) => discard_unused_return_joins(body),
      _ => {}
    }
    true
  });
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
        scope_branch(yes, open, iteration, settings);
        scope_branch(no, open, iteration, settings);
        open = from_yes | from_no;
      }
      Stmt::ElseIf(arms, tail) => {
        let mut joined = Live::EMPTY;
        for (test, b) in arms {
          open |= expression_captures(test);
          joined |= trim_closes(b, open, after, iteration, settings);
          scope_branch(b, open, iteration, settings);
        }
        let from_tail = trim_closes(tail, open, after, iteration, settings);
        scope_branch(tail, open, iteration, settings);
        open = joined | from_tail;
      }
      Stmt::Locals(slots, nested, _) => {
        // A declaration can reuse a register whose outer binding is still open.
        let inner = trim_closes(nested, open & !*slots, after & !*slots, iteration, settings);
        open = (open & *slots) | (inner & !*slots);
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
    // When an enclosing iteration has unknown live values, the bytecode
    // exit still shows which slots an early break can carry out.
    on_break: after & slots.live_at_exit,
  };
  trim_closes(body, open | slots.carried, Live::ALL, Some(scope), settings);
  // The lift already decided which iterator bindings close lexically.
  // Only declarations made in the body can introduce another scope here.
  scope_closes(
    body,
    open | scope.reserved,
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

pub(super) fn preserves_declaration_frame(
  stmt: &Stmt,
  locals: Live,
  end: usize,
  inside_iterator: bool,
  try_capture_scopes: bool,
) -> bool {
  let above = |value: &Expr| allocates_above(value, end);
  let preserves = |stmt: &Stmt| {
    preserves_declaration_frame(stmt, locals, end, inside_iterator, try_capture_scopes)
  };
  let block = |body: &[Stmt]| body.iter().all(preserves);
  let arm = |body: &[Stmt]| {
    body
      .iter()
      .all(|stmt| direct_branch_local_update(stmt, locals) || preserves(stmt))
  };
  match stmt {
    Stmt::Set(to, values) => {
      to.iter().enumerate().all(|(index, target)| match target {
        // A copy from above the frame assigns to an already active local.
        Reg(slot) | RetainedLocal(slot) if locals.contains(*slot) => {
          to.len() == values.len()
            && match values.get(index) {
              Some(Reg(src)) => *src >= end,
              Some(Call(_, _, base) | Method(_, _, _, base)) => *base >= end,
              // GETTABLE can update an active local directly when its
              // operands already occupy registers or constant slots.
              Some(Field(table, key)) if try_capture_scopes => {
                to.len() == 1
                  && matches!(table.as_ref(), Reg(_) | RetainedLocal(_))
                  && matches!(key.as_ref(), Reg(_) | RetainedLocal(_) | K(_))
              }
              // Iterator controls already occupy the slots above this
              // local. An update can target the active binding directly.
              _ => inside_iterator && to.len() == 1,
            }
        }
        _ => above(target),
      }) && values.iter().all(above)
    }
    Stmt::Call { base, expression } => *base >= end && above(expression),
    Stmt::List(_, _, values) | Stmt::Return { values, .. } => values.iter().all(above),
    Stmt::If(test, yes, no) => above(test) && arm(yes) && arm(no),
    Stmt::ElseIf(arms, tail) => {
      arms.iter().all(|(test, body)| above(test) && arm(body)) && arm(tail)
    }
    Stmt::Locals(slots, body, ..) => *slots & Live::below(end) == Live::EMPTY && block(body),
    Stmt::For(first, bounds, body, _) | Stmt::Each(first, _, bounds, body, _) => {
      *first >= end + 3
        && bounds.iter().all(above)
        && body
          .iter()
          .all(|stmt| preserves_declaration_frame(stmt, locals, end, true, try_capture_scopes))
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

fn direct_branch_local_update(stmt: &Stmt, locals: Live) -> bool {
  let Stmt::Set(to, from) = stmt else {
    return false;
  };
  let ([Reg(slot) | RetainedLocal(slot)], [value]) = (to.as_slice(), from.as_slice()) else {
    return false;
  };
  // These simple assignments write straight into the active local.
  locals.contains(*slot)
    && match value {
      Reg(_) | RetainedLocal(_) | Global(_) | Up(_) | K(_) | Bool(_) | Nil => true,
      Field(table, key) => {
        matches!(table.as_ref(), Reg(_) | RetainedLocal(_))
          && matches!(key.as_ref(), Reg(_) | RetainedLocal(_) | K(_))
      }
      Binary("+" | "-", left, right, None) => {
        matches!(left.as_ref(), Reg(register) | RetainedLocal(register) if register == slot)
          && matches!(right.as_ref(), K(index) if *index < 256)
      }
      _ => false,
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
  let plan_setup = declaration_setup::PlanDeclarationSetup {
    frame,
    open,
    try_capture_scopes: settings.try_capture_scopes,
  };
  let prepare = |end| {
    let (start, mut setup) = plan_setup.plan(&prefix[..end])?;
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
    let last = prefix.iter().rposition(|stmt| {
      !preserves_declaration_frame(stmt, locals, end, false, settings.try_capture_scopes)
    })?
      + 1;
    // Uses before the first capture still read this binding. Fold only
    // its initializer, leaving intervening effects in their original order.
    (last < prefix.len()).then(|| prepare(last)).flatten()
  })
}

fn prepare_adjacent_closures(
  prefix: &[Stmt],
  first: usize,
  captured_end: usize,
  closes: Live,
  outside: Live,
) -> Option<PreparedDeclarations> {
  let mut setup = Vec::new();
  for (slot, initializer) in (first..).zip(prefix) {
    let Stmt::Set(targets, values) = initializer else {
      break;
    };
    if !matches!((targets.as_slice(), values.as_slice()), ([Reg(destination)], [Closure { base, .. }])
      if *destination == slot && *base == slot)
      || !closes.contains(slot)
      || outside.contains(slot)
      || new_captures(initializer) & !Live::below(slot) != Live::EMPTY
    {
      break;
    }
    setup.push(Stmt::Set(targets.clone(), values.clone()));
  }
  let end = setup.len();
  let next = first + end;
  // Later users may mention just one of the closures. Keep the whole
  // declaration run if the remaining slots belong to the same close.
  (next > captured_end).then(|| PreparedDeclarations {
    start: 0,
    end,
    bindings: (first..next).map(bit).collect(),
    setup,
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
    let captured_end = (next_slot..256)
      .rfind(|&slot| earlier.contains(slot))
      .map_or(next_slot, |slot| slot + 1);
    // A higher local may already be declared before a closure first
    // captures a lower binding. Try recovering both declarations together.
    let end = match prefix[previous..index].last() {
      Some(Stmt::Set(to, from))
        if captured_end > next_slot && settings.optimization == OptimizationLevel::Roundtrip =>
      {
        match (to.as_slice(), from.as_slice()) {
          ([Reg(dst)], [value])
            if *dst >= captured_end
              && slots.contains(*dst)
              && (matches!(value, K(_) | Bool(_) | Nil)
                || matches!(value, Closure { base, .. } if base == dst)
                || matches!(value, Field(receiver, key)
                  if matches!(receiver.as_ref(), Reg(slot) | RetainedLocal(slot) if slot < dst)
                    && matches!(key.as_ref(), K(index) if *index < 256))) =>
          {
            *dst + 1
          }
          _ => captured_end,
        }
      }
      _ => captured_end,
    };
    while next_slot < captured_end {
      let pinned = open | (slots & Live::below(next_slot));
      let prepare = |limit| {
        prepare_adjacent_locals(
          &prefix[previous..index],
          next_slot..limit,
          limit >= captured_end,
          outside,
          |end| before(&prefix[previous + end..], Live::EMPTY, on_break),
          pinned,
          settings,
        )
      };
      // One closure can first capture several locals with the same close,
      // even when earlier effects separate their declarations.
      let closures = (settings.optimization == OptimizationLevel::Roundtrip)
        .then(|| {
          prepare_adjacent_closures(
            &prefix[previous..index],
            next_slot,
            captured_end,
            slots,
            outside,
          )
        })
        .flatten();
      let (limit, mut group) = if let Some(group) = closures {
        (next_slot + group.bindings.len(), group)
      } else {
        (next_slot + 1..=end)
          .rev()
          .find_map(|limit| prepare(limit).map(|group| (limit, group)))?
      };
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
  let literal = match &*value {
    RetainedInitializer(literal) => literal.as_ref(),
    value => value,
  };
  if !matches!(literal, Nil)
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
  *value = RetainedInitializer(Box::new(Nil));
  body.insert(initializer + 1, Stmt::Set(inner, vec![Nil]));
  Some((initializer + 1, bindings))
}

// Explicit closes can belong to a local block whose enclosing arm or loop
// continues. Only recover a block when its initializer and uses are private.
fn scope_closes(
  body: &mut Vec<Stmt>,
  open: Live,
  position: ClosePosition,
  settings: &Simplification<'_>,
) {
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
    if let Some(plan) = analyze_close_scope(body, close, nil_prefix, open, position, settings) {
      next = plan.start + 1;
      plan.apply(body, settings.optimization);
    }
  }
}

struct CloseScopePlan {
  start: usize,
  close: usize,
  slots: Live,
  leading: Option<Live>,
  declarations: Vec<Live>,
  prepared: Option<Vec<PreparedDeclarations>>,
  in_iteration: bool,
}

fn analyze_close_scope(
  body: &[Stmt],
  close: usize,
  nil_prefix: Option<(usize, Live)>,
  open: Live,
  position: ClosePosition,
  settings: &Simplification<'_>,
) -> Option<CloseScopePlan> {
  // A break before the declaration cannot read its private slot.
  let on_break = match position {
    ClosePosition::Iteration(scope) => scope.on_break,
    _ => Live::ALL,
  };
  let in_iteration = matches!(position, ClosePosition::Iteration(..));
  let branch_end = matches!(position, ClosePosition::BranchEnd);
  let (prefix, rest) = body.split_at(close);
  let [Stmt::Close {
    slots,
    base,
    live_after,
    kind,
    ..
  }, ..] = rest
  else {
    unreachable!()
  };
  let lexical = match kind {
    CloseKind::Scope(lexical) => *lexical,
    CloseKind::ReturnJoin => Live::EMPTY,
    CloseKind::Break(_) => return None,
  };
  let slots = if lexical == Live::EMPTY {
    *slots
  } else {
    *slots | (lexical & captures(prefix))
  };
  let nested = prefix.iter().fold(open, |registers, stmt| {
    registers | crate::ir::explicit_closes(stmt, in_iteration)
  });
  // A later CLOSE in the enclosing scope may still list these slots as
  // potential captures. Only live register values can cross this boundary.
  let outside = nested | before(prefix, Live::EMPTY, on_break) | *live_after;
  if slots == Live::EMPTY || slots & outside != Live::EMPTY {
    return None;
  }
  let slots_end = (0..256).rfind(|&slot| slots.contains(slot)).unwrap() + 1;
  let Some(capture) = prefix
    .iter()
    .position(|stmt| new_captures(stmt) & slots != Live::EMPTY)
  else {
    return None;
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
            false,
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
    // An adjacent group of captures can stand alone when it begins at
    // the close base. A lower initializer can belong to the same block.
    (matches!(position, ClosePosition::Function)
      && slots.contains(*base)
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
    return None;
  };
  // A coalesced nil write can declare an uncaptured local below the
  // captured bindings. Its scope still starts at the original CLOSE base.
  let leading = nil_prefix
    .filter(|&(index, bindings)| index + 1 == start && bindings & (slots | outside) == Live::EMPTY);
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
    return None;
  }
  Some(CloseScopePlan {
    start,
    close,
    slots,
    leading: leading.map(|(_, bindings)| bindings),
    declarations,
    prepared,
    in_iteration,
  })
}

impl CloseScopePlan {
  fn apply(self, body: &mut Vec<Stmt>, optimization: OptimizationLevel) {
    let Self {
      start,
      close,
      slots,
      leading,
      declarations,
      prepared,
      in_iteration,
    } = self;
    let mut local: Vec<_> = body.drain(start..close).collect();
    let mut declarations: Vec<_> = leading
      .map(|bindings| (0, bindings))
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
      if optimization == OptimizationLevel::Roundtrip
        && end == LocalScopeEnd::Shared
        && suffix.first().and_then(Stmt::local_initializer) == Some(bindings)
      {
        // An uncaptured binding can still occupy a slot below another
        // declaration sharing the same close.
        if let Some(Stmt::Set(_, values)) = suffix.first_mut() {
          if let [value @ (K(_) | Bool(_) | Nil)] = values.as_mut_slice() {
            *value = RetainedInitializer(Box::new(std::mem::replace(value, Nil)));
          }
        }
      }
      local.push(Stmt::Locals(bindings, suffix, end));
    }
    body[start] = local.pop().unwrap();
  }
}

fn scope_branch(
  body: &mut Vec<Stmt>,
  open: Live,
  iteration: Option<IterationScope>,
  settings: &Simplification<'_>,
) {
  if let Some(scope) = iteration {
    scope_closes(
      body,
      open | scope.reserved,
      ClosePosition::Iteration(scope),
      settings,
    );
  } else {
    scope_closes(body, open, ClosePosition::BeforeEnd, settings);
    scope_closes(body, open, ClosePosition::BranchEnd, settings);
  }
  let Some((
    Stmt::Close {
      slots,
      base,
      live_after,
      kind,
      ..
    },
    prefix,
  )) = body.split_last()
  else {
    return;
  };
  if matches!(kind, CloseKind::ReturnJoin) {
    body.pop();
    return;
  }
  // A branch-local binding starts unobserved, is assigned before use,
  // and has no outgoing register value at the join.
  let nested = prefix
    .iter()
    .fold(Live::EMPTY, |m, s| m | crate::ir::closed_slots(s));
  let outside = open | *live_after | nested | before(prefix, Live::EMPTY, Live::ALL);
  let mut private = *slots & !outside;
  if private == Live::EMPTY || crate::ir::has_free_break(prefix) {
    return;
  }
  if settings.optimization == OptimizationLevel::Roundtrip {
    if let Some(initializer @ Stmt::Set(_, values)) = prefix.first() {
      if matches!(values.as_slice(), [RetainedInitializer(value)] if matches!(value.as_ref(), Nil))
      {
        if let Some(group) = initializer.local_initializer() {
          // The nil declaration starts at the close base and includes
          // uncaptured locals that share this scope.
          if group == range(*base, *base + group.count())
            && group & outside == Live::EMPTY
            && private & !group == Live::EMPTY
          {
            private = group;
          }
        }
      }
    }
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

pub(crate) fn restore_retained_initializers(body: &mut [Stmt]) {
  for stmt in body {
    match stmt {
      Stmt::Set(_, values) => {
        for value in values {
          if let RetainedInitializer(inner) = value {
            *value = std::mem::replace(inner.as_mut(), Nil);
          }
        }
      }
      Stmt::Locals(_, block, ..)
      | Stmt::For(_, _, block, _)
      | Stmt::Each(_, _, _, block, _)
      | Stmt::Repeat(block, ..) => restore_retained_initializers(block),
      Stmt::If(_, first, second) | Stmt::While(first, _, second, ..) => {
        restore_retained_initializers(first);
        restore_retained_initializers(second);
      }
      Stmt::ElseIf(arms, tail) => {
        for (_, arm) in arms {
          restore_retained_initializers(arm);
        }
        restore_retained_initializers(tail);
      }
      _ => {}
    }
  }
}

fn adjacent_scope_start(body: &[Stmt], index: usize, base: usize, live: Live) -> Option<usize> {
  let slot = bit(base);
  match &body[index] {
    stmt if stmt.table_destination() == Some(base) && stmt.local_initializer() == Some(slot) => {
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
  }
}

pub(super) fn scope_before_slot_reuse(body: &mut Vec<Stmt>, occupied: Live) {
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
      let start = adjacent_scope_start(body, index, base, live);
      if let Some(start) =
        start.filter(|&start| (occupied_before[start] | live) & slot == Live::EMPTY)
      {
        let scope = body.drain(start..=index).collect();
        body.insert(start, Stmt::locals(slot, scope));
        index = start;
      }
    }
    let stmt = &body[index];
    live = live_in(stmt, live, Live::ALL);
    next_base = operand_frame_base(stmt);
  }
}

// A for loop's three hidden controls start above its enclosing locals.
// A later loop with a lower base can reuse a suffix of those local slots.
pub(super) fn scope_reused_loop_slots(body: &mut Vec<Stmt>, occupied: Live) {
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

pub(super) fn prune_unused_closes(body: &mut Vec<Stmt>, cells: Live) {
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
}

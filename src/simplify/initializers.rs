//! Recover lexical declarations from first writes to private registers.

mod captures;

use super::frame_scopes::RecoverFrameScopes;
use super::liveness::{before, live_in, reads};
use super::scopes::{scope_before_slot_reuse, scope_reused_loop_slots};
use crate::ir::{negate, Expr, LocalScopeEnd, Stmt};
use crate::pass::{Plan, Transform};
use crate::registers::{slot, Registers as Live};
pub(crate) use captures::captures_reusing_branch_slots;
use captures::PlanDeferredCapture;
use Expr::*;

#[derive(Clone, Copy)]
pub(crate) struct ScopeReservations {
  pub entry: Live,
  pub nil: Live,
  pub copied_results: Live,
  pub captured: Live,
  pub keep_nil_declarations: bool,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
  Arm,
  Iterator,
  ConditionalLoop,
}

#[derive(Clone, Copy, Default)]
struct SuffixFacts {
  used: Live,
  surviving_values: Live,
  live: Live,
  next_nil_group: Live,
  later_nil: Live,
  later_nested_nil: Live,
}

impl SuffixFacts {
  fn analyze(body: &[Stmt], nested_nil_slots: Live) -> Vec<Self> {
    let mut facts = Self::default();
    body
      .iter()
      .rev()
      .map(|statement| {
        let after = facts;
        facts.include(statement, nested_nil_slots);
        after
      })
      .collect()
  }

  fn include(&mut self, statement: &Stmt, nested_nil_slots: Live) {
    let initializer = statement.local_initializer().unwrap_or(Live::EMPTY);
    let nil = match statement {
      Stmt::Set(_, values) if matches!(values.as_slice(), [Nil]) => initializer,
      _ => Live::EMPTY,
    };
    self.next_nil_group = if nil.count() > 1 { nil } else { Live::EMPTY };
    let used = statement.free_registers();
    self.used |= used;
    // A nested scope can reuse the slot before the later nil declaration
    // if it has no read of the incoming value.
    let incoming_reads = match statement {
      Stmt::If(..) | Stmt::ElseIf(..) | Stmt::For(..) | Stmt::Each(..) => {
        live_in(statement, Live::EMPTY, Live::EMPTY)
      }
      _ => used,
    };
    self.later_nil = (self.later_nil & !incoming_reads) | nil;
    self.later_nested_nil = (self.later_nested_nil & !incoming_reads)
      | nested_nil_declarations(statement, nested_nil_slots & !(incoming_reads | self.live));
    self.surviving_values = (self.surviving_values | used) & !initializer;
    self.live = live_in(statement, self.live, Live::EMPTY);
  }

  fn reusable_nils(self) -> Live {
    self.later_nil | self.later_nested_nil
  }
}

pub(crate) fn scope_initializers(
  body: &mut Vec<Stmt>,
  mut earlier: Live,
  reservations: ScopeReservations,
) {
  let occupied = earlier | reservations.captured;
  let suffix = SuffixFacts::analyze(body, reservations.nil & !reservations.entry);
  for (statement, after) in body.iter_mut().zip(suffix.into_iter().rev()) {
    scope_statement(statement, earlier, after, reservations);
    if reservations.keep_nil_declarations {
      if let Some(plan) = (PlanDeferredCapture {
        captured: reservations.captured,
      })
      .plan(statement)
      {
        plan.apply(statement);
      }
      release_before_reloaded_arms(statement);
    }
    // A declaration inside a nested block releases its slot when it ends.
    earlier |= statement.free_registers();
  }
  RecoverFrameScopes {
    occupied,
    roundtrip: reservations.keep_nil_declarations,
  }
  .apply(body);
  if reservations.keep_nil_declarations {
    scope_before_slot_reuse(body, occupied);
  }
  scope_reused_loop_slots(body, occupied);
}

fn release_before_reloaded_arms(statement: &mut Stmt) {
  let Stmt::Locals(slots, body, end) = statement else {
    return;
  };
  if *end == LocalScopeEnd::BeforeReuse {
    return;
  }
  let [Stmt::Set(target, values), Stmt::If(test, yes, no)] = body.as_mut_slice() else {
    return;
  };
  let ([Reg(register)], [value @ Field(receiver, key)]) = (target.as_slice(), values.as_slice())
  else {
    return;
  };
  if *slots != slot(*register)
    || !matches!((receiver.as_ref(), key.as_ref()), (Global(_) | Up(_), K(_)))
  {
    return;
  }
  let matches_test = |test: &Expr| matches!(test, Reg(r) | RetainedLocal(r) if r==register);
  let predicate = if matches_test(test) {
    value.clone()
  } else if matches!(test,Unary(crate::ir::UnaryOp::Not | crate::ir::UnaryOp::MaterializedNot,inner) if matches_test(inner))
  {
    negate(value.clone())
  } else {
    return;
  };
  let reload = |arm: &[Stmt]| {
    let first = match arm {
      [Stmt::Locals(bound, inner, ..)] if bound.contains(*register) => inner.first(),
      _ => arm.first(),
    };
    match first {
      Some(Stmt::Set(to, from)) => match (to.as_slice(), from.as_slice()) {
        ([Reg(dst)], [Global(index)]) if dst == register => Some(*index),
        _ => None,
      },
      _ => None,
    }
  };
  let Some(reloads) = reload(yes) else {
    return;
  };
  if reload(no) != Some(reloads) {
    return;
  }
  let overwrite = |arm: &mut Vec<Stmt>| {
    let existing = matches!(arm.as_slice(), [Stmt::Locals(bound,..)] if bound.contains(*register));
    let mut arm = std::mem::take(arm);
    if !existing {
      arm = vec![Stmt::locals(*slots, arm)];
    }
    arm
  };
  *statement = Stmt::If(predicate, overwrite(yes), overwrite(no));
}

fn scope_statement(
  statement: &mut Stmt,
  earlier: Live,
  after: SuffixFacts,
  reservations: ScopeReservations,
) {
  let live = earlier | after.live;
  match statement {
    Stmt::For(first, bounds, body, captures) => scope_iterator(
      body,
      live | reads(bounds) | Live::below(*first + 1),
      after.reusable_nils(),
      captures.reusable,
      reservations,
    ),
    Stmt::Each(first, count, iter, body, captures) => scope_iterator(
      body,
      live | reads(iter) | Live::below(*first + *count),
      after.reusable_nils(),
      captures.reusable,
      reservations,
    ),
    Stmt::Locals(slots, body, end) => {
      let later = if reservations.keep_nil_declarations {
        // Later scopes can reuse higher slots once this scope closes.
        // Writes to enclosing slots still belong to their outer bindings.
        let enclosing = slots.iter().next().map_or(Live::ALL, Live::below);
        after.live | (after.used & enclosing)
      } else {
        after.used
      };
      if reservations.keep_nil_declarations && *end == LocalScopeEnd::Inferred {
        scope_capture_initializers(slots, body, earlier | later, reservations.captured);
      }
      scope_suffix(body, earlier | later | *slots, ScopeKind::Arm, reservations);
    }
    Stmt::If(test, yes, no) => scope_if_arms(yes, no, live | test.reads(), after, reservations),
    Stmt::ElseIf(arms, tail) => scope_ladder(arms, tail, live, reservations),
    Stmt::While(setup, test, body, ..) => {
      scope_while(setup, test, body, earlier, after, reservations)
    }
    Stmt::Repeat(body, test, _, base) => scope_repeat(body, test, base, live, reservations),
    _ => {}
  }
}

fn scope_capture_initializers(
  scope: &mut Live,
  body: &mut Vec<Stmt>,
  mut seen: Live,
  captured: Live,
) {
  if scope.count() < 2
    || *scope & !captured != Live::EMPTY
    || body.first().and_then(Stmt::local_initializer) == Some(*scope)
  {
    return;
  }
  let first = scope.iter().next().unwrap();
  seen &= !*scope;
  let lower = body
    .first()
    .and_then(|stmt| {
      let initialized = stmt.local_initializer()?;
      let Stmt::Set(_, values) = stmt else {
        return None;
      };
      let [Call(_, _, base) | Method(_, _, _, base)] = values.as_slice() else {
        return None;
      };
      (*base < first
        && initialized == crate::registers::range(*base, first)
        && initialized & seen == Live::EMPTY)
        .then_some(initialized)
    })
    .unwrap_or(Live::EMPTY);
  let starts_with_private_receiver = matches!(
    body.first(),
    Some(Stmt::Set(_, values))
      if matches!(values.as_slice(), [Global(_) | Up(_)])
        || matches!(values.as_slice(), [Method(receiver, _, _, base)]
          if *base == first && matches!(receiver.as_ref(), Global(_) | Up(_) | Call(..) | Method(..)))
  );
  if lower == Live::EMPTY
    && *scope == crate::registers::range(first, first + scope.count())
    && !starts_with_private_receiver
  {
    return;
  }
  let mut pending = *scope;
  let mut declarations = Vec::new();
  for (index, statement) in body.iter().enumerate() {
    if let Some(frame) = statement.local_initializer() {
      let start = frame.iter().next().unwrap();
      if (start >= first || index == 0 && frame == lower)
        && frame == crate::registers::range(start, start + frame.count())
        && (frame & pending != Live::EMPTY || frame == lower)
        && frame & seen == Live::EMPTY
      {
        pending &= !frame;
        declarations.push((index, frame));
      }
    }
    let used = statement.free_registers();
    if used & pending != Live::EMPTY {
      return;
    }
    seen |= used;
    if pending == Live::EMPTY {
      break;
    }
  }
  if pending != Live::EMPTY {
    return;
  }
  let [(0, first), rest @ ..] = declarations.as_slice() else {
    return;
  };
  // Bind each initializer at its original position. The nested
  // declarations stay in scope through the same closing boundary.
  *scope = *first;
  for (index, frame) in rest.iter().rev() {
    let suffix = body.split_off(*index);
    body.push(Stmt::Locals(*frame, suffix, LocalScopeEnd::Shared));
  }
}

fn scope_iterator(
  body: &mut Vec<Stmt>,
  outside: Live,
  later_nil: Live,
  reusable_captures: Live,
  reservations: ScopeReservations,
) {
  // The iterator's controls and inputs already occupy the lower slots.
  // A later nil declaration can reuse a private slot after iteration ends.
  let outside = outside & !reusable_captures;
  let reusable = later_nil & !(outside | reservations.entry | reservations.captured);
  let reservations = ScopeReservations {
    nil: reservations.nil & !reusable,
    captured: reservations.captured & !reusable_captures,
    ..reservations
  };
  scope_suffix(body, outside, ScopeKind::Iterator, reservations);
}

fn scope_suffix(
  body: &mut Vec<Stmt>,
  outside: Live,
  kind: ScopeKind,
  reservations: ScopeReservations,
) {
  scope_initializers(body, outside, reservations);
  apply_declarations(body, plan_declarations(body, outside, kind, reservations));
}

fn apply_declarations(body: &mut Vec<Stmt>, declarations: Vec<(usize, Live)>) {
  for (index, slots) in declarations.into_iter().rev() {
    let suffix = body.split_off(index);
    body.push(Stmt::locals(slots, suffix));
  }
}

fn plan_declarations(
  body: &[Stmt],
  outside: Live,
  kind: ScopeKind,
  reservations: ScopeReservations,
) -> Vec<(usize, Live)> {
  let reserved = match kind {
    ScopeKind::Iterator => Live::EMPTY,
    ScopeKind::Arm => {
      let private = reservations.nil & !(outside | reservations.entry | reservations.captured);
      reservations.nil & !iterator_nil_updates(body, private)
    }
    ScopeKind::ConditionalLoop => reservations.nil,
  };
  let mut seen = outside;
  body
    .iter()
    .enumerate()
    .filter_map(|(index, statement)| {
      let local = statement.local_initializer().filter(|slots| {
        *slots & seen == Live::EMPTY
          && (*slots & reserved == Live::EMPTY
            || can_reuse_reserved_slots(statement, body.get(index + 1), kind, reservations))
          && (index == 0
            || slots.count() == 1
            || kind == ScopeKind::Arm
            || *slots & reservations.copied_results == Live::EMPTY)
      });
      seen |= statement.free_registers();
      local.map(|slots| (index, slots))
    })
    .collect()
}

fn iterator_nil_updates(body: &[Stmt], mut candidates: Live) -> Live {
  let mut updates = Live::EMPTY;
  for (index, statement) in body.iter().enumerate() {
    if candidates == Live::EMPTY {
      break;
    }
    let first_value = match statement {
      Stmt::Set(to, from) => match (to.as_slice(), from.as_slice()) {
        ([Reg(register)], [K(_) | Bool(_)]) if candidates.contains(*register) => Some(*register),
        _ => None,
      },
      _ => None,
    };
    if let Some(register) = first_value {
      let reset = slot(register);
      if let [Stmt::For(first, _, iteration, _) | Stmt::Each(first, _, _, iteration, _), rest @ ..] =
        &body[index + 1..]
      {
        // These controls allocate above the initialized local. The nil
        // write updates that same binding if the suffix reads it after the loop.
        if first.checked_sub(3) == Some(register + 1)
          && before(rest, Live::EMPTY, Live::EMPTY).contains(register)
          && writes_nil(iteration, register)
        {
          updates |= reset;
        }
      }
    }
    candidates &= !statement.free_registers();
  }
  updates
}

fn writes_nil(body: &[Stmt], register: usize) -> bool {
  body.iter().any(|statement| match statement {
    Stmt::Set(to, from) => matches!((to.as_slice(), from.as_slice()),
      ([Reg(dst) | RetainedLocal(dst)], [Nil]) if *dst == register),
    Stmt::If(_, yes, no) => writes_nil(yes, register) || writes_nil(no, register),
    Stmt::ElseIf(arms, tail) => {
      writes_nil(tail, register) || arms.iter().any(|(_, arm)| writes_nil(arm, register))
    }
    Stmt::Locals(slots, body, _) if !slots.contains(register) => writes_nil(body, register),
    _ => false,
  })
}

fn can_reuse_reserved_slots(
  statement: &Stmt,
  following: Option<&Stmt>,
  kind: ScopeKind,
  reservations: ScopeReservations,
) -> bool {
  let Stmt::Set(targets, values) = statement else {
    return false;
  };
  match values.as_slice() {
    [Nil] => {
      (kind == ScopeKind::Arm
        || (kind == ScopeKind::ConditionalLoop && reservations.keep_nil_declarations))
        && (targets.len() > 1 || reservations.keep_nil_declarations)
    }
    // Direct results can declare locals at the call's temporary slots.
    [Call(_, _, base) | Method(_, _, _, base)] => targets
      .iter()
      .enumerate()
      .all(|(i, to)| matches!(to, Reg(r) if *r == *base + i)),
    [Binary("..", first, ..)] if kind == ScopeKind::Arm && reservations.keep_nil_declarations => {
      let ([Reg(register)], Some(Stmt::Set(next, values))) = (targets.as_slice(), following) else {
        return false;
      };
      // The first concatenation consumes the call's frame. Its result
      // stays local to this arm for the following update to a lower slot.
      matches!(first.as_ref(), Call(_, _, base) | Method(_, _, _, base) if base == register)
        && matches!((next.as_slice(), values.as_slice()), ([Reg(target)], [Binary("..", left, ..)])
          if target < register && matches!(left.as_ref(), Reg(slot) | RetainedLocal(slot) if slot == register))
    }
    _ => false,
  }
}

fn nil_initializers(body: &[Stmt]) -> Live {
  if let [Stmt::If(_, yes, no)] = body {
    return nil_initializers(yes) | nil_initializers(no);
  }
  body
    .iter()
    .filter_map(|statement| match statement {
      Stmt::Set(_, values) if matches!(values.as_slice(), [Nil]) => statement.local_initializer(),
      _ => None,
    })
    .fold(Live::EMPTY, |slots, initialized| slots | initialized)
}

fn nested_nil_declarations(statement: &Stmt, slots: Live) -> Live {
  if slots == Live::EMPTY {
    return Live::EMPTY;
  }
  match statement {
    Stmt::If(_, yes, no) => first_nested_nils(yes, slots) | first_nested_nils(no, slots),
    Stmt::ElseIf(arms, tail) => arms
      .iter()
      .fold(first_nested_nils(tail, slots), |found, (_, arm)| {
        found | first_nested_nils(arm, slots)
      }),
    Stmt::For(first, _, body, _) => first_nested_nils(body, slots & !Live::below(*first + 1)),
    Stmt::Each(first, count, _, body, _) => {
      first_nested_nils(body, slots & !Live::below(*first + *count))
    }
    _ => Live::EMPTY,
  }
}

fn first_nested_nils(body: &[Stmt], slots: Live) -> Live {
  let mut live = Live::EMPTY;
  let mut declarations = Live::EMPTY;
  for statement in body.iter().rev() {
    let introduced = match statement {
      Stmt::Set(_, values) if matches!(values.as_slice(), [Nil]) => {
        statement.local_initializer().unwrap_or(Live::EMPTY)
      }
      Stmt::Locals(locals, body, _) => first_nested_nils(body, slots & !(*locals | live)),
      _ => nested_nil_declarations(statement, slots & !live),
    };
    declarations = (declarations & !statement.free_registers()) | (introduced & slots);
    live = live_in(statement, live, Live::EMPTY);
  }
  declarations
}

fn scope_if_arms(
  yes: &mut Vec<Stmt>,
  no: &mut Vec<Stmt>,
  outside: Live,
  after: SuffixFacts,
  reservations: ScopeReservations,
) {
  let yes_inputs = before(yes, Live::EMPTY, Live::EMPTY);
  let no_inputs = before(no, Live::EMPTY, Live::EMPTY);
  let independent = !(after.live | yes_inputs | no_inputs);
  let yes_captured_calls = private_call_bindings(yes, independent, reservations);
  let no_captured_calls = private_call_bindings(no, independent, reservations);
  let yes_nil = nil_initializers(yes);
  let no_nil = nil_initializers(no);
  // The following nil declaration can reuse a temporary for an unused read.
  let field_read_slots = |arm: &[Stmt], sibling: &[Stmt]| match arm {
    [statement @ Stmt::Set(_, values)]
      if sibling.is_empty() && matches!(values.as_slice(), [Field(..)]) =>
    {
      statement.local_initializer().unwrap_or(Live::EMPTY) & after.next_nil_group
    }
    _ => Live::EMPTY,
  };
  // A later declaration can reuse a slot that is private to this arm.
  let reusable = after.reusable_nils();
  let yes_reuse = field_read_slots(yes, no) | reusable;
  let no_reuse = field_read_slots(no, yes) | reusable;
  scope_arm(
    yes,
    (outside | no_inputs) & !yes_captured_calls,
    no_nil,
    yes_reuse,
    reservations,
  );
  scope_arm(
    no,
    (outside | yes_inputs) & !no_captured_calls,
    yes_nil,
    no_reuse,
    reservations,
  );
}

fn private_call_bindings(
  body: &[Stmt],
  independent: Live,
  reservations: ScopeReservations,
) -> Live {
  if !reservations.keep_nil_declarations || independent & reservations.captured == Live::EMPTY {
    return Live::EMPTY;
  }
  let mut unused = independent;
  let captured = super::captures(body) & reservations.captured;
  let mut released = Live::EMPTY;
  for statement in body {
    if let Stmt::Set(targets, values) = statement {
      if let [Call(_, _, base) | Method(_, _, _, base)] = values.as_slice() {
        let frame = crate::registers::range(*base, *base + targets.len());
        if statement.local_initializer() == Some(frame)
          && frame & unused == frame
          && frame & captured != Live::EMPTY
        {
          released |= frame;
        }
      }
    }
    unused &= !statement.free_registers();
  }
  released
}

fn scope_ladder(
  arms: &mut [(Expr, Vec<Stmt>)],
  tail: &mut Vec<Stmt>,
  mut earlier: Live,
  reservations: ScopeReservations,
) {
  let mut later = before(tail, Live::EMPTY, Live::EMPTY);
  let mut siblings = Vec::with_capacity(arms.len());
  let mut sibling_nil = nil_initializers(tail);
  for (test, arm) in arms.iter().rev() {
    siblings.push(later);
    sibling_nil |= nil_initializers(arm);
    later |= before(arm, Live::EMPTY, Live::EMPTY);
    earlier |= test.reads();
  }
  for ((_, arm), later) in arms.iter_mut().zip(siblings.into_iter().rev()) {
    let inputs = before(arm, Live::EMPTY, Live::EMPTY);
    scope_arm(arm, earlier | later, sibling_nil, Live::EMPTY, reservations);
    earlier |= inputs;
  }
  scope_arm(tail, earlier, sibling_nil, Live::EMPTY, reservations);
}

fn scope_arm(
  body: &mut Vec<Stmt>,
  outside: Live,
  sibling_nil: Live,
  reusable: Live,
  reservations: ScopeReservations,
) {
  let sibling_only = sibling_nil & !nil_initializers(body);
  let reservations = ScopeReservations {
    nil: reservations.nil & !(sibling_only | reusable),
    ..reservations
  };
  scope_suffix(body, outside, ScopeKind::Arm, reservations);
}

fn scope_while(
  setup: &mut Vec<Stmt>,
  test: &mut Expr,
  body: &mut Vec<Stmt>,
  earlier: Live,
  after: SuffixFacts,
  reservations: ScopeReservations,
) {
  let inputs = setup.iter().fold(test.reads(), |inputs, statement| {
    inputs | statement.free_registers()
  });
  scope_suffix(
    body,
    earlier | after.live | inputs,
    ScopeKind::ConditionalLoop,
    reservations,
  );
  let released = match setup.as_slice() {
    [statement @ Stmt::Set(targets, values)]
      if reservations.keep_nil_declarations && targets.len() > 1 =>
    {
      match values.as_slice() {
        [Call(_, _, base) | Method(_, _, _, base)] => statement
          .local_initializer()
          .filter(|frame| *frame == crate::registers::range(*base, *base + targets.len()))
          .filter(|frame| *frame & test.reads() != Live::EMPTY)
          .filter(|frame| *frame & (earlier | after.live | reservations.captured) == Live::EMPTY)
          .unwrap_or(Live::EMPTY),
        _ => Live::EMPTY,
      }
    }
    _ => Live::EMPTY,
  };
  // Direct results are fresh locals at the loop's call frame. Later
  // statements can allocate these slots again once the loop has exited.
  let outside = (earlier | after.surviving_values | reservations.nil) & !released;
  let declarations = plan_declarations(setup, outside, ScopeKind::ConditionalLoop, reservations);
  if setup.is_empty() || (declarations.is_empty() && !matches!(test, Bool(true))) {
    return;
  }
  // Each declaration starts at its initializer and spans the rest of the iteration.
  let mut iteration = std::mem::take(setup);
  let condition = std::mem::replace(test, Bool(true));
  if !matches!(condition, Bool(true)) {
    iteration.push(Stmt::If(negate(condition), vec![Stmt::Break], vec![]));
  }
  iteration.append(body);
  apply_declarations(&mut iteration, declarations);
  *body = iteration;
}

fn scope_repeat(
  body: &mut Vec<Stmt>,
  test: &Expr,
  base: &mut Option<usize>,
  outside: Live,
  reservations: ScopeReservations,
) {
  if let (None, Reg(register)) = (*base, test) {
    let tested = slot(*register);
    // The initializer runs before every test. A private binding can stay
    // inside the repeat, including the until expression that reads it.
    if tested & (outside | reservations.nil | reservations.captured) == Live::EMPTY
      && body.first().and_then(Stmt::local_initializer) == Some(tested)
    {
      *base = Some(*register + 1);
    }
  }
  let inputs = test.reads() & !base.map_or(Live::EMPTY, Live::below);
  scope_suffix(
    body,
    outside | inputs,
    ScopeKind::ConditionalLoop,
    reservations,
  );
}

pub(crate) fn count_scoped_nil(body: &[Stmt], counts: &mut [usize; 256]) {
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

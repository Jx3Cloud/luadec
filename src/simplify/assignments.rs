//! Recover assignments and preserve the order of staged operands and stores.

use super::allocation::{following_call_at, guard_call_at};
use super::{live_in, reads, simplify, Simplification};
use crate::func::Constant;
use crate::ir::{Expr, LocalScopeEnd, Stmt};
use crate::pass::Plan;
use crate::registers::{range, slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use std::collections::HashSet;
use Expr::*;

pub(super) struct RecoveredAssignment {
  pub start: usize,
  pub statement: Stmt,
  pub call_result_base: Option<usize>,
}

pub(super) struct PlanStagedAssignment<'settings, 'constants> {
  pub live_in: Live,
  pub following_call_base: Option<usize>,
  pub settings: &'settings Simplification<'constants>,
}

impl Plan<(&[Stmt], &[(Stmt, Live)])> for PlanStagedAssignment<'_, '_> {
  type Output = Option<RecoveredAssignment>;

  fn plan(&self, (prefix, suffix): (&[Stmt], &[(Stmt, Live)])) -> Self::Output {
    let Self {
      live_in: live,
      following_call_base,
      settings,
    } = *self;
    let assignment = staged_indexed_assignment(prefix, suffix, live, settings)
      .or_else(|| staged_assignment(prefix, live, settings.optimization))
      .or_else(|| staged_nonlocal_assignment(prefix, live));
    if let Some((start, statement)) = assignment {
      return Some(RecoveredAssignment {
        start,
        statement,
        call_result_base: None,
      });
    }
    if let Some((start, statement, base)) =
      staged_field_assignment(prefix, suffix, live, settings, following_call_base, false)
    {
      return Some(RecoveredAssignment {
        start,
        statement,
        call_result_base: Some(base),
      });
    }
    staged_local_field_pair(prefix, suffix, live, settings.cells).map(|(start, statement)| {
      RecoveredAssignment {
        start,
        statement,
        call_result_base: None,
      }
    })
  }
}

pub(super) fn recover_final_field_assignment(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
) {
  // The earlier sweep keeps call slots visible to neighbouring assignments.
  // A final store can use them after the other rewrites have converged.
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
}

// Lua creates the closure before SETTABLE reads the receiver and key.
// A literal key or a local key below the closure's result can still use
// that ordering. An explicit cell or computed operand needs its own read.
pub(super) fn store_field_function(
  stmt: &mut Stmt,
  temp: usize,
  value: &Expr,
  cells: Live,
) -> bool {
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

pub(super) fn copied_results(stmt: &Stmt, base: usize, count: usize) -> Option<&[Expr]> {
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

pub(super) fn is_staged_result(body: &[Stmt], result: usize, roundtrip: bool) -> bool {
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
fn staged_assignment(
  body: &[Stmt],
  live: Live,
  optimization: OptimizationLevel,
) -> Option<(usize, Stmt)> {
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
    if let Some((start, values)) = staged_nil_padding(before_copies, *base, copied, temps) {
      return Some((start, Stmt::Set(targets, values)));
    }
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
      if optimization == OptimizationLevel::Roundtrip
        && matches!(values.last(), Some(Reg(_) | RetainedLocal(_)))
        && values
          .iter()
          .all(|value| matches!(value, Reg(_) | RetainedLocal(_) | Nil))
      {
        // A parallel assignment would write the final local directly.
        // Staging the copies in a local scope preserves the original moves.
        let registers = *base..*base + copied;
        let mut statements = vec![Stmt::Set(registers.clone().map(Reg).collect(), values)];
        statements.extend(
          targets
            .into_iter()
            .zip(registers)
            .rev()
            .map(|(target, source)| {
              let (Reg(slot) | RetainedLocal(slot)) = target else {
                unreachable!()
              };
              Stmt::Set(vec![RetainedLocal(slot)], vec![Reg(source)])
            }),
        );
        return Some((
          start,
          Stmt::Locals(temps, statements, LocalScopeEnd::BeforeReuse),
        ));
      }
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

fn staged_nil_padding(
  producers: &[Stmt],
  base: usize,
  count: usize,
  frame: Live,
) -> Option<(usize, Vec<Expr>)> {
  let Stmt::Set(_, final_values) = producers.last()? else {
    return None;
  };
  if !matches!(final_values.as_slice(), [Nil])
    && !matches!(final_values.as_slice(), [RetainedInitializer(value)] if matches!(value.as_ref(), Nil))
  {
    return None;
  }
  let (start, mut values) = staged_assignment_values(producers, base, count, false, None)?;
  if reads(&values) & frame != Live::EMPTY {
    return None;
  }
  use_assignment_padding(&mut values, count);
  Some((start, values))
}

// These statements can use Lua's existing registers and RK operands.
// A cell access or an expression that needs a temporary ends the scan.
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

pub(super) fn single_store(stmt: &Stmt) -> Option<(&Expr, &Expr)> {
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
pub(crate) fn assignment_constants_in_order(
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
    let value = if let RetainedInitializer(literal) = value {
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
          // A runtime choice joins in a register even when its fallback
          // is a literal that would fit directly in SETTABLE on its own.
          Some(Binary("and" | "or", left, ..)) => !matches!(&**left, K(_) | Nil | Bool(_)),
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

pub(super) fn assignment_setup_start(body: &[Stmt], base: usize) -> usize {
  body
    .iter()
    .rposition(|stmt| match stmt {
      Stmt::Set(to, _) => !to
        .iter()
        .all(|target| matches!(target, Reg(reg) if *reg >= base)),
      Stmt::List(table, ..) => *table < base,
      _ => true,
    })
    .map_or(0, |index| index + 1)
}

fn simplify_assignment_setup(
  body: &[Stmt],
  base: usize,
  outputs: Live,
  final_value: Option<(usize, &Expr)>,
  captured: Live,
  constants: &[Constant],
) -> Vec<Stmt> {
  let mut setup: Vec<_> = body
    .iter()
    .map(|stmt| match stmt {
      Stmt::Set(to, from) => Stmt::Set(to.clone(), from.clone()),
      Stmt::List(table, offset, values) => Stmt::List(*table, *offset, values.clone()),
      _ => unreachable!(),
    })
    .collect();
  if let Some((slot, value)) = final_value {
    setup.push(Stmt::Set(vec![Reg(slot)], vec![value.clone()]));
  }
  if !setup.is_empty() {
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

fn assignment_setup_writes(setup: &[Stmt]) -> Live {
  setup.iter().fold(Live::EMPTY, |slots, stmt| {
    slots
      | match stmt {
        Stmt::Set(to, _) => reads(to),
        Stmt::List(table, ..) => bit(*table),
        _ => unreachable!(),
      }
  })
}

struct PlanDirectLocalOperand<'a> {
  base: usize,
  staged_count: usize,
  live: Live,
  captured: Live,
  constants: &'a [Constant],
}

impl Plan<(&[Stmt], &Expr)> for PlanDirectLocalOperand<'_> {
  type Output = Option<(usize, Vec<Expr>)>;

  fn plan(&self, (body, value): (&[Stmt], &Expr)) -> Self::Output {
    let start = assignment_setup_start(body, self.base);
    let setup = &body[start..];
    let output = self.base + self.staged_count;
    let writes = assignment_setup_writes(setup) | bit(output);
    if writes & (self.live | self.captured) != Live::EMPTY || value.reads() & writes == Live::EMPTY
    {
      return None;
    }
    // The last RHS assigns straight to a local. Give the setup
    // simplifier a temporary output so it can fold that value's
    // producers while keeping the other RHS values available.
    let normalized = simplify_assignment_setup(
      setup,
      self.base,
      range(self.base, output + 1),
      Some((output, value)),
      self.captured,
      self.constants,
    );
    let (0, values) =
      staged_assignment_values(&normalized, self.base, self.staged_count + 1, false, None)?
    else {
      return None;
    };
    (reads(&values) & writes == Live::EMPTY).then_some((start, values))
  }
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

pub(crate) fn retained_staged_stores(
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

pub(crate) fn parallel_assignment(
  body: &[Stmt],
  first_temporary: usize,
  entry_parameters: Option<usize>,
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
  let may_omit_initial_nil = entry_parameters.is_some() && first_temporary == base;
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
        || matches!(stmt, Stmt::List(..))
    }) {
      return None;
    }
    let written = assignment_setup_writes(setup);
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
      None,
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
  let unchanged_parameter = Reg(0);
  let staged = operands(before_stores, targets.last().copied(), Live::EMPTY).or_else(|| {
    let parameters = entry_parameters?;
    if parameters == 0
      || first_temporary != base
      || staged_count < 2
      || !targets.iter().all(|target| matches!(target, Up(_)))
    {
      return None;
    }
    let (0, mut values) = staged_assignment_values(before_stores, base, staged_count, false, None)?
    else {
      return None;
    };
    if !values
      .iter()
      .all(|value| matches!(value, Reg(source) | RetainedLocal(source) if *source < parameters))
    {
      return None;
    }
    // A final parameter assigned to itself emits no store. It still
    // makes Lua stage all the preceding values and intern their upvalues
    // from left to right before storing them in reverse order.
    targets.push(&unchanged_parameter);
    values.push(unchanged_parameter.clone());
    Some((0, values))
  });
  let (producer, values) = if let Some((producer, mut values)) = staged {
    // The compiler stores the padded values from registers. Supplying
    // an explicit last nil could instead make the final SETTABLE use RK.
    use_assignment_padding(&mut values, staged_count);
    (producer, values)
  } else {
    let (last, before_last) = before_stores.split_last()?;
    let (target, value) = single_store(last)?;
    if !valid_staged_target(target, base, first_temporary) || matches!(value, Varargs | Spread(_)) {
      return None;
    }
    let staged = match operands(before_last, None, value.reads()) {
      Some((producer, mut values)) => {
        if matches!(values.last(), Some(Spread(_))) {
          return None;
        }
        values.push(value.clone());
        (producer, values)
      }
      None if matches!(target, Reg(slot) if *slot < first_temporary) => {
        let (live, captured) = *registers_at_end;
        PlanDirectLocalOperand {
          base,
          staged_count,
          live,
          captured,
          constants,
        }
        .plan((before_last, value))?
      }
      None => return None,
    };
    targets.push(target);
    staged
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
    None,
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
  Some((setup_start, Stmt::Set(targets, values)))
}

fn use_assignment_padding(values: &mut Vec<Expr>, count: usize) {
  while values.len() > 1 && matches!(values.last(), Some(Nil)) {
    values.pop();
  }
  if values.len() < count {
    if let Some(last @ (Call(..) | Method(..) | Varargs)) = values.last_mut() {
      *last = SingleResult(Box::new(std::mem::replace(last, Nil)));
    }
  }
  if matches!(values.as_slice(), [Nil]) && count > 1 {
    values[0] = PaddedNil;
  }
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

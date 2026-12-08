//! Evidence that a local's position in the register frame should be retained.
use super::allocation::{
  branch_allocates_at, branch_updates_outer_local_before_call_results, choice_tests_register,
  field_store_before_guarded_call, first_test, following_call_at, following_open_call_at,
  guard_keeps_initializer, locals_below_test_call, lower_rk, uses_only_lower_registers,
};
use super::{closure_destination, is_staged_result, live_in, reads, single_store, Simplification};
use crate::ir::{Expr, Stmt, UnaryOp};
use crate::registers::{slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) fn keeps_nil_group(
  slots: &[Expr],
  next: &Stmt,
  later: &[(Stmt, Live)],
  live: Live,
  cells: Live,
) -> bool {
  // A following branch or adjacent initializer can mark the nil group
  // as a local declaration whose slots affect later register allocation.
  match next {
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
      let terminal = later
        .iter()
        .find(|(stmt, _)| !matches!(stmt, Stmt::Return { values, .. } if values.is_empty()));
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
      // A constant assignment can update the last declared local before
      // the next call allocates its operands immediately above the group.
      let updates_last_before_call = matches!(
        (slots.last(), to.as_slice(), from.as_slice(), later.last()),
        (Some(Reg(last)), [Reg(dst)], [K(_) | Bool(_)], Some((Stmt::Set(_, values), _)))
          if last == dst && matches!(values.as_slice(), [Call(_, _, base) | Method(_, _, _, base)]
            if *base == *last + 1)
      );
      let reserves_next_slot = matches!((slots.last(), to.as_slice(), from.as_slice()),
          (Some(Reg(last)), [Reg(dst)], [K(_) | Bool(_) | RetainedInitializer(_) | Field(..) | Call(..) | Method(..)]) if *dst == *last + 1);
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
        || updates_last_before_call
        || returned_from_group
        || before_branch_results
        || (reserves_next_slot || before_table || before_stored_value || before_copies)
          && slots
            .iter()
            .all(|slot| matches!(slot, Reg(r) if !used.contains(*r)))
    }
    _ => false,
  }
}

pub(super) fn keeps_unread_binding(
  r: &usize,
  value: &Expr,
  remaining: &[Stmt],
  rev: &[(Stmt, Live)],
  settings: &Simplification<'_>,
) -> bool {
  keeps_existing_local(r, value, remaining, settings)
    || keeps_adjacent_declaration(r, value, rev, settings)
    || keeps_initializer_between_effects(r, value, remaining, rev, settings)
    || keeps_initializer_across_branch(r, value, remaining, rev, settings)
}

fn keeps_existing_local(
  r: &usize,
  value: &Expr,
  remaining: &[Stmt],
  settings: &Simplification<'_>,
) -> bool {
  let Simplification {
    loop_outer_slots,
    branch_inputs,
    iterator_values,
    guard_slot,
    predicate_reads,
    ..
  } = *settings;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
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
  // Preserve staged copies until the parallel assignment can be
  // recovered, even when a destination has no later read.
  let assigned_result = matches!(value, Reg(src) if *src > *r
    && is_staged_result(&remaining, *src, keep_unused_initializers));
  // An explicit write to an enclosing local remains part of the
  // roundtrip even when the written value is never read.
  let enclosing = loop_outer_slots | branch_inputs;
  let preserve_local_write = keep_unused_initializers
    && (matches!(value, RetainedLocal(_))
      || enclosing.contains(*r) && matches!(value, K(_) | Bool(_) | Nil)
      || matches!(value, Reg(source) if source > r
        && (enclosing.contains(*r) || predicate_reads.contains(*r) && predicate_reads.contains(*source)))
      || loop_outer_slots.contains(*r)
        && matches!(value, Reg(source) if (iterator_values | branch_inputs).contains(*source)));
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
  reassigns_empty_table || assigned_result || preserve_local_write || clears_local
}

fn next_after_method_receiver<'a>(
  rev: &'a [(Stmt, Live)],
  r: &usize,
  keep_unused_initializers: bool,
) -> Option<&'a Stmt> {
  // The receiver copy from SELF remains until the method call is folded.
  match rev {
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
  }
}

fn keeps_adjacent_declaration(
  r: &usize,
  value: &Expr,
  rev: &[(Stmt, Live)],
  settings: &Simplification<'_>,
) -> bool {
  let Simplification {
    cells,
    try_register_lifetimes,
    ..
  } = *settings;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  let empty_table = matches!(value, Table { fields, .. } if fields.is_empty());
  let preserve_slot =
    matches!(value, K(_) | Bool(_) | Nil) || (keep_unused_initializers && empty_table);
  let following_assignment = next_after_method_receiver(rev, r, keep_unused_initializers);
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
              || matches!(initial, RetainedInitializer(value) if matches!(value.as_ref(), Nil))) =>
        {
          *next == *r + 1
            && to
              .iter()
              .enumerate()
              .all(|(offset, into)| matches!(into, Reg(slot) if *slot == *next + offset))
        }
        (
          [Reg(next)],
          [K(_)
          | Bool(_)
          | Nil
          | RetainedInitializer(_)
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
        ([Global(_) | Up(_)], [Table { base, .. } | Closure { base, .. }]) => *base == *r + 1,
        _ => false,
      },
      Some(Stmt::Call { base, .. }) => keep_unused_initializers && !empty_table && *base == *r + 1,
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
  let initialized_before_assignment = preserve_slot
    && (keep_unused_initializers
      && next_write.is_some_and(|stmt| {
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
  // A terminal scalar write can be an unused local initializer.
  let before_empty_return = keep_unused_initializers
    && matches!(value, K(_) | Bool(_))
    && matches!(following_assignment, Some(Stmt::Return { base: Some(_), values })
      if values.is_empty());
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
  adjacent_local
    || before_field_allocation
    || before_call_reassignment
    || initialized_before_assignment
    || before_empty_return
    || before_iterator_or_results
}

fn keeps_initializer_between_effects(
  r: &usize,
  value: &Expr,
  remaining: &[Stmt],
  rev: &[(Stmt, Live)],
  settings: &Simplification<'_>,
) -> bool {
  let cells = settings.cells;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  // An intervening effect can leave the nil local reserved for
  // the following call even when its initial value is unused.
  let initialized_before_effect = keep_unused_initializers
    && matches!(value, Nil)
    && match rev {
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
  let updates_local_after_call = keep_unused_initializers && matches!(value, K(_) | Bool(_)) && {
    let mut preceding = remaining.iter().rev();
    match preceding.next() {
      Some(Stmt::Call { base, .. }) => *base > *r,
      Some(Stmt::If(test, ..)) => locals_below_test_call(test, preceding.next()).contains(*r),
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
  initialized_before_effect || between_calls || updates_local_after_call || between_field_stores
}

fn keeps_initializer_across_branch(
  r: &usize,
  value: &Expr,
  remaining: &[Stmt],
  rev: &[(Stmt, Live)],
  settings: &Simplification<'_>,
) -> bool {
  let cells = settings.cells;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  let empty_table = matches!(value, Table { fields, .. } if fields.is_empty());
  let preserve_slot =
    matches!(value, K(_) | Bool(_) | Nil) || (keep_unused_initializers && empty_table);
  // Keep the declaration when the branches overwrite its value
  // and the code after them still uses the slot. An explicit nil
  // can also reserve the shared slot for writes confined to the arms.
  let overwritten_in_branches = preserve_slot
    && {
      let next_use = rev.iter().rev().find(|(stmt, _)| {
      // Copies from lower locals can initialize the neighboring slots
      // before the guard while leaving this initializer in place.
      let copy_above = keep_unused_initializers
        && matches!(stmt, Stmt::Set(to, from)
          if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [Reg(src) | RetainedLocal(src)])
            if dst > r && src < r));
      !matches!(value, K(_) | Bool(_)) || !(copy_above || uses_only_lower_registers(stmt, *r, cells))
    });
      matches!(next_use, Some((branch @ (Stmt::If(..) | Stmt::ElseIf(..)), after))
      if after.contains(*r)
        || keep_unused_initializers && matches!(value, Nil) && branch.free_registers().contains(*r))
    };
  let following_assignment = next_after_method_receiver(rev, r, keep_unused_initializers);
  // A scalar initialized above a call result can go unread when
  // the next branch assigns it.
  let after_call_result = keep_unused_initializers
    && matches!(value, K(_) | Bool(_))
    && matches!(remaining.last(), Some(Stmt::Set(to, from))
      if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [Call(..) | Method(..)]) if *dst + 1 == *r))
    && match following_assignment {
      Some(Stmt::If(test, yes, no)) if !test.reads().contains(*r) => [yes, no].iter().any(|arm| {
        matches!(arm.iter().find(|stmt| stmt.free_registers().contains(*r)),
          Some(Stmt::Set(to, from)) if matches!(to.as_slice(), [Reg(dst)] if dst == r)
            && !reads(from).contains(*r))
      }),
      _ => false,
    };
  let reserved_across_guard =
    keep_unused_initializers && preserve_slot && guard_keeps_initializer(rev, *r, cells);
  // The constructor and guarded call both start above this
  // captured value, even though neither reads it.
  let reserved_before_guarded_call = keep_unused_initializers
    && matches!(value, Up(_))
    && matches!(rev, [.., (Stmt::If(test, yes, no), _), (Stmt::Set(to, from), _)]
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
          let assigns_call_result = |stmt: &Stmt| {
            matches!(stmt, Stmt::Set(to, from)
            if matches!((to.as_slice(), from.as_slice()),
              ([Reg(dst)], [Call(..) | Method(..)]) if dst == r))
          };
          // Both arms can overwrite the same reserved local
          // before any statement reads its initial value.
          matches!(value, Nil)
            && (first.is_some_and(assigns_call_result)
              || matches!(first, Some(Stmt::If(nested_test, left, right))
              if !nested_test.reads().contains(*r)
                && [left, right].iter().all(|arm| arm.first().is_some_and(assigns_call_result))))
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
    && matches!(rev,
      [.., (Stmt::If(_, left, right), _), (Stmt::If(test, yes, no), _)]
        if !test.reads().contains(*r)
          && ((yes.is_empty() && matches!(no.as_slice(), [Stmt::Return { .. }]))
            || (no.is_empty() && matches!(yes.as_slice(), [Stmt::Return { .. }])))
          && [left, right].into_iter().all(|arm| matches!(arm.as_slice(),
            [Stmt::Set(to, from)] if matches!((to.as_slice(), from.as_slice()),
              ([Reg(dst)], [Field(..)]) if dst == r))));
  overwritten_in_branches
    || after_call_result
    || reserved_across_guard
    || reserved_before_guarded_call
    || before_guard_results
    || before_guard_concat
    || before_returning_guard
}

pub(super) fn keeps_consumed_binding(
  r: &usize,
  value: &Expr,
  remaining: &[Stmt],
  next: &Stmt,
  following: &[(Stmt, Live)],
  settings: &Simplification<'_>,
) -> bool {
  keeps_result_slot(r, value, remaining, next, settings)
    || keeps_expression_setup(r, value, next, settings)
    || keeps_branch_slot(r, value, next, settings)
    || keeps_slot_for_following_use(r, value, next, following, settings)
}

fn keeps_result_slot(
  r: &usize,
  value: &Expr,
  remaining: &[Stmt],
  next: &Stmt,
  settings: &Simplification<'_>,
) -> bool {
  let loop_outer_slots = settings.loop_outer_slots;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  // A call allocates results in temporary slots. A copy to a
  // lower slot is a separate assignment to an existing local,
  // whose lifetime continues after the temporaries are released.
  let assigns_call_result = keep_unused_initializers
    && matches!(next, Stmt::Set(_, values) if matches!(values.as_slice(),
      [Binary("+" | "-" | "*" | "/" | "%" | "^", ..)]))
    && match value {
      Call(_, _, base) | Method(_, _, _, base) => base > r,
      Reg(source) => source > r && is_staged_result(&remaining, *source, true),
      _ => false,
    };
  // Reuse a local already returned by the preceding guard.
  let returns_slot = |stmt: &Stmt| matches!(stmt, Stmt::Return { values: v, .. } if matches!(v.as_slice(), [Reg(dst)] if dst == r));
  // A return reads the existing binding after the write. Inlining a
  // literal would allocate its result above the inherited locals.
  let returns_outer_assignment = keep_unused_initializers
    && returns_slot(next)
    && (settings.branch_inputs | loop_outer_slots).contains(*r)
    && matches!(value, K(_) | Bool(_) | Nil);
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
  // A direct return can read a local updated by a choice, or a
  // separate result compiled above its prepared operand.
  let before_choice_return = matches!(next, Stmt::Return { base: Some(base), values }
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
  assigns_call_result
    || returns_outer_assignment
    || returned_early
    || returns_reassigned_local
    || overwrites_call_result
    || before_choice_return
}

fn uses_next_slot(stmt: &Stmt, register: usize) -> bool {
  match stmt {
    Stmt::For(index, ..) | Stmt::Each(index, ..) => index.checked_sub(3) == Some(register + 1),
    Stmt::Return {
      base: Some(base),
      values,
    } => *base == register + 1 && !values.is_empty(),
    // A computed assignment target can use the guard's slot as
    // its own temporary before the constructor allocates a slot.
    Stmt::Set(to, values) => matches!((to.as_slice(), values.as_slice()),
      ([Field(receiver, key)], [Table {base, ..}]) if *base == register + 1
        && matches!(receiver.as_ref(), Reg(_) | RetainedLocal(_))
        && matches!(key.as_ref(), K(_) | Reg(_) | RetainedLocal(_))),
    _ => false,
  }
}

fn keeps_expression_setup(
  r: &usize,
  value: &Expr,
  next: &Stmt,
  settings: &Simplification<'_>,
) -> bool {
  let constants = settings.constants;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  // A boolean or short-circuit value has already met at its
  // result slot. Inlining the next truth test, including the
  // first term of a compound guard, would remove that join.
  let before_stored_guard = keep_unused_initializers
    && matches!(
      value,
      Binary("and" | "or" | "==" | "~=" | "<" | "<=" | ">" | ">=", ..)
    )
    && matches!(next, Stmt::If(test, ..)
      if matches!(first_test(test), Reg(tested) | RetainedLocal(tested) if tested == r));
  // Before the constant pool fills, the compiler can encode a
  // literal directly here. A separate load preserves its slot.
  let before_rk_operand = keep_unused_initializers
    && constants.len() <= 256
    && matches!(value, K(_))
    && match next {
      Stmt::Set(to, from) => matches!((to.as_slice(), from.as_slice()),
        ([Field(..)], [Reg(source)]) if source == r),
      Stmt::If(test, ..) => matches!(first_test(test),
        Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _)
          if [left, right].iter().any(|value| matches!(value.as_ref(), Reg(slot) if slot == r))),
      _ => false,
    };
  // A table allocated one slot above this copy can read a
  // separate local that records the original value.
  let before_constructor = keep_unused_initializers
    && matches!(value, RetainedLocal(source) if *source < *r)
    && matches!(next, Stmt::Set(_, values)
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
    && matches!(next, Stmt::Set(to, from)
      if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [choice @ Binary("and" | "or", ..)])
        if *dst == *r + 1 && choice_tests_register(choice, *r)));
  // The fallback can read the previous value of the destination.
  let before_call_choice_reassignment = keep_unused_initializers
    && matches!(value, K(_) | Bool(_) | Nil)
    && matches!(next, Stmt::Set(to, from)
      if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [Binary("or" | "and", left, right, _)])
          if dst == r && matches!(&**left, Call(..) | Method(..))
            && matches!(&**right, Reg(fallback) if fallback == r)));
  // Reusing the slot tests the value written by an actual NOT instruction.
  // Inline syntax lets Lua absorb that instruction into the truth test.
  let before_negated_choice_reassignment = keep_unused_initializers
    && matches!(value, Unary(UnaryOp::MaterializedNot, _))
    && matches!(next, Stmt::Set(to, from)
      if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [choice @ Binary("and" | "or", ..)])
          if dst == r && matches!(first_test(choice), Reg(tested) | RetainedLocal(tested) if tested == r)));
  before_choice
    || before_call_choice_reassignment
    || before_negated_choice_reassignment
    || before_constructor
    || before_stored_guard
    || before_rk_operand
}

fn keeps_branch_slot(r: &usize, value: &Expr, next: &Stmt, settings: &Simplification<'_>) -> bool {
  let Simplification {
    cells,
    try_register_lifetimes,
    ..
  } = *settings;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  // A branch can reuse a temporary above the guard's local
  // after writing a call result back into an outer local.
  let guard_local = matches!(value, Call(..) | Method(..)) || value.is_boolean();
  let before_branch_slot = keep_unused_initializers
    && guard_local
    && matches!(next, Stmt::If(test, yes, no) if test.reads().contains(*r)
    && [yes, no].into_iter().any(|arm| arm.first().is_some_and(|stmt| {
      matches!(stmt, Stmt::Set(to, _) if matches!(to.as_slice(), [Reg(dst)] if *dst == *r + 1))
        || uses_next_slot(stmt, *r)
        || (matches!(value, Call(..) | Method(..))
          && choice_tests_register(test, *r)
          && branch_updates_outer_local_before_call_results(arm, *r))
    })));
  // Field stores can precede a call without declaring a local.
  // Use the original call base to keep the guard's slot reserved.
  let before_branch_call = keep_unused_initializers
    && guard_local
    && matches!(next, Stmt::If(test, yes, no) if test.reads().contains(*r)
    && [yes, no].into_iter().any(|arm| {
      let first = arm.iter().find(|stmt| !matches!(stmt, Stmt::Set(to, _)
        if to.iter().all(|target| matches!(target, Field(..)))
          && !stmt.free_registers().contains(*r)));
      matches!(first, Some(Stmt::Call { base, .. }) if *base == *r + 1)
    }));
  let before_branch_allocation = try_register_lifetimes
    && (guard_local || matches!(value, Binary("and" | "or", ..)))
    && matches!(next, Stmt::If(test, yes, no) if choice_tests_register(test, *r)
    && [yes, no].into_iter().any(|arm| {
      branch_allocates_at(arm, *r + 1, cells)
    }));
  before_branch_slot || before_branch_call || before_branch_allocation
}

fn keeps_slot_for_following_use(
  r: &usize,
  value: &Expr,
  next: &Stmt,
  following: &[(Stmt, Live)],
  settings: &Simplification<'_>,
) -> bool {
  let Simplification {
    cells,
    try_register_lifetimes,
    ..
  } = *settings;
  let keep_unused_initializers = settings.optimization == OptimizationLevel::Roundtrip;
  // The following statement can still use a slot above the
  // guard's local, including after an arm updates an outer local.
  let before_following_slot = keep_unused_initializers
    && match (next, following.last()) {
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
        let returning_guard = (yes.is_empty() && matches!(no.as_slice(), [Stmt::Return { .. }]))
          || (no.is_empty() && matches!(yes.as_slice(), [Stmt::Return { .. }]));
        // The later condition or its first call can read the
        // value assigned by this guard. The call base shows
        // that the guard's result slot is still reserved.
        let before_flag_guard = if let Stmt::If(later, left, right) = stmt {
          let adjacent_call = [left, right]
            .iter()
            .any(|arm| matches!(arm.first(), Some(Stmt::Call { base, .. }) if *base == *r + 1));
          adjacent_call
            && [yes, no].iter().any(|arm| {
              let [Stmt::Set(to, from)] = arm.as_slice() else {
                return false;
              };
              match (to.as_slice(), from.as_slice()) {
                ([Reg(flag)], [Bool(_)]) if *flag < *r && later.reads().contains(*flag) => true,
                ([Reg(flag)], [K(_) | Bool(_)]) if *flag < *r && !later.reads().contains(*r) => {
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
          arm.first().is_some_and(|entry| uses_next_slot(entry, *r)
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
                  || uses_next_slot(stmt, *r)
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
            matches!(stmt, Stmt::For(..) | Stmt::Each(..)) && uses_next_slot(stmt, *r)
          });
        // The next statement can allocate above the table
        // even when the field store is the table's last read.
        let table_still_allocated = matches!(value, Table { base, .. } if base == r)
          && following_stmt.is_some_and(|(stmt, _)| {
            uses_next_slot(stmt, *r)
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
              || matches!(value, Up(_)) && field_store_before_guarded_call(following, *r))
      }
      _ => false,
    };
  // A comparison or scalar update can be the last use of a
  // calculated local. Its slot is still occupied when a later
  // call starts immediately above it.
  let before_arithmetic_use = try_register_lifetimes
    && matches!(value, Binary("+" | "-" | "*" | "/" | "%" | "^", ..))
    && match next {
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
  // A materialized comparison can write to a lower local while its
  // call operand remains allocated below the next call's frame.
  let before_comparison_assignment = keep_unused_initializers
    && matches!(value, Call(_, _, base) | Method(_, _, _, base) if base == r)
    && matches!(next, Stmt::Set(to, from)
      if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [comparison @ Binary("==" | "~=" | "<" | "<=" | ">" | ">=", ..)])
          if dst < r && choice_tests_register(comparison, *r)))
    && following.last().is_some_and(|(stmt, _)| match stmt {
      Stmt::Call { base, .. } => *base == *r + 1,
      Stmt::Set(_, from) => matches!(from.as_slice(),
        [Call(_, _, base) | Method(_, _, _, base)] if *base == *r + 1),
      _ => false,
    });
  // A callback receiver can still reserve a local below the
  // next call, even when the callback store is its last use.
  let before_callback_setup = keep_unused_initializers
    && matches!(value, Call(..) | Method(..))
    && matches!(next, Stmt::Set(to, from)
      if matches!((to.as_slice(), from.as_slice()),
        ([Field(receiver, key)], [Closure { base, .. }])
          if matches!(&**receiver, Reg(dst) if dst == r)
            && matches!(&**key, K(_)) && *base == *r + 1))
    && following_call_at(following, *r + 1);
  before_following_slot
    || before_arithmetic_use
    || before_comparison_assignment
    || before_callback_setup
}

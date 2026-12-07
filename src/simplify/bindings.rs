//! Update register assignments using an already-simplified suffix.
use super::binding_layout::{keeps_consumed_binding, keeps_nil_group, keeps_unread_binding};
use super::propagation::substitute_callee_alias;
use super::suffix::{Consumer, SuffixEdit};
use super::{store_field_function, substitute, substitute_with_cells, through, Simplification};
use crate::ir::{Expr, Stmt};
use crate::pass::Transform;
use crate::registers::Registers as Live;
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) enum NilGroupChange {
  Unchanged,
  Trimmed,
  Removed,
}

pub(super) enum ScalarChange {
  Unchanged,
  Discarded,
  Substituted,
}

pub(super) struct BindingWindow<'a> {
  pub prefix: &'a [Stmt],
  pub live: Live,
  pub on_break: Live,
  pub pins: Live,
  pub settings: &'a Simplification<'a>,
}

pub(super) struct TrimNilGroup<'window, 'settings> {
  pub window: &'window BindingWindow<'settings>,
}

impl Transform<(&mut Stmt, SuffixEdit<'_>)> for TrimNilGroup<'_, '_> {
  type Output = NilGroupChange;

  fn apply(&self, (statement, mut suffix): (&mut Stmt, SuffixEdit<'_>)) -> Self::Output {
    let window = self.window;
    let Stmt::Set(targets, values) = statement else {
      return NilGroupChange::Unchanged;
    };
    if targets.len() < 2 || !matches!(values.as_slice(), [Nil]) {
      return NilGroupChange::Unchanged;
    }
    let Some(Consumer {
      statement: consumer,
      live_out,
      later,
    }) = suffix.consumer()
    else {
      return NilGroupChange::Unchanged;
    };
    if window.settings.optimization == OptimizationLevel::Roundtrip
      && (keeps_nil_group(targets, consumer, later, window.live, window.settings.cells)
        || overwritten_by_scalars(targets, consumer, later))
    {
      return NilGroupChange::Unchanged;
    }
    let across =
      through(consumer, live_out, window.on_break) | window.pins | window.settings.parameters;
    let count = targets.len();
    targets.retain(|target| match target {
      Reg(register) => {
        across.contains(*register)
          || (window.live.contains(*register)
            && !substitute(consumer, *register, &Nil, window.pins))
      }
      _ => true,
    });
    if targets.is_empty() {
      NilGroupChange::Removed
    } else if targets.len() < count {
      NilGroupChange::Trimmed
    } else {
      NilGroupChange::Unchanged
    }
  }
}

pub(super) struct RewriteScalar<'window, 'settings> {
  pub window: &'window BindingWindow<'settings>,
}

pub(super) struct FoldCalleeAlias<'window, 'settings> {
  pub window: &'window BindingWindow<'settings>,
}

impl Transform<(&Stmt, SuffixEdit<'_>)> for FoldCalleeAlias<'_, '_> {
  type Output = bool;

  fn apply(&self, (statement, mut suffix): (&Stmt, SuffixEdit<'_>)) -> bool {
    let window = self.window;
    if window.settings.optimization != OptimizationLevel::Readable {
      return false;
    }
    let Some((register, value @ (Global(_) | Field(..)))) = scalar_binding(statement) else {
      return false;
    };
    if (window.pins | window.settings.parameters | window.settings.cells).contains(register) {
      return false;
    }
    let Some(Consumer {
      statement,
      live_out,
      ..
    }) = suffix.consumer()
    else {
      return false;
    };
    !through(statement, live_out, window.on_break).contains(register)
      && substitute_callee_alias(
        statement,
        register,
        value,
        window.pins,
        window.settings.cells,
      )
  }
}

fn scalar_binding(statement: &Stmt) -> Option<(usize, &Expr)> {
  let Stmt::Set(targets, values) = statement else {
    return None;
  };
  match (targets.as_slice(), values.as_slice()) {
    ([Reg(register)], [value]) => Some((*register, value)),
    _ => None,
  }
}

impl Transform<(&Stmt, SuffixEdit<'_>)> for RewriteScalar<'_, '_> {
  type Output = ScalarChange;

  fn apply(&self, (statement, mut suffix): (&Stmt, SuffixEdit<'_>)) -> Self::Output {
    let window = self.window;
    let Some((register, value)) = scalar_binding(statement) else {
      return ScalarChange::Unchanged;
    };
    if (window.pins | window.settings.parameters).contains(register) {
      return ScalarChange::Unchanged;
    }
    if !window.live.contains(register) {
      let disposable = value.inert() || matches!(value, Table { fields, .. } if fields.is_empty());
      if !disposable {
        return ScalarChange::Unchanged;
      }
      let unused_scalar = window.settings.optimization != OptimizationLevel::Roundtrip
        && matches!(value, K(_) | Bool(_) | Nil);
      return if unused_scalar
        || !keeps_unread_binding(
          &register,
          value,
          window.prefix,
          suffix.entries(),
          window.settings,
        ) {
        ScalarChange::Discarded
      } else {
        ScalarChange::Unchanged
      };
    }
    let Some(Consumer {
      statement: consumer,
      live_out,
      later,
    }) = suffix.consumer()
    else {
      return ScalarChange::Unchanged;
    };
    if through(consumer, live_out, window.on_break).contains(register)
      || keeps_consumed_binding(
        &register,
        value,
        window.prefix,
        consumer,
        later,
        window.settings,
      )
    {
      return ScalarChange::Unchanged;
    }
    let cells = window.settings.cells;
    if store_field_function(consumer, register, value, cells)
      || substitute_with_cells(consumer, register, value, window.pins, cells)
    {
      ScalarChange::Substituted
    } else {
      ScalarChange::Unchanged
    }
  }
}

fn overwritten_by_scalars(targets: &[Expr], consumer: &Stmt, later: &[(Stmt, Live)]) -> bool {
  targets.len() <= later.len() + 1
    && targets
      .iter()
      .zip(std::iter::once(consumer).chain(later.iter().rev().map(|(stmt, _)| stmt)))
      .all(|(target, stmt)| {
        matches!(stmt, Stmt::Set(to, from) if matches!((target, to.as_slice(), from.as_slice()),
          (Reg(initial), [Reg(dst)], [K(_) | Bool(_)]) if initial == dst))
      })
}

//! Update register assignments using an already-simplified suffix.
use super::binding_layout::{keeps_consumed_binding, keeps_nil_group, keeps_unread_binding};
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

impl Transform<(&mut Stmt, &mut [(Stmt, Live)])> for TrimNilGroup<'_, '_> {
  type Output = NilGroupChange;

  fn apply(&self, (statement, suffix): (&mut Stmt, &mut [(Stmt, Live)])) -> Self::Output {
    let window = self.window;
    let Stmt::Set(targets, values) = statement else {
      return NilGroupChange::Unchanged;
    };
    if targets.len() < 2 || !matches!(values.as_slice(), [Nil]) {
      return NilGroupChange::Unchanged;
    }
    let Some(((consumer, after), later)) = suffix.split_last_mut() else {
      return NilGroupChange::Unchanged;
    };
    if window.settings.optimization == OptimizationLevel::Roundtrip
      && (keeps_nil_group(targets, consumer, later, window.live, window.settings.cells)
        || overwritten_by_scalars(targets, consumer, later))
    {
      return NilGroupChange::Unchanged;
    }
    let across =
      through(consumer, *after, window.on_break) | window.pins | window.settings.parameters;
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

impl BindingWindow<'_> {
  pub fn rewrite_scalar(&self, statement: &Stmt, suffix: &mut [(Stmt, Live)]) -> ScalarChange {
    let Stmt::Set(targets, values) = statement else {
      return ScalarChange::Unchanged;
    };
    let ([Reg(register)], [value]) = (targets.as_slice(), values.as_slice()) else {
      return ScalarChange::Unchanged;
    };
    if (self.pins | self.settings.parameters).contains(*register) {
      return ScalarChange::Unchanged;
    }
    if !self.live.contains(*register) {
      let disposable = value.inert() || matches!(value, Table { fields, .. } if fields.is_empty());
      if !disposable {
        return ScalarChange::Unchanged;
      }
      let unused_scalar = self.settings.optimization != OptimizationLevel::Roundtrip
        && matches!(value, K(_) | Bool(_) | Nil);
      return if unused_scalar
        || !keeps_unread_binding(register, value, self.prefix, suffix, self.settings)
      {
        ScalarChange::Discarded
      } else {
        ScalarChange::Unchanged
      };
    }
    let Some(((consumer, after), later)) = suffix.split_last_mut() else {
      return ScalarChange::Unchanged;
    };
    if through(consumer, *after, self.on_break).contains(*register)
      || keeps_consumed_binding(register, value, self.prefix, consumer, later, self.settings)
    {
      return ScalarChange::Unchanged;
    }
    let cells = self.settings.cells;
    if store_field_function(consumer, *register, value, cells)
      || substitute_with_cells(consumer, *register, value, self.pins, cells)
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

//! Update register assignments using an already-simplified suffix.
use super::binding_layout::{keeps_consumed_binding, keeps_nil_group, keeps_unread_binding};
use super::{
  live_in, store_field_function, substitute, substitute_with_cells, through, Simplification,
};
use crate::ir::{Expr, Stmt};
use crate::registers::Registers as Live;
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) enum BindingChange {
  Unchanged,
  Trimmed(Live),
  Remove(Live),
}

pub(super) struct BindingWindow<'a> {
  pub prefix: &'a [Stmt],
  pub live: Live,
  pub on_break: Live,
  pub pins: Live,
  pub settings: &'a Simplification<'a>,
}

impl BindingWindow<'_> {
  pub fn rewrite(mut self, statement: &mut Stmt, suffix: &mut [(Stmt, Live)]) -> BindingChange {
    let Stmt::Set(targets, values) = statement else {
      return BindingChange::Unchanged;
    };
    let trimmed = matches!(values.as_slice(), [Nil])
      && targets.len() > 1
      && self.trim_nil_group(targets, suffix);
    if trimmed && targets.is_empty() {
      return BindingChange::Remove(self.live);
    }
    if let ([Reg(register)], [value]) = (targets.as_slice(), values.as_slice()) {
      if let Some(live) = self.remove_scalar(register, value, suffix) {
        return BindingChange::Remove(live);
      }
    }
    if trimmed {
      BindingChange::Trimmed(self.live)
    } else {
      BindingChange::Unchanged
    }
  }

  fn trim_nil_group(&mut self, targets: &mut Vec<Expr>, suffix: &mut [(Stmt, Live)]) -> bool {
    let Some(((consumer, after), later)) = suffix.split_last_mut() else {
      return false;
    };
    if self.settings.optimization == OptimizationLevel::Roundtrip
      && (keeps_nil_group(targets, consumer, later, self.live, self.settings.cells)
        || overwritten_by_scalars(targets, consumer, later))
    {
      return false;
    }
    let across = through(consumer, *after, self.on_break) | self.pins | self.settings.parameters;
    let count = targets.len();
    targets.retain(|target| match target {
      Reg(register) => {
        across.contains(*register)
          || (self.live.contains(*register) && !substitute(consumer, *register, &Nil, self.pins))
      }
      _ => true,
    });
    if targets.len() == count {
      return false;
    }
    self.live = live_in(consumer, *after, self.on_break) | self.pins;
    true
  }

  fn remove_scalar(
    &self,
    register: &usize,
    value: &Expr,
    suffix: &mut [(Stmt, Live)],
  ) -> Option<Live> {
    if (self.pins | self.settings.parameters).contains(*register) {
      return None;
    }
    if !self.live.contains(*register) {
      let disposable = value.inert() || matches!(value, Table { fields, .. } if fields.is_empty());
      if !disposable {
        return None;
      }
      let unused_scalar = self.settings.optimization != OptimizationLevel::Roundtrip
        && matches!(value, K(_) | Bool(_) | Nil);
      return (unused_scalar
        || !keeps_unread_binding(register, value, self.prefix, suffix, self.settings))
      .then_some(self.live);
    }
    let ((consumer, after), later) = suffix.split_last_mut()?;
    if through(consumer, *after, self.on_break).contains(*register)
      || keeps_consumed_binding(register, value, self.prefix, consumer, later, self.settings)
    {
      return None;
    }
    let cells = self.settings.cells;
    (store_field_function(consumer, *register, value, cells)
      || substitute_with_cells(consumer, *register, value, self.pins, cells))
    .then(|| live_in(consumer, *after, self.on_break) | self.pins)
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

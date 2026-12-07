//! Schedule local rewrites over a block with an analyzed suffix.

use super::assignments::{recover_final_field_assignment, recover_staged_assignment};
use super::bindings::{BindingWindow, NilGroupChange, ScalarChange, TrimNilGroup};
use super::constructors::{fold_adjacent_fields, fold_list_literals, staged_constructor};
use super::{iterator_setup, live_in, operands, simplify_expr, Simplification};
use crate::ir::Stmt;
use crate::pass::Transform;
use crate::registers::Registers as Live;

const MAX_SWEEPS: usize = 12;

pub(super) fn block(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
) {
  for _ in 0..MAX_SWEEPS {
    let adjacent_fields = fold_adjacent_fields(body, pins, settings.constants);
    let capacity = body.len();
    let mut sweep = Sweep {
      prefix: std::mem::take(body),
      suffix: AnalyzedSuffix {
        entries: Vec::with_capacity(capacity),
        live: exit,
        on_break,
        pins,
      },
      settings,
      following_call_base: None,
      changed: adjacent_fields,
    };
    while let Some(next) = sweep.take_statement() {
      sweep.visit(next);
    }
    body.extend(
      sweep
        .suffix
        .entries
        .into_iter()
        .rev()
        .map(|(statement, _)| statement),
    );
    if !sweep.changed && !fold_list_literals(body, pins) {
      recover_final_field_assignment(body, exit, on_break, pins, settings);
      break;
    }
  }
}

struct CurrentStatement {
  statement: Stmt,
  call_result_base: Option<usize>,
}

struct Sweep<'settings, 'constants> {
  prefix: Vec<Stmt>,
  suffix: AnalyzedSuffix,
  settings: &'settings Simplification<'constants>,
  following_call_base: Option<usize>,
  changed: bool,
}

impl Sweep<'_, '_> {
  fn take_statement(&mut self) -> Option<CurrentStatement> {
    if self.prefix.is_empty() {
      return None;
    }
    // A recovered field assignment no longer has its call's result registers
    // as destinations. Pass that base to the immediately preceding recovery.
    let call_base = self.following_call_base.take();
    if let Some(recovered) = recover_staged_assignment(
      &self.prefix,
      &self.suffix.entries,
      self.suffix.live | self.suffix.pins,
      call_base,
      self.settings,
    ) {
      self.prefix.truncate(recovered.start);
      self.changed = true;
      return Some(CurrentStatement {
        statement: recovered.statement,
        call_result_base: recovered.call_result_base,
      });
    }
    Some(CurrentStatement {
      statement: self.prefix.pop()?,
      call_result_base: None,
    })
  }

  fn visit(&mut self, current: CurrentStatement) {
    let CurrentStatement {
      mut statement,
      call_result_base,
    } = current;
    let pins = self.suffix.pins;
    let constants = self.settings.constants;
    operands(&mut statement, |expr| {
      self.changed |= simplify_expr(expr, pins, constants)
    });
    if let Some(plan) = staged_constructor(&statement, &self.suffix.entries, pins, constants) {
      let following = self.suffix.consume(plan.consumed());
      plan.apply(&mut statement, following);
      self.changed = true;
    }
    if self.suffix.fold_iterator(&statement) {
      self.changed = true;
      return;
    }
    if self.rewrite_bindings(&mut statement) {
      self.suffix.prepend(statement);
      self.following_call_base = call_result_base;
    }
  }

  fn rewrite_bindings(&mut self, statement: &mut Stmt) -> bool {
    let mut window = BindingWindow {
      prefix: &self.prefix,
      live: self.suffix.live,
      on_break: self.suffix.on_break,
      pins: self.suffix.pins,
      settings: self.settings,
    };
    let nil_group = TrimNilGroup { window: &window }.apply((statement, &mut self.suffix.entries));
    if !matches!(nil_group, NilGroupChange::Unchanged) {
      self.changed = true;
      self.suffix.refresh_entry();
      if matches!(nil_group, NilGroupChange::Removed) {
        return false;
      }
      window.live = self.suffix.live;
    }
    match window.rewrite_scalar(statement, &mut self.suffix.entries) {
      ScalarChange::Unchanged => true,
      ScalarChange::Discarded => {
        self.changed = true;
        false
      }
      ScalarChange::Substituted => {
        self.changed = true;
        self.suffix.refresh_entry();
        false
      }
    }
  }
}

/// Statements run in reverse order here. Each entry records its live-out set.
struct AnalyzedSuffix {
  entries: Vec<(Stmt, Live)>,
  live: Live,
  on_break: Live,
  pins: Live,
}

impl AnalyzedSuffix {
  fn prepend(&mut self, statement: Stmt) {
    let after = self.live;
    self.live = live_in(&statement, after, self.on_break) | self.pins;
    self.entries.push((statement, after));
  }

  fn consume(&mut self, count: usize) -> impl Iterator<Item = Stmt> + '_ {
    let start = self.entries.len() - count;
    self.live = self.entries[start].1;
    self
      .entries
      .drain(start..)
      .rev()
      .map(|(statement, _)| statement)
  }

  fn fold_iterator(&mut self, statement: &Stmt) -> bool {
    let Some((iterator, after)) = self.entries.last_mut() else {
      return false;
    };
    if iterator_setup::fold(statement, iterator, *after, self.pins) {
      self.refresh_entry();
      true
    } else {
      false
    }
  }

  fn refresh_entry(&mut self) {
    let (nearest, after) = self
      .entries
      .last()
      .expect("only an existing suffix can be edited");
    self.live = live_in(nearest, *after, self.on_break) | self.pins;
  }
}

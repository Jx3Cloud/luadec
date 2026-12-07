//! Schedule local rewrites over a block with an analyzed suffix.

use super::assignments::{recover_final_field_assignment, PlanStagedAssignment};
use super::bindings::{
  BindingWindow, FoldCalleeAlias, NilGroupChange, RewriteScalar, ScalarChange, TrimNilGroup,
};
use super::constructors::{fold_adjacent_fields, fold_list_literals, PlanStagedConstructor};
use super::iterator_setup::FoldIteratorSetup;
use super::suffix::AnalyzedSuffix;
use super::{operands, simplify_expr, Simplification};
use crate::ir::Stmt;
use crate::pass::{Plan, Transform};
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
      suffix: AnalyzedSuffix::new(capacity, exit, on_break, pins),
      settings,
      following_call_base: None,
      changed: adjacent_fields,
    };
    while let Some(next) = sweep.take_statement() {
      sweep.visit(next);
    }
    body.extend(sweep.suffix.into_statements());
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
    let assignment = PlanStagedAssignment {
      live_in: self.suffix.live_in | self.suffix.pins,
      following_call_base: call_base,
      settings: self.settings,
    };
    if let Some(recovered) = assignment.plan((&self.prefix, self.suffix.entries())) {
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
    if let Some(plan) =
      (PlanStagedConstructor { pins, constants }).plan((&statement, self.suffix.entries()))
    {
      let following = self.suffix.consume(plan.consumed());
      plan.apply((&mut statement, following));
      self.changed = true;
    }
    if (FoldIteratorSetup { pins }).apply((&statement, self.suffix.edit_consumer())) {
      self.suffix.refresh_entry();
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
      live: self.suffix.live_in,
      on_break: self.suffix.on_break,
      pins: self.suffix.pins,
      settings: self.settings,
    };
    let nil_group =
      TrimNilGroup { window: &window }.apply((statement, self.suffix.edit_consumer()));
    if !matches!(nil_group, NilGroupChange::Unchanged) {
      self.changed = true;
      self.suffix.refresh_entry();
      if matches!(nil_group, NilGroupChange::Removed) {
        return false;
      }
      window.live = self.suffix.live_in;
    }
    if (FoldCalleeAlias { window: &window }).apply((statement, self.suffix.edit_consumer())) {
      self.changed = true;
      self.suffix.refresh_entry();
      return false;
    }
    match (RewriteScalar { window: &window }).apply((statement, self.suffix.edit_consumer())) {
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

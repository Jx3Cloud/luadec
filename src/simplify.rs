//! Run expression, assignment, constructor, and scope passes over structured IR.
mod allocation;
mod assignments;
mod binding_layout;
mod bindings;
mod capture_setup;
mod captures;
mod children;
mod choices;
mod constructors;
mod expressions;
mod frame_scopes;
mod initializers;
mod iterator_setup;
mod liveness;
mod propagation;
mod rewrite;
mod scopes;
mod suffix;
mod windows;

pub(super) use assignments::{
  assignment_constants_in_order, parallel_assignment, retained_staged_stores,
};
use assignments::{is_staged_result, single_store, store_field_function};
use capture_setup::{capture_setup_start, fold_captured_calls, retain_surplus_initializers};
pub(super) use capture_setup::{CapturedCallOperands, PlanCapturedCallOperands};
pub(super) use captures::captures;
use captures::{expression_captures, new_captures, operand_captures};
use children::simplify_children;
use choices::simplify_choices;
pub(super) use constructors::constructor_frame;
pub(super) use expressions::simplify_expr;
pub(super) use frame_scopes::{RecoverLiteralFrameScopes, RecoverTableFrameScopes};
pub(super) use initializers::{
  captures_reusing_branch_slots, count_scoped_nil, scope_initializers, ScopeReservations,
};
pub(super) use liveness::before;
use liveness::{closure_destination, live_in, reads, through};
use propagation::{operands, substitute_with_cells};
pub(super) use propagation::{substitute, substitute_operand};
pub(super) use scopes::{restore_retained_initializers, RecoverCloseScopes, ScopeTerminalCaptures};

use crate::func::Constant;
use crate::ir::{Expr, Stmt};
use crate::pass::{Analyze, Transform};
use crate::registers::{slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use Expr::*;

/// A leading SETUPVAL or RETURN can read a fresh slot without any preceding
/// LOADNIL. Propagate its initial value until a statement could change it.
pub(super) struct PropagateInitialNil {
  pub fresh: Live,
}

impl Transform<&mut [Stmt]> for PropagateInitialNil {
  type Output = ();

  fn apply(&self, body: &mut [Stmt]) {
    let mut fresh = self.fresh;
    for stmt in body {
      if fresh == Live::EMPTY {
        break;
      }
      if let Stmt::Set(_, values) | Stmt::Return { values, .. } = stmt {
        for v in values {
          if matches!(v, Reg(r) if fresh.contains(*r)) {
            *v = Nil;
          }
        }
      }
      match stmt {
        Stmt::Set(to, _) => {
          for dst in to {
            if let Reg(r) | RetainedLocal(r) = dst {
              fresh &= !bit(*r);
            }
          }
        }
        // At a branch or loop, either path might have assigned the slot.
        _ => fresh &= !stmt.free_registers(),
      }
    }
  }
}

struct Simplification<'a> {
  constants: &'a [Constant],
  cells: Live,
  parameters: Live,
  loop_outer_slots: Live,
  iterator_values: Live,
  guard_slot: Option<usize>,
  branch_inputs: Live,
  predicate_reads: Live,
  try_terminal_assignments: bool,
  try_capture_scopes: bool,
  try_register_lifetimes: bool,
  optimization: OptimizationLevel,
}

impl<'a> Simplification<'a> {
  fn new(
    constants: &'a [Constant],
    cells: Live,
    parameters: Live,
    optimization: OptimizationLevel,
  ) -> Self {
    Self {
      constants,
      cells,
      parameters,
      loop_outer_slots: Live::EMPTY,
      iterator_values: Live::EMPTY,
      guard_slot: None,
      branch_inputs: Live::EMPTY,
      predicate_reads: Live::EMPTY,
      try_terminal_assignments: false,
      try_capture_scopes: false,
      try_register_lifetimes: false,
      optimization,
    }
  }
}

pub fn block(
  body: &mut Vec<Stmt>,
  constants: &[Constant],
  cells: Live,
  parameters: Live,
  optimization: OptimizationLevel,
  try_terminal_assignments: bool,
  try_register_lifetimes: bool,
) {
  let settings = Simplification {
    try_terminal_assignments,
    try_register_lifetimes,
    ..Simplification::new(constants, cells, parameters, optimization)
  };
  fold_captured_calls(body, constants, cells);
  if optimization == OptimizationLevel::Roundtrip {
    if let Some(init @ Stmt::Set(targets, _)) = body.first() {
      if matches!(targets.first(), Some(Reg(first)) if parameters == Live::below(*first)) {
        if let Some(locals) = init.local_initializer() {
          retain_surplus_initializers(body, locals, Live::EMPTY, Live::EMPTY);
        }
      }
    }
  }
  let plan = windows::AnalyzeCaptureWindows.analyze((body.as_slice(), &settings));
  let split_long_block = plan.split_long_block;
  windows::SimplifyCaptureWindows.apply((plan, body, &settings));
  if split_long_block {
    // Once the nested values have been simplified, adjacent writes can
    // finish the outer constructor across the original window boundaries.
    let captured = captures(body) | cells;
    let merged = constructors::fold_adjacent_fields(body, cells, constants);
    if captured == Live::EMPTY {
      // Coalescing fields can shrink a long block enough for one window.
      // Let the same rewrites see setup and consumers that were split apart.
      if body.len() <= windows::OPTIMIZATION_WINDOW {
        if optimization == OptimizationLevel::Roundtrip {
          constructors::PreserveConstructorStoreOrder(constants).apply(body);
        }
        rewrite::block(body, Live::EMPTY, Live::EMPTY, captured, &settings);
      }
      constructors::fold_exported_table(body);
    } else if merged && body.len() <= windows::OPTIMIZATION_WINDOW {
      // A later closure can capture the slot after a table has been
      // exported. Rebuild the capture windows for the shorter block.
      let plan = windows::AnalyzeCaptureWindows.analyze((body.as_slice(), &settings));
      windows::SimplifyCaptureWindows.apply((plan, body, &settings));
    }
  }
  scopes::prune_unused_closes(body, cells);
  simplify_choices(body, optimization == OptimizationLevel::Readable);
}
fn simplify_capture_scope(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  fresh_captures: Live,
  declared: Live,
  settings: &Simplification<'_>,
) {
  if fresh_captures != Live::EMPTY {
    fold_captured_calls(body, settings.constants, settings.cells);
    if settings.optimization == OptimizationLevel::Roundtrip && declared != Live::EMPTY {
      retain_surplus_initializers(body, declared, exit, on_break);
    }
    if let Some(first) = body
      .iter()
      .position(|stmt| new_captures(stmt) & fresh_captures != Live::EMPTY)
      .map(|index| capture_setup_start(body, index, pins, settings))
      .filter(|&index| index > 0)
    {
      // Finish initializers while fresh bindings are still private, then
      // rejoin the scope with its open bindings protected.
      let mut tail = body.split_off(first);
      simplify(&mut tail, exit, on_break, pins, settings);
      let required = before(&tail, exit, on_break);
      simplify(body, required, on_break, pins & !fresh_captures, settings);
      let suffix = body.len();
      body.append(&mut tail);
      simplify_with_prepared_suffix(body, exit, on_break, pins, settings, suffix);
      return;
    }
  }
  simplify(body, exit, on_break, pins, settings);
}

fn simplify(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
) {
  simplify_with_prepared_suffix(body, exit, on_break, pins, settings, body.len());
}

fn simplify_with_prepared_suffix(
  body: &mut Vec<Stmt>,
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
  suffix: usize,
) {
  simplify_children(body, exit, on_break, pins, settings, suffix);
  rewrite::block(body, exit, on_break, pins, settings);
}

//! Find block boundaries where the set of open captures changes.

use super::constructors::unfinished_constructor_uses;
use super::{
  before, capture_setup_start, closure_destination, live_in, new_captures, operand_captures,
  simplify, Simplification,
};
use crate::ir::{Expr, Stmt};
use crate::pass::{Analyze, Transform};
use crate::registers::{slot, Registers as Live};
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) const OPTIMIZATION_WINDOW: usize = 2048;

struct CaptureWindow {
  start: usize,
  open: Live,
  entry_pins: Live,
}

pub(super) struct WindowPlan {
  cuts: Vec<CaptureWindow>,
  live_out: Live,
  pub split_long_block: bool,
}

pub(super) struct AnalyzeCaptureWindows;

impl Analyze<(&[Stmt], &Simplification<'_>)> for AnalyzeCaptureWindows {
  type Facts = WindowPlan;

  fn analyze(&self, (body, settings): (&[Stmt], &Simplification<'_>)) -> Self::Facts {
    let mut cuts = vec![CaptureWindow {
      start: 0,
      open: Live::EMPTY,
      entry_pins: Live::EMPTY,
    }];
    let boundaries = window_boundaries(body);
    let split_long_block = !boundaries.is_empty();
    let mut boundaries = boundaries.into_iter().peekable();
    let mut open = Live::EMPTY;
    let mut last_window_captures = Live::EMPTY;
    for (index, statement) in body.iter().enumerate() {
      let prior_open = open;
      open |= new_captures(statement);
      let periodic = boundaries.next_if_eq(&index).is_some();
      let captures_changed = last_window_captures != open;
      if captures_changed || periodic {
        let start = if captures_changed {
          capture_boundary(body, index, prior_open, open, &cuts, settings)
        } else {
          index
        };
        let entry_pins = entry_pins(body, statement, index, start, prior_open, open, settings);
        if cuts.last().is_some_and(|window| window.start == start) {
          cuts.pop();
        }
        cuts.push(CaptureWindow {
          start,
          open,
          entry_pins,
        });
        last_window_captures = open;
      }
      if let Stmt::Close { slots, .. } = statement {
        open &= !*slots;
      }
    }
    WindowPlan {
      cuts,
      live_out: open,
      split_long_block,
    }
  }
}

pub(super) struct SimplifyCaptureWindows;

impl Transform<(WindowPlan, &mut Vec<Stmt>, &Simplification<'_>)> for SimplifyCaptureWindows {
  type Output = ();

  fn apply(&self, (plan, body, settings): (WindowPlan, &mut Vec<Stmt>, &Simplification<'_>)) {
    let windows = plan.simplify_from_exit(body, settings);
    rejoin_capture_windows(body, windows, settings);
  }
}

impl WindowPlan {
  fn simplify_from_exit(
    self,
    body: &mut Vec<Stmt>,
    settings: &Simplification<'_>,
  ) -> Vec<SimplifiedWindow> {
    let mut live_out = self.live_out;
    let mut suffix = Vec::<SimplifiedWindow>::with_capacity(self.cuts.len());
    for window in self.cuts.into_iter().rev() {
      let mut statements = body.split_off(window.start);
      simplify(
        &mut statements,
        live_out,
        Live::EMPTY,
        window.open,
        settings,
      );
      // Rejoin two short windows with the same capture state, so a list
      // element that crosses the original cut can be folded as one expression.
      if let Some(next) = suffix.last_mut() {
        if window.open == next.open
          && statements.len() + next.statements.len() <= OPTIMIZATION_WINDOW
        {
          statements.append(&mut next.statements);
          simplify(
            &mut statements,
            next.live_out,
            Live::EMPTY,
            window.open,
            settings,
          );
          live_out = before(&statements, next.live_out, Live::EMPTY) | window.entry_pins;
          next.statements = statements;
          continue;
        }
      }
      let entry = before(&statements, live_out, Live::EMPTY) | window.entry_pins;
      suffix.push(SimplifiedWindow {
        open: window.open,
        live_out,
        statements,
      });
      live_out = entry;
    }
    suffix
  }
}

fn capture_boundary(
  body: &[Stmt],
  index: usize,
  prior_open: Live,
  open: Live,
  cuts: &[CaptureWindow],
  settings: &Simplification<'_>,
) -> usize {
  let setup = match &body[index] {
    // The iterator header runs before the body opens its captures.
    Stmt::For(_, bounds, ..) | Stmt::Each(_, _, bounds, ..)
      if operand_captures(bounds) & !prior_open == Live::EMPTY =>
    {
      index + 1
    }
    _ => capture_setup_start(body, index, open, settings),
  };
  if cuts.last().is_some_and(|window| setup < window.start) {
    index
  } else {
    setup
  }
}

fn entry_pins(
  body: &[Stmt],
  statement: &Stmt,
  index: usize,
  start: usize,
  prior_open: Live,
  open: Live,
  settings: &Simplification<'_>,
) -> Live {
  let closure_slots = match statement {
    Stmt::Set(targets, values) => closure_destination(targets, values) & !prior_open,
    _ => Live::EMPTY,
  };
  let prior = index.checked_sub(1).and_then(|i| body.get(i));
  let mut first_bindings = closure_slots;
  if let Some(Stmt::Set(targets, values)) = prior {
    // An adjacent nil write still belongs to the original declaration.
    if matches!(values.as_slice(), [Nil]) {
      first_bindings &= !targets
        .iter()
        .fold(Live::EMPTY, |initialized, target| match target {
          Reg(register) => initialized | slot(*register),
          _ => initialized,
        });
    }
  }
  let mut pins = open & !first_bindings;
  if settings.optimization == OptimizationLevel::Roundtrip && start == index {
    if let Some(Stmt::Set(targets, values)) = prior {
      // Keep an initial scalar available when its assignment crosses the cut.
      if let ([Reg(register)], [K(_) | Bool(_) | Nil]) = (targets.as_slice(), values.as_slice()) {
        pins |= closure_slots & slot(*register);
      }
    }
  }
  pins
}

struct SimplifiedWindow {
  open: Live,
  live_out: Live,
  statements: Vec<Stmt>,
}

fn rejoin_capture_windows(
  body: &mut Vec<Stmt>,
  windows: Vec<SimplifiedWindow>,
  settings: &Simplification<'_>,
) {
  let mut windows = windows.into_iter().rev().peekable();
  while let Some(mut window) = windows.next() {
    let initial_open = window.open;
    while let Some(mut next) = windows.next_if(|next| {
      next.open != window.open
        && window.open & !next.open == Live::EMPTY
        && window.statements.len() + next.statements.len() <= OPTIMIZATION_WINDOW
    }) {
      let fresh = next.open & !window.open;
      if settings.optimization == OptimizationLevel::Roundtrip
        && window.open != initial_open
        && unfinished_constructor_uses(&window.statements, fresh)
      {
        simplify(
          &mut window.statements,
          window.live_out,
          Live::EMPTY,
          window.open,
          settings,
        );
      }
      window.statements.append(&mut next.statements);
      window.open = next.open;
      window.live_out = next.live_out;
    }
    if window.open != initial_open {
      simplify(
        &mut window.statements,
        window.live_out,
        Live::EMPTY,
        window.open,
        settings,
      );
    }
    body.append(&mut window.statements);
  }
}

fn window_boundaries(body: &[Stmt]) -> Vec<usize> {
  let count = body.len().saturating_sub(1) / OPTIMIZATION_WINDOW;
  if count == 0 {
    return Vec::new();
  }
  let mut boundaries = vec![(usize::MAX, usize::MAX, 0); count];
  let mut live = Live::EMPTY;
  for (index, stmt) in body.iter().enumerate().rev() {
    live = live_in(stmt, live, Live::EMPTY);
    let window = (index + OPTIMIZATION_WINDOW / 2) / OPTIMIZATION_WINDOW;
    if (1..=count).contains(&window) {
      let distance = index.abs_diff(window * OPTIMIZATION_WINDOW);
      if distance <= OPTIMIZATION_WINDOW / 16 {
        // Fewer live temporaries favor a cut between completed expressions.
        // Prefer the original boundary when it has the same liveness.
        let candidate = (live.count(), distance, index);
        boundaries[window - 1] = boundaries[window - 1].min(candidate);
      }
    }
  }
  boundaries.into_iter().map(|(_, _, index)| index).collect()
}

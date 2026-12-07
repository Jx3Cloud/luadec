//! Connect staged results and prepared destinations to the allocation on exit.

use super::{AssignmentFrame, AssignmentRewrite, PlanParallelAssignment};
use crate::ir::frames::{staged_store, AnalyzeReusedOperandFrame};
use crate::ir::origins::StatementOrigins;
use crate::ir::{Lift, Stmt};
use crate::pass::{Analyze, Plan};
use crate::registers::Registers;
use std::ops::Range;

#[derive(Clone, Copy, Default, Eq, PartialEq)]
pub(crate) enum AssignmentWindowRecovery {
  #[default]
  Disabled,
  StagedResults,
  PreparedOperands,
}

pub(super) struct AnalyzeAssignmentOperandWindow;

pub(super) struct AssignmentOperandWindow {
  last_store: usize,
  continuation: usize,
  staged_results: Range<usize>,
  target_reads: Registers,
}

impl Analyze<(&Lift<'_>, usize, usize)> for AnalyzeAssignmentOperandWindow {
  type Facts = Option<AssignmentOperandWindow>;

  fn analyze(&self, (lift, pc, next): (&Lift<'_>, usize, usize)) -> Self::Facts {
    let rhs_base = staged_store(lift.graph.lift(pc).ok()?.operation)?.source;
    // A descending source extends this assignment even if its store
    // touches only lower registers than the suffix seen so far.
    if staged_store(lift.graph.lift(next).ok()?.operation)
      .is_some_and(|store| store.source + 1 == rhs_base)
    {
      return None;
    }
    let mut top = rhs_base;
    let mut target_reads = Registers::EMPTY;
    for store in (0..=pc)
      .rev()
      .map_while(|at| staged_store(lift.graph.lift(at).ok()?.operation))
    {
      if store.source != top {
        break;
      }
      top += 1;
      target_reads |= store.target_reads;
    }
    Some(AssignmentOperandWindow {
      last_store: pc,
      continuation: next,
      staged_results: rhs_base..top,
      target_reads,
    })
  }
}

pub(super) struct PlanAssignmentOperandWindow<'lift, 'code> {
  pub lift: &'lift Lift<'code>,
  pub end: usize,
}

impl Plan<(&[Stmt], &StatementOrigins, AssignmentOperandWindow)>
  for PlanAssignmentOperandWindow<'_, '_>
{
  type Output = Option<AssignmentRewrite>;

  fn plan(
    &self,
    (body, origins, window): (&[Stmt], &StatementOrigins, AssignmentOperandWindow),
  ) -> Self::Output {
    let Self { lift, end } = *self;
    let include_prepared = lift.assignment_windows == AssignmentWindowRecovery::PreparedOperands;
    let staged = window.staged_results.len();
    if staged < 2 && !include_prepared {
      return None;
    }
    let rhs_base = window.staged_results.start;
    // Only slots observed in the LHS can extend the window below the
    // staged results. The assignment planner verifies their producers.
    let prepared = if include_prepared {
      (0..rhs_base)
        .rev()
        .take_while(|&slot| window.target_reads.contains(slot))
        .count()
    } else {
      0
    };
    for base in (rhs_base - prepared..=rhs_base).rev() {
      if !(AnalyzeReusedOperandFrame { base, end }).analyze((lift, window.continuation)) {
        continue;
      }
      let plan = PlanParallelAssignment {
        lift,
        frame: AssignmentFrame { base, reused: true },
        pc: window.last_store,
        next: window.continuation,
      };
      let Some(rewrite) = plan.plan((body, origins)) else {
        continue;
      };
      if matches!(&rewrite.statement, Stmt::Set(targets, _)
        if targets.len() == staged || include_prepared && targets.len() == staged + 1)
      {
        return Some(rewrite);
      }
    }
    None
  }
}

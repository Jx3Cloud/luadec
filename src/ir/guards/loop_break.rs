//! Group short-circuit tests whose fallthrough ends in `break`.

use super::super::lowering::RegionBounds;
use super::{Expr, Lift, Stmt};
use crate::pass::{Analyze, Plan};
use crate::registers::Registers;

pub(in crate::ir) struct PlanLoopBreakGuard<'a> {
  pub first: usize,
  pub bounds: &'a RegionBounds,
  pub prefix: &'a [Stmt],
}

struct BreakEdges {
  last_test: usize,
  break_jump: usize,
  continuation: usize,
  exit: usize,
  threaded_head: Option<usize>,
}

struct AnalyzeBreakEdges;

impl Analyze<(&Lift<'_>, &PlanLoopBreakGuard<'_>)> for AnalyzeBreakEdges {
  type Facts = Option<BreakEdges>;

  fn analyze(&self, (lift, plan): (&Lift<'_>, &PlanLoopBreakGuard<'_>)) -> Self::Facts {
    let PlanLoopBreakGuard {
      first,
      bounds,
      prefix,
    } = *plan;
    let exit = bounds.loop_exit?;
    if bounds.target(lift.target(first + 1)?) != exit {
      return None;
    }

    let head = bounds.start;
    // A while header can share its exit with a later body break. If the
    // prefix updates a loop-carried register, it already belongs to the body.
    let probing_while_head = lift
      .loop_headers()
      .get(&head)
      .is_some_and(|&latch| lift.unconditional_back_edge(latch) == Some(head))
      && prefix
        .iter()
        .all(|stmt| matches!(stmt, Stmt::Set(..) | Stmt::Call { .. }))
      && !updates_loop_carried_slot(lift, head, first);
    if probing_while_head {
      return None;
    }

    let mut test = first;
    for _ in 1..24 {
      let break_jump = test + 2;
      let continuation = break_jump + 1;
      let raw_jump = lift.target(test + 1)?;
      if lift.crosses_loop_header(first, break_jump) {
        return None;
      }
      // A plain latch can be bypassed by the test's continuing edge.
      // Both edges restart at the same instruction without modifying registers.
      let threaded_head = (continuation == bounds.end && continuation + 1 == exit)
        .then(|| lift.unconditional_back_edge(continuation))
        .flatten()
        .filter(|&head| head == raw_jump && head <= first);
      let skips_break = bounds.target(raw_jump) == continuation;
      if (skips_break || threaded_head.is_some())
        && continuation <= bounds.end
        && matches!(lift.ins(break_jump), Some((22, ..)))
        && bounds.target(lift.target(break_jump)?) == exit
        && !lift.has_external_entry(first, continuation)
      {
        return Some(BreakEdges {
          last_test: test,
          break_jump,
          continuation,
          exit,
          threaded_head,
        });
      }
      test = lift.next_guard_test(break_jump, bounds.end)?;
    }
    None
  }
}

fn updates_loop_carried_slot(lift: &Lift<'_>, head: usize, first_test: usize) -> bool {
  let carried = lift.live_at(head);
  (head..first_test)
    .filter_map(|pc| lift.graph.at(pc))
    .flat_map(|instruction| instruction.flow.successors.into_iter().flatten())
    .any(|(_, writes)| writes & carried != Registers::EMPTY)
}

impl Plan<&mut Lift<'_>> for PlanLoopBreakGuard<'_> {
  type Output = Option<(usize, Expr)>;

  fn plan(&self, lift: &mut Lift<'_>) -> Self::Output {
    let edges = AnalyzeBreakEdges.analyze((&*lift, self))?;
    let initial = lift.branch_predicate(self.first)?;
    let budget = lift.graph_budget;
    let condition = lift.join_guard_terms(
      self.first,
      edges.break_jump,
      initial,
      |raw_target| {
        let target = self.bounds.target(raw_target);
        if target == edges.exit {
          edges.break_jump
        } else if Some(raw_target) == edges.threaded_head {
          edges.continuation
        } else {
          target
        }
      },
      edges.continuation,
      |lift, start, test| lift.guard_operand(start, test, self.bounds.depth),
    );
    if let Some((_, condition)) = condition.filter(|(last, _)| *last == edges.last_test) {
      return Some((edges.continuation, condition));
    }
    lift.graph_budget = budget;
    None
  }
}

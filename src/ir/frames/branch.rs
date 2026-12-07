//! Find operand frames that hold a nil declaration across a branch.

use super::Lift;
use crate::bytecode::{Arity, BlockInstruction, Exit, Operation};
use crate::pass::Analyze;
use crate::registers::Registers;
use std::collections::BTreeSet;
use std::ops::Range;

const MAX_FRAME_WORDS: usize = 64;

pub(super) struct AnalyzeNilBranchFrame {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, BlockInstruction<'_>, Range<usize>)> for AnalyzeNilBranchFrame {
  type Facts = Option<usize>;

  fn analyze(
    &self,
    (lift, first, slots): (&Lift<'_>, BlockInstruction<'_>, Range<usize>),
  ) -> Self::Facts {
    let base = slots.end;
    if !matches!(first.operation, Operation::Load { destination, .. }
      | Operation::Method { destination, .. } if destination == base)
    {
      return None;
    }
    let end = self.end.min(first.pc + MAX_FRAME_WORDS);
    let successors = operand_frame_guard(lift, first.pc..end, slots.clone())?;
    branch_assignment_end(lift, successors, slots, end)
  }
}

fn operand_frame_guard(
  lift: &Lift<'_>,
  window: Range<usize>,
  slots: Range<usize>,
) -> Option<[usize; 2]> {
  let base = slots.end;
  let above = !Registers::below(base);
  // A separate frame may read older locals and its own producers. A read
  // of the cleared slots during setup can instead be a staged nil operand.
  let mut available = Registers::below(slots.start);
  for step in lift.graph.lift_block(window) {
    let step = step.ok()?;
    let flow = lift.graph.at(step.pc)?.flow;
    if let (Operation::Test(_), Exit::Branch { taken, skipped }) = (step.operation, step.exit) {
      let jump = lift.graph.lift(taken).ok()?;
      return (matches!(jump.operation, Operation::Jump)
        && lift.live_at(step.pc) & available & above != Registers::EMPTY)
        .then_some([taken, skipped]);
    }
    let [Some((_, writes)), None] = flow.successors else {
      return None;
    };
    if step.exit != Exit::Next
      || flow.reads & !available != Registers::EMPTY
      || writes == Registers::EMPTY
      || writes & !above != Registers::EMPTY
    {
      return None;
    }
    match step.operation {
      Operation::Load { .. } | Operation::Method { .. } | Operation::Clear { .. } => {}
      Operation::Call {
        callee,
        arguments,
        results: Arity::Fixed(_),
      } if matches!(arguments.count, Arity::Fixed(_)) => {
        available &= Registers::below(callee);
      }
      _ => return None,
    }
    available |= writes;
  }
  None
}

fn branch_assignment_end(
  lift: &Lift<'_>,
  successors: [usize; 2],
  slots: Range<usize>,
  end: usize,
) -> Option<usize> {
  let mut pending = BTreeSet::from(successors);
  let above = !Registers::below(slots.end + 1);
  while let Some(pc) = pending.pop_first() {
    // A single remaining position is the continuation shared by the
    // forward paths. Look for assignments while those paths are distinct.
    if pending.is_empty() || pc >= end {
      break;
    }
    let step = lift.graph.lift(pc).ok()?;
    let flow = lift.graph.at(pc)?.flow;
    if matches!(step.operation, Operation::Load { destination, .. }
      if slots.contains(&destination))
      && flow.reads & above != Registers::EMPTY
    {
      return Some(step.end);
    }
    if !matches!(step.operation, Operation::Close(first) if first < slots.end) {
      pending.extend(
        flow
          .successors
          .into_iter()
          .flatten()
          .map(|(next, _)| next)
          .filter(|next| *next > pc),
      );
    }
  }
  None
}

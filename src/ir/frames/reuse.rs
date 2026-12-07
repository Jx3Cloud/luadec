//! Find reuse of a completed operand window along its continuing paths.

use super::{AnalyzeArithmeticOperandFrame, AnalyzeNumericIteratorFrame};
use crate::bytecode::{Arity, Exit, Operation, Values};
use crate::ir::Lift;
use crate::pass::Analyze;
use crate::registers::Registers;
use std::collections::BTreeSet;

pub(in crate::ir) struct AnalyzeReusedOperandFrame {
  pub base: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeReusedOperandFrame {
  type Facts = bool;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> bool {
    let window = !Registers::below(self.base);
    if start >= self.end
      || (lift.live_at(start) | lift.captured_at(start)) & window != Registers::EMPTY
    {
      return false;
    }

    let mut pending = BTreeSet::from([start]);
    let mut reused = false;
    for _ in 0..64 {
      let Some(pc) = pending.pop_first() else {
        return reused;
      };
      if pc >= self.end {
        return false;
      }
      let Ok(step) = lift.graph.lift(pc) else {
        return false;
      };
      let Some(instruction) = lift.graph.at(pc) else {
        return false;
      };
      let flow = instruction.flow;
      let edges = flow.successors.into_iter().flatten();
      if flow.reads & window != Registers::EMPTY {
        return false;
      }

      if edges
        .clone()
        .any(|(_, writes)| writes & window != Registers::EMPTY)
      {
        if step.exit != Exit::Next {
          return false;
        }
        // A write to the window needs evidence of allocation. A dead
        // result may still belong to a local whose slot stays reserved.
        let base = lift
          .assignment_reuse_base(pc, self.end, false)
          .or_else(|| lift.prepared_assignment_base(pc, self.end))
          .or_else(|| lift.closure_frame_base(pc, self.end))
          .or_else(|| AnalyzeArithmeticOperandFrame { end: self.end }.analyze((lift, pc)))
          .or_else(|| AnalyzeNumericIteratorFrame { end: self.end }.analyze((lift, pc)));
        if base != Some(self.base) {
          return false;
        }
        reused = true;
        continue;
      }

      // These operations use the VM stack beyond their explicit writes.
      if matches!(
        step.operation,
        Operation::Call { .. }
          | Operation::IteratorStep { .. }
          | Operation::Vararg(Values {
            count: Arity::Open,
            ..
          })
      ) || edges.clone().any(|(next, _)| next <= pc)
      {
        return false;
      }
      // A path that terminates with no reads from the window supplies no
      // evidence, but it does not prevent another path from proving reuse.
      pending.extend(edges.map(|(next, _)| next));
    }
    false
  }
}

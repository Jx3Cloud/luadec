//! Find reuse of a completed operand window along its continuing paths.

use super::{
  AnalyzeArithmeticOperandFrame, AnalyzeNumericIteratorFrame, AnalyzeOperandFramePaths,
  FramePathStep,
};
use crate::bytecode::{Arity, Exit, Operation, Values};
use crate::ir::Lift;
use crate::pass::Analyze;
use crate::registers::{slot, Registers};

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

    let entries = [start];
    AnalyzeOperandFramePaths.analyze((lift, entries.as_slice(), |pc| {
      if pc >= self.end {
        return None;
      }
      let step = lift.graph.lift(pc).ok()?;
      let flow = lift.graph.at(pc)?.flow;
      if flow.reads & window != Registers::EMPTY {
        return None;
      }

      if flow
        .successors
        .into_iter()
        .flatten()
        .any(|(_, writes)| writes & window != Registers::EMPTY)
      {
        if step.exit != Exit::Next {
          return None;
        }
        // A write to the window needs evidence of allocation. A dead
        // result may still belong to a local whose slot stays reserved.
        let base = lift
          .assignment_reuse_base(pc, self.end, false)
          .or_else(|| lift.prepared_assignment_base(pc, self.end))
          .or_else(|| lift.closure_frame_base(pc, self.end))
          .or_else(|| AnalyzeArithmeticOperandFrame { end: self.end }.analyze((lift, pc)))
          .or_else(|| AnalyzeNumericIteratorFrame { end: self.end }.analyze((lift, pc)));
        return base
          .filter(|&base| base == self.base)
          .map(FramePathStep::Allocate);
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
      ) {
        return None;
      }
      // A path that terminates with no reads from the window supplies no
      // evidence, but it does not prevent another path from proving reuse.
      Some(FramePathStep::Follow)
    }))
      == Some(slot(self.base))
  }
}

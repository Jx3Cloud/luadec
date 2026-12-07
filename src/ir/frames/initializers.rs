//! Identify occupied slots from the next independent value preparations.

use super::Lift;
use crate::bytecode::{BlockInstruction, Exit, Operation, RegisterValue};
use crate::pass::Analyze;
use crate::registers::{slot, Registers};

const MAX_SETUP_WORDS: usize = 32;

pub(in crate::ir) struct AnalyzeAdjacentValueFrames {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeAdjacentValueFrames {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> Option<usize> {
    let first = lift.graph.lift(start).ok()?;
    let Operation::Load {
      destination: base, ..
    } = first.operation
    else {
      return None;
    };
    let lower = Registers::below(base);
    if first.exit != Exit::Next
      || (lift.live_at(start) | lift.captured_at(start)) & !lower != Registers::EMPTY
    {
      return None;
    }
    let occupied = lower | slot(base);
    for step in lift
      .graph
      .lift_block(first.end..self.end.min(start + MAX_SETUP_WORDS))
    {
      let step = step.ok()?;
      let (Operation::Load { destination, .. }, Exit::Next) = (step.operation, step.exit) else {
        return None;
      };
      let reads = lift.graph.at(step.pc)?.flow.reads;
      if destination == base && reads & !occupied == Registers::EMPTY {
        continue;
      }
      // The first value persists when an independent preparation opens
      // the next slot. Both slots were free on entry to the first one.
      return (destination == base + 1
        && reads & !lower == Registers::EMPTY
        && lift.live_at(step.end).contains(base)
        && !lift.has_external_entry(start, step.end))
      .then_some(base);
    }
    None
  }
}

pub(in crate::ir) struct AnalyzeConditionOperandFrame {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, BlockInstruction<'_>, usize)> for AnalyzeConditionOperandFrame {
  type Facts = bool;

  fn analyze(
    &self,
    (lift, initializer, register): (&Lift<'_>, BlockInstruction<'_>, usize),
  ) -> bool {
    let start = initializer.end;
    let base = register + 1;
    if (lift.captured_at(initializer.pc) | lift.live_at(start)).contains(register)
      || !lift.graph.lift(start).is_ok_and(|first| {
        matches!(
          (first.operation, first.exit),
          (Operation::Load { destination, .. } | Operation::Method { destination, .. }, Exit::Next)
            if destination == base
        )
      })
    {
      return false;
    }
    let Some(test) = lift.next_guard_test(start, self.end) else {
      return false;
    };
    // The condition uses this temporary on its test and releases it on
    // both edges. The lower slot was reserved throughout its setup.
    lift
      .graph
      .at(test)
      .is_some_and(|test| test.flow.reads.contains(base))
      && lift.dead_on_edges(test, slot(base))
      && !lift.has_external_entry(start, test + 2)
      && (start..test).all(|pc| {
        lift.graph.at(pc).is_some_and(|step| {
          matches!(step.flow.successors, [Some((next, written)), None]
            if next == pc + 1 && written & Registers::below(base) == Registers::EMPTY)
        })
      })
  }
}

pub(in crate::ir) struct AnalyzeReassignedInitializerFrame {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, BlockInstruction<'_>, usize)> for AnalyzeReassignedInitializerFrame {
  type Facts = bool;

  fn analyze(
    &self,
    (lift, initializer, register): (&Lift<'_>, BlockInstruction<'_>, usize),
  ) -> bool {
    if initializer.exit != Exit::Next
      || (lift.captured_at(initializer.pc) | lift.live_at(initializer.end)).contains(register)
    {
      return false;
    }
    let mut base = register + 1;
    let mut reassigned = Registers::EMPTY;
    let limit = self.end.min(initializer.end + MAX_SETUP_WORDS);
    for step in lift.graph.lift_block(initializer.end..limit) {
      let Ok(step) = step else { return false };
      match (step.operation, step.exit) {
        (
          Operation::Load {
            destination,
            value: RegisterValue::Constant(_) | RegisterValue::Boolean(_),
          },
          Exit::Next,
        ) if destination == base && reassigned == Registers::EMPTY => base += 1,
        (Operation::Load { destination, .. }, Exit::Next)
          if destination < base
            && lift
              .graph
              .at(step.pc)
              .is_some_and(|at| at.flow.reads & !Registers::below(base) == Registers::EMPTY) =>
        {
          reassigned |= slot(destination);
        }
        _ => {
          // A direct write replaces the unread value. The next operand
          // frame starts above the replacement while its slot stays live.
          return reassigned.contains(register)
            && lift.live_at(step.pc).contains(register)
            && !lift.has_external_entry(initializer.pc, step.end)
            && (lift.prepared_value_base(step.pc, self.end) == Some(base)
              || lift.assignment_reuse_base(step.pc, self.end, false) == Some(base)
              || (AnalyzeAdjacentValueFrames { end: self.end }).analyze((lift, step.pc))
                == Some(base));
        }
      }
    }
    false
  }
}

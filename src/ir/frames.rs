//! Find the first operand frame reached along forward control-flow paths.

use super::Lift;
use crate::bytecode::{Arity, Exit, Operation, RegisterValue};
use crate::pass::Analyze;
use crate::registers::Registers;
use crate::source::OptimizationLevel;
use std::collections::BTreeSet;

pub(super) struct AnalyzeFrameFrontier {
  pub reserved: usize,
  pub end: usize,
}

pub(super) struct AnalyzeInitializerFrame {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeInitializerFrame {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let instruction = lift.graph.lift(start).ok()?;
    let (first, last) = match (instruction.operation, instruction.exit) {
      (
        Operation::Load {
          destination,
          value: RegisterValue::Constant(_) | RegisterValue::Boolean(_),
        },
        Exit::Next,
      ) => (destination, destination),
      (Operation::Clear { first, last }, Exit::Next) => (first, last),
      _ => return None,
    };
    let next = last + 1;
    if lift.prepared_value_base(instruction.end, self.end) != Some(next) {
      return None;
    }
    // The initializer remains live beyond the next call or test. Its
    // slot is already set aside when the later operand frame opens.
    let limit = self.end.min(instruction.end + 32);
    let mut pc = instruction.end;
    while pc < limit {
      let instruction = lift.graph.lift(pc).ok()?;
      let flow = lift.graph.at(pc)?.flow;
      match instruction.operation {
        Operation::Call { callee, .. } if callee == next => {
          return lift
            .live_at(instruction.end)
            .contains(first)
            .then_some(first);
        }
        Operation::Test(_) if flow.reads.contains(next) => {
          let (taken, skipped) = instruction.exit.branch()?;
          return (lift.live_at(taken) | lift.live_at(skipped))
            .contains(first)
            .then_some(first);
        }
        _ if lift
          .graph
          .value_destination(pc)
          .is_some_and(|dst| dst >= next) =>
        {
          pc = instruction.end;
        }
        _ => return None,
      }
    }
    None
  }
}

impl Analyze<(&Lift<'_>, &[usize])> for AnalyzeFrameFrontier {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, entries): (&Lift<'_>, &[usize])) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let reserved = self.reserved;
    let higher = !Registers::below(reserved + 1);
    let mut pending: BTreeSet<_> = entries.iter().copied().collect();
    let mut lowest: Option<usize> = None;
    for _ in 0..64 {
      let Some(pc) = pending.pop_first() else {
        return lowest;
      };
      if pc >= self.end {
        return None;
      }
      let instruction = lift.graph.lift(pc).ok()?;
      let flow = lift.graph.at(pc)?.flow;
      match (instruction.operation, instruction.exit) {
        (Operation::Return(values), _)
          if matches!(values.count, Arity::Fixed(0 | 1))
            && flow.reads & higher == Registers::EMPTY => {}
        (Operation::Jump, Exit::Jump(target)) if target > pc => {
          pending.insert(target);
        }
        (Operation::Test(_), Exit::Branch { taken, skipped })
          if flow.reads & higher == Registers::EMPTY
            && matches!(lift.graph.lift(taken).ok()?.operation, Operation::Jump) =>
        {
          pending.extend([taken, skipped]);
        }
        (Operation::Store(_), Exit::Next) if flow.reads & higher == Registers::EMPTY => {
          pending.insert(instruction.end);
        }
        (Operation::Load { destination, .. }, Exit::Next)
          if destination < reserved && flow.reads & higher == Registers::EMPTY =>
        {
          pending.insert(instruction.end);
        }
        _ => {
          let base = lift
            .prepared_value_base(pc, self.end)
            .or_else(|| lift.assignment_reuse_base(pc, self.end, false))?;
          if base <= reserved {
            return None;
          }
          lowest = Some(lowest.map_or(base, |prior| prior.min(base)));
        }
      }
    }
    None
  }
}

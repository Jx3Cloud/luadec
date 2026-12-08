//! Keep arithmetic operands whose slots were reserved by an earlier statement.

use crate::bytecode::{Arity, BlockInstruction, Exit, Operand, Operation, RegisterValue};
use crate::ir::frames::AnalyzeFrameFrontier;
use crate::ir::Lift;
use crate::pass::Analyze;
use crate::registers::{range, Registers};
use crate::source::OptimizationLevel;

impl Lift<'_> {
  pub(in crate::ir) fn local_arithmetic_reassignment(&self, pc: usize) -> Option<usize> {
    let (12..=17, local, temporary, constant, _) = self.ins(pc)? else {
      return None;
    };
    let producer = pc.checked_sub(1)?;
    // A higher temporary reads the old value before arithmetic writes
    // back into its slot.
    (temporary > local
      && temporary < 256
      && constant >= 256
      && matches!(self.ins(producer), Some((12..=17, dst, left, right, _))
        if dst == temporary && (left == local || right == local)))
    .then_some(local)
  }
}

pub(in crate::ir) struct AnalyzeArithmeticOperandBinding {
  pub start: usize,
  pub pc: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize, usize)> for AnalyzeArithmeticOperandBinding {
  type Facts = bool;

  fn analyze(&self, (lift, target, operand): (&Lift<'_>, usize, usize)) -> bool {
    if lift.optimization != OptimizationLevel::Roundtrip
      || operand <= target
      || operand >= usize::from(lift.f.signature[3])
    {
      return false;
    }
    let setup = AnalyzeRegisterProducer {
      start: self.start.max(self.pc.saturating_sub(16)),
      consumer: self.pc,
    };
    let Some(producer) = setup
      .analyze((lift, operand))
      .filter(|p| p.only_higher_loads)
    else {
      return false;
    };
    let next = self.pc + 1;
    match producer.instruction.operation {
      Operation::Call {
        callee,
        results: Arity::Fixed(1),
        ..
      } if callee == operand => {
        // A new frame starts above the call result after its last use.
        let frame = !Registers::below(operand);
        !producer.read_during_setup
          && next < self.end
          && lift.live_at(next) & frame == Registers::EMPTY
          && (AnalyzeFrameFrontier {
            reserved: operand,
            end: self.end,
          })
          .analyze((lift, &[next]))
            == Some(operand + 1)
          && !lift.enters_span_after_start(producer.instruction.pc, next)
      }
      Operation::Load {
        destination,
        value: RegisterValue::Arithmetic { left, right, .. },
      } if destination == operand => {
        let update = producer.instruction.pc;
        if self.updates_local_from_call(lift, update, operand, [left, right]) {
          return true;
        }
        let local = Operand::Register(operand);
        let input = match (left, right) {
          (left, input) if left == local => input,
          (input, right) if right == local => input,
          _ => return false,
        };
        if !matches!(input, Operand::Register(scratch) if scratch > operand
          && update.checked_sub(1).and_then(|pc| lift.graph.value_destination(pc)) == Some(scratch))
        {
          return false;
        }
        // The earlier copy occupied its own slot. The update prepares
        // its input above that slot and writes back before the next use.
        let initializer = AnalyzeRegisterProducer {
          start: self.start.max(update.saturating_sub(32)),
          consumer: update,
        };
        initializer.analyze((lift, operand)).is_some_and(|initial| {
          matches!(initial.instruction.operation,
            Operation::Load { destination, value: RegisterValue::Copy(source) }
              if destination == operand && source < operand)
            && !lift.has_external_entry(initial.instruction.pc, next)
        })
      }
      _ => false,
    }
  }
}

impl AnalyzeArithmeticOperandBinding {
  fn updates_local_from_call(
    &self,
    lift: &Lift<'_>,
    update: usize,
    local: usize,
    inputs: [Operand; 2],
  ) -> bool {
    let Some(base) = inputs
      .into_iter()
      .filter_map(|operand| match operand {
        Operand::Register(register) => Some(register),
        Operand::Constant(_) => None,
      })
      .min()
      .filter(|&base| base > local)
    else {
      return false;
    };
    let start = self.start.max(update.saturating_sub(32));
    let initializer = AnalyzeRegisterProducer {
      start,
      consumer: update,
    };
    // An arithmetic update can read and replace the first local from a
    // multi-result call while another result still occupies its slot.
    if initializer.analyze((lift, local)).is_some_and(|prior| {
      prior.read_during_setup
        && matches!(prior.instruction.operation,
          Operation::Call { callee, results: Arity::Fixed(count @ 2..), .. }
            if callee == local && base >= callee + count
              && lift.live_at(self.pc) & range(callee + 1, callee + count) != Registers::EMPTY)
        && (prior.instruction.end..update).all(|pc| {
          lift
            .graph
            .value_destination(pc)
            .is_some_and(|slot| slot >= base)
        })
        && !lift.has_external_entry(prior.instruction.pc, self.pc + 1)
    }) {
      return true;
    }
    let Some(result) = initializer
      .analyze((lift, base))
      .filter(|result| result.only_higher_loads)
    else {
      return false;
    };
    if !matches!(result.instruction.operation, Operation::Call { callee, results: Arity::Fixed(1), .. }
      if callee == base)
    {
      return false;
    }
    let setup = AnalyzeRegisterProducer {
      start,
      consumer: result.instruction.pc,
    };
    // The call setup reads the old binding. The arithmetic then stores
    // the result back into the same slot below the call's operand frame.
    setup.analyze((lift, local)).is_some_and(|prior| {
      prior.read_during_setup
        && matches!(
          prior.instruction.operation,
          Operation::Call {
            results: Arity::Fixed(_),
            ..
          } | Operation::Load {
            value: RegisterValue::Copy(_),
            ..
          }
        )
        && !lift.has_external_entry(prior.instruction.pc, self.pc + 1)
    })
  }
}

struct AnalyzeRegisterProducer {
  start: usize,
  consumer: usize,
}

struct RegisterProducer<'code> {
  instruction: BlockInstruction<'code>,
  only_higher_loads: bool,
  read_during_setup: bool,
}

impl<'code> Analyze<(&Lift<'code>, usize)> for AnalyzeRegisterProducer {
  type Facts = Option<RegisterProducer<'code>>;

  fn analyze(&self, (lift, register): (&Lift<'code>, usize)) -> Self::Facts {
    let mut only_higher_loads = true;
    let mut read_during_setup = false;
    for pc in (self.start..self.consumer).rev() {
      let instruction = lift.graph.lift(pc).ok()?;
      let flow = lift.graph.at(pc)?.flow;
      let [Some((next, writes)), None] = flow.successors else {
        return None;
      };
      if instruction.exit != Exit::Next || next != pc + 1 {
        return None;
      }
      if writes.contains(register) {
        return Some(RegisterProducer {
          instruction,
          only_higher_loads,
          read_during_setup,
        });
      }
      only_higher_loads &= matches!(instruction.operation,
        Operation::Load { destination, .. } if destination > register);
      read_during_setup |= flow.reads.contains(register);
    }
    None
  }
}

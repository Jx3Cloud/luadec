//! Group the producers of an open call's callee and argument window.

use super::CallFrameInput;
use crate::bytecode::{Arity, BlockInstruction, Exit, Operation, Values};
use crate::ir::origins::OperandGroup;
use crate::ir::{Expr, Lift, Stmt};
use crate::pass::{Analyze, Plan};
use crate::registers::{range, slot, Registers};
use crate::source::OptimizationLevel;

pub(super) struct PlanOpenCallFrame;

impl Plan<CallFrameInput<'_, '_>> for PlanOpenCallFrame {
  type Output = Option<(Expr, OperandGroup)>;

  fn plan(&self, input: CallFrameInput<'_, '_>) -> Self::Output {
    let CallFrameInput {
      lift,
      instruction,
      call,
      body,
      origins,
      ..
    } = input;
    let frame = AnalyzeOpenCall.analyze((&*lift, instruction))?;
    let enclosing = Registers::below(frame.base);
    let captured = lift.captured_at(instruction.pc);
    let mut inputs = call.reads() & !enclosing;
    let mut consumer = Stmt::Return {
      base: None,
      values: vec![call.clone()],
    };
    let mut writes = Registers::EMPTY;
    for (index, statement) in body.iter().enumerate().rev() {
      let Stmt::Set(targets, values) = statement else {
        return None;
      };
      let ([Expr::Reg(register)], [value]) = (targets.as_slice(), values.as_slice()) else {
        return None;
      };
      if !inputs.contains(*register)
        || !crate::simplify::substitute(&mut consumer, *register, value, captured)
      {
        return None;
      }
      writes |= slot(*register);
      let Stmt::Return { values, .. } = &mut consumer else {
        unreachable!()
      };
      if matches!(value, Expr::Field(..)) {
        crate::simplify::simplify_expr(&mut values[0], captured, &lift.f.constants);
      }
      inputs = values[0].reads() & !enclosing;
      if inputs == Registers::EMPTY {
        let origin = origins.operand_at(index)?;
        if writes != range(frame.base, frame.base + writes.count())
          || writes & captured != Registers::EMPTY
          || !lift
            .graph
            .lift_block(origin.instruction..instruction.pc)
            .all(|step| {
              step.is_ok_and(|step| {
                step.exit == Exit::Next
                  && matches!(
                    step.operation,
                    Operation::Load { .. }
                      | Operation::Method { .. }
                      | Operation::Call { .. }
                      | Operation::Vararg(_)
                  )
              })
            })
          || lift.has_external_entry(origin.instruction, instruction.end)
          || lift.live_subset(instruction.end, writes & !frame.results) != Registers::EMPTY
        {
          return None;
        }
        return Some((
          values.pop()?,
          OperandGroup {
            origin,
            continuation: instruction.end,
          },
        ));
      }
    }
    None
  }
}

struct AnalyzeOpenCall;

struct OpenCallFrame {
  base: usize,
  results: Registers,
}

impl<'code> Analyze<(&Lift<'code>, BlockInstruction<'code>)> for AnalyzeOpenCall {
  type Facts = Option<OpenCallFrame>;

  fn analyze(&self, (lift, instruction): (&Lift<'code>, BlockInstruction<'code>)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (base, results) = match instruction.operation {
      Operation::Call {
        callee,
        arguments: Values {
          count: Arity::Open, ..
        },
        results: Arity::Fixed(count),
      } => (callee, range(callee, callee + count)),
      Operation::TailCall {
        callee,
        arguments: Values {
          count: Arity::Open, ..
        },
      } if matches!(lift.graph.lift(instruction.end).ok()?.operation,
        Operation::Return(Values { first, count: Arity::Open }) if first == callee) =>
      {
        // A native tail callee resumes at the open return. That return
        // takes the new results instead of the call's old scratch slots.
        (callee, !Registers::below(callee))
      }
      _ => return None,
    };
    Some(OpenCallFrame { base, results })
  }
}

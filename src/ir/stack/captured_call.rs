//! Keep a call frame together when an argument creates a local capture.

use super::CallFrameInput;
use crate::bytecode::{Arity, Operation, Values};
use crate::ir::{origins::OperandGroup, Expr};
use crate::pass::Plan;
use crate::registers::{range, Registers};
use crate::simplify::{CapturedCallOperands, PlanCapturedCallOperands};
use crate::source::OptimizationLevel;

pub(super) struct PlanCapturedCallFrame;

impl Plan<&CallFrameInput<'_, '_>> for PlanCapturedCallFrame {
  type Output = Option<(Expr, OperandGroup)>;

  fn plan(&self, input: &CallFrameInput<'_, '_>) -> Self::Output {
    let lift = &*input.lift;
    let instruction = input.instruction;
    let Operation::Call {
      callee,
      arguments: Values {
        count: Arity::Fixed(arguments),
        ..
      },
      results: Arity::Fixed(0),
    } = instruction.operation
    else {
      return None;
    };
    let frame = range(callee, callee + arguments + 1);
    if lift.optimization != OptimizationLevel::Roundtrip
      || arguments == 0
      || lift.all_captures & frame == Registers::EMPTY
    {
      return None;
    }
    let continuation = instruction.end;
    // A subsequent closure can capture a slot we are still using as
    // scratch here. Use the captures and liveness at this call site.
    let (start, call) = PlanCapturedCallOperands.plan(CapturedCallOperands {
      setup: input.body,
      call: input.call,
      open: lift.captured_at(instruction.pc),
      live_after: lift.live_at(continuation),
      cells: Registers::EMPTY,
      constants: &lift.f.constants,
    })?;
    let origin = input.origins.operand_at(start)?;
    if lift.has_external_entry(origin.instruction, continuation)
      || lift.graph.captures_in(continuation..lift.f.code.len()) & frame == Registers::EMPTY
    {
      return None;
    }
    Some((
      call,
      OperandGroup {
        origin,
        continuation,
      },
    ))
  }
}

//! Keep call operands together when a later capture reuses their slots.

use super::CallFrameInput;
use crate::bytecode::{Arity, Operation, RegisterValue, Test, Values};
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
      results: Arity::Fixed(results @ 0..=1),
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
    if results == 1 {
      let next = lift.graph.lift(continuation).ok()?;
      let consumes_result = match next.operation {
        Operation::Test(Test::Truth { register, .. }) => register == callee,
        Operation::Load {
          destination,
          value: RegisterValue::Copy(source),
        } => source == callee && destination < callee && !lift.live_at(next.end).contains(callee),
        _ => false,
      };
      if !consumes_result {
        return None;
      }
    }
    // A subsequent closure can capture a slot we are still using as
    // scratch here. Use the captures and liveness at this call site.
    // A live call result replaces the previous operand in the base slot.
    let (start, call) = PlanCapturedCallOperands.plan(CapturedCallOperands {
      setup: input.body,
      call: input.call,
      open: lift.captured_at(instruction.pc),
      live_after: lift.live_at(continuation) & !range(callee, callee + results),
      cells: Registers::EMPTY,
      constants: &lift.f.constants,
      require_argument_capture: results == 0
        && !discarded_call_before_field_test(lift, instruction.pc, continuation, callee, arguments),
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

fn discarded_call_before_field_test(
  lift: &crate::ir::Lift<'_>,
  call: usize,
  next: usize,
  callee: usize,
  arguments: usize,
) -> bool {
  let Some(start) = call.checked_sub(arguments + 1) else {
    return false;
  };
  // The call copies older bindings into its frame. A following field
  // test overwrites the callee before a later closure can capture it.
  matches!(lift.ins(start), Some((5, into, ..)) if into == callee)
    && (start + 1..call).enumerate().all(|(offset, pc)| {
      matches!(lift.ins(pc), Some((0, into, from, ..))
        if into == callee + 1 + offset && from < callee)
    })
    && matches!(lift.ins(next), Some((4 | 5, into, ..)) if into == callee)
    && matches!(lift.ins(next + 1), Some((6, into, receiver, ..))
      if into == callee && receiver == callee)
    && matches!(lift.ins(next + 2), Some((26, tested, ..)) if tested == callee)
    && lift.plain_jump_target(next + 3).is_some()
}

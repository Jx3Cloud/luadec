//! Keep call operands together when a closure in another scope reuses their slots.

use super::CallFrameInput;
use crate::bytecode::{Arity, Operation, RegisterValue, Test, Values};
use crate::ir::{origins::OperandGroup, Expr, Lift};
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
      || lift.all_captures & frame == Registers::EMPTY
    {
      return None;
    }
    let continuation = instruction.end;
    let future_capture = lift.graph.captures_in(continuation..lift.f.code.len()) & frame;
    let concatenates_result = results == 1 && call_starts_concatenation(lift, continuation, callee);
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
      if !concatenates_result
        && (!consumes_result || arguments == 0 || future_capture == Registers::EMPTY)
      {
        return None;
      }
    }
    let reuses_closed_slot = results == 0 && future_capture == Registers::EMPTY;
    let before_guard_or_exit = results == 0
      && discarded_call_before_guard_or_exit(lift, instruction.pc, continuation, callee, arguments);
    if results == 0 && arguments == 0 && !reuses_closed_slot && !before_guard_or_exit {
      return None;
    }
    // A closure in another region can capture a slot that this call
    // uses as scratch. Use the captures and liveness at this site.
    // A live call result replaces the previous operand in the base slot.
    let (start, call) = PlanCapturedCallOperands.plan(CapturedCallOperands {
      setup: input.body,
      call: input.call,
      open: lift.captured_at(instruction.pc),
      live_after: lift.live_at(continuation) & !range(callee, callee + results),
      cells: Registers::EMPTY,
      constants: &lift.f.constants,
      require_argument_capture: results == 0 && !reuses_closed_slot && !before_guard_or_exit,
    })?;
    let origin = input.origins.operand_at(start)?;
    if lift.has_external_entry(origin.instruction, continuation)
      || reuses_closed_slot
        && !matches!(lift.ins(origin.instruction), Some((4 | 5, into, ..)) if into == callee)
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

fn call_starts_concatenation(lift: &Lift<'_>, next: usize, callee: usize) -> bool {
  matches!(lift.ins(next), Some((4 | 5, into, ..)) if into == callee + 1)
    && matches!(lift.ins(next + 1), Some((6, into, table, key, _))
      if into == callee + 1 && table == into && key >= 256)
    && matches!(lift.ins(next + 2), Some((21, into, first, last, _))
      if into == callee && first == callee && last == callee + 1)
}

fn discarded_call_before_guard_or_exit(
  lift: &Lift<'_>,
  call: usize,
  next: usize,
  callee: usize,
  arguments: usize,
) -> bool {
  let returns = matches!(lift.ins(next), Some((30, _, 1, ..)));
  let reloads_callee = matches!(lift.ins(next), Some((4 | 5, into, ..)) if into == callee);
  if arguments == 0 {
    return returns
      || reloads_callee
      || lift
        .plain_jump_target(next)
        .is_some_and(|target| target > next);
  }
  let Some(start) = call.checked_sub(arguments + 1) else {
    return false;
  };
  // Arguments copied from lower bindings or constants have no nested frame.
  matches!(lift.ins(start), Some((5, into, ..)) if into == callee)
    && (start + 1..call).enumerate().all(|(offset, pc)| {
      let argument = callee + 1 + offset;
      matches!(lift.ins(pc), Some((0, into, from, ..)) if into == argument && from < callee)
        || matches!(lift.ins(pc), Some((1, into, ..)) if into == argument)
    })
    && (returns
      || reloads_callee
        && matches!(lift.ins(next + 1), Some((6, into, table, ..))
          if into == callee && table == callee)
        && matches!(lift.ins(next + 2), Some((23..=26, ..)))
        && lift.plain_jump_target(next + 3).is_some())
}

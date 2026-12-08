//! Keep call operands together when a closure in another scope reuses their slots.

use super::CallFrameInput;
use crate::bytecode::{Arity, Operand, Operation, RegisterValue, Test, Values};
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
    let feeds_field = results == 1
      && arguments == 0
      && matches!(lift.ins(continuation), Some((6, into, table, key, _))
        if into == callee + 1 && table == callee && key >= 256)
      && matches!(instruction.pc.checked_sub(1).and_then(|pc| lift.ins(pc)),
        Some((4 | 5, into, ..)) if into == callee);
    let returns_after_truth_test = results == 1
      && matches!(lift.ins(continuation), Some((26, tested, ..)) if tested == callee)
      && matches!(lift.ins(continuation + 2), Some((30, _, 1, ..)))
      && lift.plain_jump_target(continuation + 1).is_some_and(
        |target| matches!(lift.ins(target), Some((4 | 5, into, ..)) if into == callee),
      );
    if results == 1 {
      let next = lift.graph.lift(continuation).ok()?;
      let consumes_result = match next.operation {
        Operation::Test(Test::Truth { register, .. }) => register == callee,
        Operation::Test(Test::Compare { left, right, .. }) => {
          matches!((left, right), (Operand::Register(result), Operand::Constant(_))
            | (Operand::Constant(_), Operand::Register(result)) if result == callee)
            && prepares_field_comparison_call(lift, instruction.pc, callee, arguments)
        }
        Operation::Method {
          destination,
          receiver,
          ..
        } => receiver == callee && (destination == callee || destination == callee + 1),
        Operation::Load {
          destination,
          value: RegisterValue::Copy(source),
        } => source == callee && destination < callee && !lift.live_at(next.end).contains(callee),
        _ => false,
      };
      if !concatenates_result
        && !feeds_field
        && !returns_after_truth_test
        && (!consumes_result || arguments == 0 || future_capture == Registers::EMPTY)
      {
        return None;
      }
    }
    let reuses_closed_slot = results == 0 && future_capture == Registers::EMPTY;
    let before_guard_or_exit = results == 0
      && (discarded_call_before_guard_or_exit(
        lift,
        instruction.pc,
        continuation,
        callee,
        arguments,
      ) || discarded_call_before_receiver_chain(
        lift,
        instruction.pc,
        continuation,
        callee,
        arguments,
      ));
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

fn prepares_field_comparison_call(
  lift: &Lift<'_>,
  call: usize,
  callee: usize,
  arguments: usize,
) -> bool {
  let Some(start) = call.checked_sub(arguments + 2) else {
    return false;
  };
  arguments >= 2
    && matches!(lift.ins(start), Some((4 | 5, into, ..)) if into == callee)
    && matches!(lift.ins(start + 1), Some((6, into, receiver, key, _))
      if into == callee && receiver == callee && key >= 256)
    && matches!(lift.ins(start + 2), Some((0, into, source, ..))
      if into == callee + 1 && source < callee)
    && (start + 3..call).enumerate().all(|(offset, pc)| {
      let argument = callee + 2 + offset;
      matches!(lift.ins(pc), Some((1, into, ..)) if into == argument)
        || matches!(lift.ins(pc), Some((0, into, source, ..))
          if into == argument && source < callee)
    })
}

fn discarded_call_before_receiver_chain(
  lift: &Lift<'_>,
  call: usize,
  next: usize,
  base: usize,
  arguments: usize,
) -> bool {
  let Some(start) = call.checked_sub(2 + arguments) else {
    return false;
  };
  let new_receiver = matches!(lift.ins(next),Some((4 | 5, out,..)) if out==base)
    && matches!(lift.ins(next+1),Some((11, out, receiver,..)) if out==base && receiver==base);
  let exit = next + usize::from(matches!(lift.ins(next), Some((35, ..))));
  let terminal = lift
    .plain_jump_target(exit)
    .is_some_and(|target| target > exit && matches!(lift.ins(target), Some((30, _, 1, ..))));
  (new_receiver || terminal)
    && matches!(lift.ins(start),Some((4 | 5, out,..)) if out==base)
    && matches!(lift.ins(start+1),Some((6, out, receiver, key,_)) if out==base && receiver==base && key>=256)
    && (start + 2..call).enumerate().all(|(offset, pc)| {
      let slot = base + 1 + offset;
      matches!(lift.ins(pc),Some((1 | 4 | 5, out,..)) if out==slot)
        || matches!(lift.ins(pc),Some((0,out,from,..)) if out==slot && from<base)
    })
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
  let returns = matches!(lift.ins(next), Some((30, _, 1, ..)))
    || lift
      .plain_jump_target(next)
      .is_some_and(|target| target > next && matches!(lift.ins(target), Some((30, _, 1, ..))));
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

//! Distinguish nil expression operands from lexical register reservations.

use crate::bytecode::{Arity, BlockInstruction, Exit, Operation, Test, Values};
use crate::ir::{Capture, Lift};
use crate::pass::Analyze;
use crate::registers::{range, Registers};
use std::ops::RangeInclusive;

pub(super) struct AnalyzeNilOperands;

impl Analyze<(&Lift<'_>, usize, RangeInclusive<usize>)> for AnalyzeNilOperands {
  type Facts = bool;

  fn analyze(&self, (lift, clear, regs): (&Lift<'_>, usize, RangeInclusive<usize>)) -> bool {
    let (first, last) = regs.into_inner();
    if first == last && short_circuit_nil(lift, clear, first) {
      return true;
    }
    let slots = range(first, last + 1);
    let next = operand_setup_end(lift, clear + 1, last, slots);
    fixed_return_nils(lift, clear, next, first, last)
      || call_nil_arguments(lift, clear, next, first, last, slots)
      || first == last && parallel_assignment_nil(lift, clear, first)
  }
}

fn short_circuit_nil(lift: &Lift<'_>, clear: usize, slot: usize) -> bool {
  let Some(test) = clear.checked_sub(2).and_then(|pc| lift.graph.lift(pc).ok()) else {
    return false;
  };
  let selects_value = match test.operation {
    Operation::Test(Test::Truth {
      register,
      jump_on_truthy,
    }) => register == slot && jump_on_truthy,
    Operation::TestSet(test) => {
      test.copy.destination == slot && test.jump_on_truthy() == Some(true)
    }
    _ => false,
  };
  // On a truthy input the paired jump skips the fallback write. Both
  // routes supply the same expression result, possibly through a copy.
  selects_value
    && test.exit.branch() == Some((clear - 1, clear))
    && lift.graph.lift(clear - 1).is_ok_and(|jump| {
      matches!(jump.operation, Operation::Jump) && jump.exit.jump() == Some(clear + 1)
    })
}

fn operand_setup_end(lift: &Lift<'_>, start: usize, last: usize, slots: Registers) -> usize {
  let mut pc = start;
  while let Ok(instruction) = lift.graph.lift(pc) {
    let above_arguments = match instruction.operation {
      Operation::Load { destination, .. } => destination > last,
      Operation::Closure {
        target, bindings, ..
      } => {
        // A callback may have embedded capture words. A capture of a
        // cleared slot makes that slot a binding rather than an argument.
        target > last
          && bindings.iter().all(|binding| match binding {
            Ok(Capture::Local(reg)) => !slots.contains(reg),
            Ok(Capture::Up(_)) => true,
            Err(_) => false,
          })
      }
      _ => false,
    };
    if !above_arguments || instruction.exit != Exit::Next {
      break;
    }
    pc = instruction.end;
  }
  pc
}

fn fixed_return_nils(lift: &Lift<'_>, clear: usize, end: usize, first: usize, last: usize) -> bool {
  let Ok(instruction) = lift.graph.lift(end) else {
    return false;
  };
  let Operation::Return(Values {
    first: base,
    count: Arity::Fixed(count),
  }) = instruction.operation
  else {
    return false;
  };
  // Nil can occur anywhere in a fixed return window. Later operands
  // can be literals or copies of locals below that window.
  let start = clear + 1;
  first <= last
    && (end > start || base < first)
    && base <= first
    && base + count == last + 1 + end - start
    && range(first, last + 1) & lift.captured_at(clear) == Registers::EMPTY
    && (start..end).enumerate().all(|(offset, pc)| {
      let expected = last + 1 + offset;
      match lift.ins(pc) {
        Some((0, dst, src, ..)) => dst == expected && src < base,
        Some((1, dst, ..) | (2, dst, 0..=1, 0, _)) => dst == expected,
        _ => false,
      }
    })
}

fn call_nil_arguments(
  lift: &Lift<'_>,
  clear: usize,
  end: usize,
  first: usize,
  last: usize,
  slots: Registers,
) -> bool {
  let Some(call) = call_consumer(lift, clear + 1, end, first, last) else {
    return false;
  };
  let overwritten = match call.operation {
    Operation::Call {
      callee,
      results: Arity::Fixed(count),
      ..
    } => range(callee, callee + count),
    _ => Registers::EMPTY,
  };
  slots & lift.captured_at(clear) == Registers::EMPTY
    && lift.live_subset(call.end, slots & !overwritten) == Registers::EMPTY
}

fn call_consumer<'code>(
  lift: &Lift<'code>,
  start: usize,
  end: usize,
  first: usize,
  last: usize,
) -> Option<BlockInstruction<'code>> {
  let call = lift.graph.lift(end).ok()?;
  match call.operation {
    Operation::Call { arguments, .. } | Operation::TailCall { arguments, .. }
      if matches!(arguments.count, Arity::Fixed(count)
        if arguments.first <= first && last < arguments.first + count) =>
    {
      Some(call)
    }
    // The higher arguments can end in one call whose results are open.
    Operation::Call {
      callee,
      arguments: Values {
        count: Arity::Fixed(_),
        ..
      },
      results: Arity::Open,
    } if callee == last + 1
      && matches!(lift.ins(start), Some((0 | 4 | 5 | 6 | 11, dst, ..)) if dst == callee) =>
    {
      let outer = lift.graph.lift(call.end).ok()?;
      matches!(outer.operation, Operation::Call { callee, arguments, .. }
        | Operation::TailCall { callee, arguments }
        if callee < first && arguments.count == Arity::Open)
      .then_some(outer)
    }
    _ => None,
  }
}

fn parallel_assignment_nil(lift: &Lift<'_>, pc: usize, first: usize) -> bool {
  // The nil stays in a temporary until the second lookup is assigned.
  matches!(
    (lift.ins(pc + 1), lift.ins(pc + 2), lift.ins(pc + 3)),
    (Some((6, scratch, table, key, _)), Some((6, lookup, base, index, _)),
      Some((0, clear, source, ..)))
      if scratch == first + 1 && base == scratch && source == first
        && clear < first && lookup < first && clear != lookup
        && table != first && key != first && index != first
  )
}

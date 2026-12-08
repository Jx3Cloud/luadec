//! Group arguments that have their own short-circuit control flow.

use super::{finish_method, preceding_receiver, GroupedMethodCall, MethodCallInput};
use crate::bytecode::{Arity, Exit, Operand, Operation};
use crate::func::Constant;
use crate::ir::lowering::{LowerOperandRegion, RegionInput};
use crate::ir::{retain_local_operand, Expr, Lift, Stmt, UnaryOp};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{range, slot, Registers};
use crate::structure::{IteratorKind, LoopRegion};
use std::ops::Range;

struct Argument {
  slot: usize,
  words: Range<usize>,
}

struct MethodFrame {
  arguments: Vec<Argument>,
  results: usize,
  continuation: usize,
  temporaries: Registers,
}

struct AnalyzeBranchedMethod {
  base: usize,
  start: usize,
  end: usize,
}

impl Analyze<&Lift<'_>> for AnalyzeBranchedMethod {
  type Facts = Option<MethodFrame>;

  fn analyze(&self, lift: &Lift<'_>) -> Self::Facts {
    let stack = usize::from(lift.f.signature[3]);
    let first = self.base + 2;
    if first >= stack {
      return None;
    }
    let receiver = range(self.base, first);
    let mut writes = [0; 256];
    let mut temporaries = receiver;
    let mut has_branch = false;
    let mut pc = self.start + 1;
    while pc < self.end {
      let instruction = lift.graph.lift(pc).ok()?;
      if let Operation::Call {
        callee,
        arguments,
        results,
      } = instruction.operation
      {
        if callee == self.base {
          let Arity::Fixed(args) = arguments.count else {
            return None;
          };
          let Arity::Fixed(results) = results else {
            return None;
          };
          let last = self.base + 1 + args;
          if !has_branch
            || last > stack
            || last <= first
            || self.base + results > stack
            || lift.has_external_entry(self.start, instruction.end)
          {
            return None;
          }
          let arguments = argument_ranges(lift, self.start + 1..pc, first, &writes[first..last])?;
          return Some(MethodFrame {
            arguments,
            results,
            continuation: instruction.end,
            temporaries,
          });
        }
      }
      let flow = lift.graph.at(pc)?.flow;
      if flow.reads & receiver != Registers::EMPTY
        || instruction.operation.open_result().is_some()
        || matches!(
          instruction.operation,
          Operation::Close(_)
            | Operation::ForStep(_)
            | Operation::ForPrepare(_)
            | Operation::IteratorStep { .. }
        )
        || matches!(instruction.exit, Exit::TailCall { .. } | Exit::Return)
      {
        return None;
      }
      let mut written = Registers::EMPTY;
      for (next, edge_writes) in flow.successors.into_iter().flatten() {
        if next <= pc || next >= self.end {
          return None;
        }
        written |= edge_writes;
      }
      if written & Registers::below(first) != Registers::EMPTY {
        return None;
      }
      temporaries |= written;
      if written != Registers::EMPTY {
        for (register, last) in writes.iter_mut().enumerate().take(stack).skip(first) {
          if written.contains(register) {
            *last = instruction.end;
          }
        }
      }
      has_branch |= instruction.exit != Exit::Next;
      pc = instruction.end;
    }
    None
  }
}

fn argument_ranges(
  lift: &Lift<'_>,
  span: Range<usize>,
  base: usize,
  writes: &[usize],
) -> Option<Vec<Argument>> {
  let mut start = span.start;
  let mut arguments = Vec::with_capacity(writes.len());
  for (slot, &end) in (base..).zip(writes) {
    if end <= start || end > span.end {
      return None;
    }
    let mut pc = start;
    while pc < end {
      let instruction = lift.graph.at(pc)?;
      if instruction
        .flow
        .successors
        .into_iter()
        .flatten()
        .any(|(next, writes)| next > end || writes & Registers::below(slot) != Registers::EMPTY)
      {
        return None;
      }
      pc = instruction.end;
    }
    arguments.push(Argument {
      slot,
      words: start..end,
    });
    start = end;
  }
  (start == span.end).then_some(arguments)
}

pub(super) struct PlanBranchedMethod;

impl Plan<&mut MethodCallInput<'_, '_>> for PlanBranchedMethod {
  type Output = Option<GroupedMethodCall>;

  fn plan(&self, input: &mut MethodCallInput<'_, '_>) -> Self::Output {
    let lift = &mut *input.lift;
    let base = input.setup.destination;
    let Operand::Constant(key) = input.setup.key else {
      return None;
    };
    let Constant::String(name) = lift.f.constants.get(key)? else {
      return None;
    };
    let name = crate::source::identifier(name)?.to_owned();
    let frame = AnalyzeBranchedMethod {
      base,
      start: input.pc,
      end: input.bounds.end,
    }
    .analyze(lift)?;
    let outputs = range(base, base + frame.results);
    let open = lift.captured_at(input.pc) | lift.captured_at(frame.continuation - 1);
    if frame.temporaries & open != Registers::EMPTY
      || lift.live_subset(frame.continuation, frame.temporaries & !outputs) != Registers::EMPTY
    {
      return None;
    }
    let numeric = numeric_indices(lift, input.pc);
    let mut arguments = Vec::with_capacity(frame.arguments.len());
    for arg in frame.arguments {
      let value = inline_argument(lift, arg, input.bounds.depth + 1, numeric)?;
      if value.reads() & frame.temporaries != Registers::EMPTY
        || matches!(value, Expr::Closure { .. })
      {
        return None;
      }
      arguments.push(value);
    }
    let preceding = preceding_receiver(lift, input.preceding, input.setup, input.pc);
    let receiver = preceding
      .cloned()
      .unwrap_or_else(|| retain_local_operand(input.setup.receiver, base));
    let method = Expr::Method(Box::new(receiver), name, arguments, base);
    Some(finish_method(
      frame.continuation,
      base,
      frame.results,
      method,
      preceding.is_some(),
    ))
  }
}

fn inline_argument(
  lift: &mut Lift<'_>,
  arg: Argument,
  depth: usize,
  numeric: Registers,
) -> Option<Expr> {
  let body = (LowerOperandRegion {
    results: slot(arg.slot),
  })
  .apply(RegionInput {
    lift,
    start: arg.words.start,
    end: arg.words.end,
    depth,
    loop_exit: None,
  })?;
  if body.continuation != arg.words.end {
    return None;
  }
  let mut consumer = Stmt::Return {
    base: None,
    values: vec![Expr::Reg(arg.slot)],
  };
  let captured = lift.captured_at(arg.words.start);
  for statement in body.statements.into_iter().rev() {
    let Stmt::Set(to, from) = statement else {
      return None;
    };
    let ([Expr::Reg(slot)], [value]) = (to.as_slice(), from.as_slice()) else {
      return None;
    };
    let inert = numeric_expression(value, numeric, &lift.f.constants);
    if !crate::simplify::substitute_operand(&mut consumer, *slot, value, captured, inert) {
      return None;
    }
  }
  let Stmt::Return { mut values, .. } = consumer else {
    unreachable!()
  };
  values.pop()
}

fn numeric_indices(lift: &Lift<'_>, pc: usize) -> Registers {
  lift
    .loop_regions
    .values()
    .flatten()
    .fold(Registers::EMPTY, |numeric, region| {
      let LoopRegion::Iterator(iterator) = region else {
        return numeric;
      };
      if iterator.kind != IteratorKind::Numeric || !iterator.body.contains(&pc) {
        return numeric;
      }
      let index = iterator.base + 3;
      // FORLOOP supplies a number. A write or an open capture in the body
      // can give that visible register a different value before the call.
      if lift.all_captures.contains(index)
        || (iterator.body.start..pc).any(|at| {
          lift.graph.open_result(at).is_some_and(|base| base <= index)
            || lift.graph.at(at).is_some_and(|instruction| {
              instruction
                .flow
                .successors
                .into_iter()
                .flatten()
                .any(|(_, writes)| writes.contains(index))
            })
        })
      {
        return numeric;
      }
      numeric | slot(index)
    })
}

fn numeric_expression(value: &Expr, numeric: Registers, constants: &[Constant]) -> bool {
  match value {
    Expr::Reg(register) | Expr::RetainedLocal(register) => numeric.contains(*register),
    Expr::K(index) => matches!(constants.get(*index), Some(Constant::Number(_))),
    Expr::Unary(UnaryOp::Minus, value) => numeric_expression(value, numeric, constants),
    Expr::Binary("+" | "-" | "*", left, right, _) => {
      numeric_expression(left, numeric, constants) && numeric_expression(right, numeric, constants)
    }
    _ => false,
  }
}

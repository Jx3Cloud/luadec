//! Lift calls and returns with explicit ownership of open result windows.
mod captured_call;
mod open_call;
mod returned_choice;

use super::lowering::RegionBounds;
use super::origins::{OperandGroup, StatementOrigins};
use super::prototype::entry_local_slots;
use super::{regs, Expr, Lift, Stmt};
use crate::bytecode::{Arity, BlockInstruction, Exit, Operation, Values};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{range, Registers};
use crate::source::OptimizationLevel;
use returned_choice::{AnalyzeReturnedChoice, ReturnedChoiceInput};
use Expr::Reg;

#[derive(Default)]
pub(super) struct OpenValues {
  pending: Option<OpenResult>,
}

struct OpenResult {
  first: usize,
  expression: Expr,
}

impl OpenValues {
  pub fn is_pending(&self) -> bool {
    self.pending.is_some()
  }

  pub fn accepts(&self, operation: Operation<'_>) -> bool {
    !self.is_pending() || operation.open_input().is_some()
  }

  fn defer(&mut self, first: usize, expression: Expr) {
    self.pending = Some(OpenResult { first, expression });
  }

  pub fn take(&mut self, values: Values) -> Option<Vec<Expr>> {
    match values.count {
      Arity::Fixed(count) => Some(regs(values.first, count)),
      Arity::Open => {
        let result = self.pending.as_ref()?;
        let fixed = result.first.checked_sub(values.first)?;
        let mut operands = regs(values.first, fixed);
        let result = self.pending.take()?;
        operands.push(Expr::Spread(Box::new(result.expression)));
        Some(operands)
      }
    }
  }
}

pub(super) struct StackStep {
  pub continuation: usize,
  pub consumed_prefix: Option<OperandGroup>,
  pub output: StackOutput,
}

pub(super) enum StackOutput {
  Statement(Stmt),
  OpenResult,
  Empty,
}

pub(super) struct StackInput<'state, 'code> {
  pub lift: &'state mut Lift<'code>,
  pub instruction: BlockInstruction<'code>,
  pub bounds: &'state RegionBounds,
  pub operands: &'state mut OpenValues,
  pub body: &'state [Stmt],
  pub origins: &'state StatementOrigins,
}

pub(super) struct LiftStackOperation;

impl Transform<StackInput<'_, '_>> for LiftStackOperation {
  type Output = Option<StackStep>;

  fn apply(&self, input: StackInput<'_, '_>) -> Self::Output {
    let StackInput {
      lift,
      instruction,
      bounds,
      operands,
      body,
      origins,
    } = input;
    match instruction.operation {
      Operation::Call { .. } | Operation::TailCall { .. } => {
        lift.lift_call(instruction, bounds, operands, body, origins)
      }
      Operation::Return(returned) => Some(StackStep {
        continuation: instruction.end,
        consumed_prefix: None,
        output: StackOutput::Statement(lift.lift_return(
          instruction.pc,
          returned,
          operands,
          body,
          origins,
        )?),
      }),
      Operation::Vararg(results) => {
        let output = match results.count {
          Arity::Open => {
            operands.defer(results.first, Expr::Varargs);
            StackOutput::OpenResult
          }
          Arity::Fixed(0) => StackOutput::Empty,
          Arity::Fixed(count) => {
            StackOutput::Statement(Stmt::Set(regs(results.first, count), vec![Expr::Varargs]))
          }
        };
        Some(StackStep {
          continuation: instruction.end,
          consumed_prefix: None,
          output,
        })
      }
      _ => None,
    }
  }
}

impl<'code> Lift<'code> {
  fn lift_call(
    &mut self,
    instruction: BlockInstruction<'code>,
    bounds: &RegionBounds,
    operands: &mut OpenValues,
    body: &[Stmt],
    origins: &StatementOrigins,
  ) -> Option<StackStep> {
    let (callee, arguments, results) = match instruction.operation {
      Operation::Call {
        callee,
        arguments,
        results,
      } => (callee, arguments, Some(results)),
      Operation::TailCall { callee, arguments } => (callee, arguments, None),
      _ => return None,
    };
    let call = Expr::Call(Box::new(Reg(callee)), operands.take(arguments)?, callee);
    let (call, consumed_prefix) = match PlanCallFrame.plan(CallFrameInput {
      lift: self,
      instruction,
      call: &call,
      depth: bounds.depth,
      body,
      origins,
    }) {
      Some((folded, prefix)) => (folded, Some(prefix)),
      None => (call, None),
    };
    let mut continuation = instruction.end;
    let output = match results {
      None => {
        let Exit::TailCall { resume } = instruction.exit else {
          return None;
        };
        if resume < bounds.end
          && matches!(
            self.graph.lift(resume).ok().map(|i| i.operation),
            Some(Operation::Return(Values {
              count: Arity::Open,
              ..
            }))
          )
        {
          continuation = resume + 1;
        }
        StackOutput::Statement(Stmt::Return {
          base: Some(callee),
          values: vec![Expr::Spread(Box::new(call))],
        })
      }
      Some(Arity::Open) => {
        operands.defer(callee, call);
        StackOutput::OpenResult
      }
      Some(Arity::Fixed(0)) => StackOutput::Statement(Stmt::Call {
        base: callee,
        expression: call,
      }),
      Some(Arity::Fixed(count)) => {
        StackOutput::Statement(Stmt::Set(regs(callee, count), vec![call]))
      }
    };
    Some(StackStep {
      continuation,
      consumed_prefix,
      output,
    })
  }

  fn lift_return(
    &self,
    pc: usize,
    returned: Values,
    operands: &mut OpenValues,
    body: &[Stmt],
    origins: &StatementOrigins,
  ) -> Option<Stmt> {
    let base = returned.first;
    let single = returned.count == Arity::Fixed(1);
    // Inlining a return can release the slot of a local previously
    // assigned using higher temporaries.
    let updated_local = self.optimization == OptimizationLevel::Roundtrip
      && single
      && pc
        .checked_sub(1)
        .is_some_and(|prev| self.write_inputs_above(prev, base) != Registers::EMPTY);
    let stored_choice = self.optimization == OptimizationLevel::Roundtrip
      && single
      && AnalyzeReturnedChoice.analyze(ReturnedChoiceInput {
        lift: self,
        return_pc: pc,
        register: base,
        body,
        origins,
      });
    let entry_local = single
      && entry_local_slots(self.f, self.optimization).contains(base)
      && match body.last() {
        Some(Stmt::Set(to, from)) => {
          matches!((to.as_slice(), from.as_slice()),
            ([Reg(dst)], [Reg(src)]) if *dst == base && *src > base)
            || matches!(to.as_slice(), [Expr::Field(table, _)]
              if matches!(table.as_ref(), Reg(receiver) if *receiver == base))
        }
        _ => false,
      };
    Some(Stmt::Return {
      base: Some(base),
      values: if updated_local || stored_choice || entry_local {
        vec![Expr::RetainedLocal(base)]
      } else {
        operands.take(returned)?
      },
    })
  }
}

struct PlanCallFrame;

struct CallFrameInput<'state, 'code> {
  lift: &'state mut Lift<'code>,
  instruction: BlockInstruction<'code>,
  call: &'state Expr,
  depth: usize,
  body: &'state [Stmt],
  origins: &'state StatementOrigins,
}

impl Plan<CallFrameInput<'_, '_>> for PlanCallFrame {
  type Output = Option<(Expr, OperandGroup)>;

  fn plan(&self, input: CallFrameInput<'_, '_>) -> Self::Output {
    if matches!(
      input.instruction.operation,
      Operation::Call {
        arguments: Values {
          count: Arity::Open,
          ..
        },
        ..
      } | Operation::TailCall {
        arguments: Values {
          count: Arity::Open,
          ..
        },
        ..
      }
    ) {
      return open_call::PlanOpenCallFrame.plan(input);
    }
    if let Some(group) = captured_call::PlanCapturedCallFrame.plan(&input) {
      return Some(group);
    }
    let CallFrameInput {
      lift,
      instruction,
      call,
      depth,
      body,
      origins,
    } = input;
    let Operation::Call {
      callee,
      arguments: Values {
        count: Arity::Fixed(arguments),
        ..
      },
      results: Arity::Fixed(results),
    } = instruction.operation
    else {
      return None;
    };
    let width = arguments + 1;
    let frame = range(callee, callee + width);
    let continuation = instruction.end;
    let hidden = frame & !range(callee, callee + results);
    if lift.optimization != OptimizationLevel::Roundtrip
      || results <= 1
      || width <= 1
      || frame & lift.all_captures == Registers::EMPTY
      || lift.live_subset(continuation, hidden) != Registers::EMPTY
    {
      return None;
    }
    let first = instruction.pc.checked_sub(width)?;
    let index = body.len().checked_sub(width)?;
    let origin = origins.operand_at(index)?;
    // Keep operand evaluation ordered when a later capture makes a result
    // frame observable. The original operand frame must be private here.
    if origin.instruction != first
      || frame & lift.captured_at(first) != Registers::EMPTY
      || lift.has_external_entry(first, continuation)
      || !body[index..]
        .iter()
        .zip(callee..callee + width)
        .all(|(stmt, slot)| {
          matches!(stmt, Stmt::Set(to, from)
          if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [_]) if *dst == slot))
        })
    {
      return None;
    }
    let (value, written) = lift.inline_operand(first, instruction.pc, call.clone(), depth)?;
    (written == frame).then_some((
      value,
      OperandGroup {
        origin,
        continuation,
      },
    ))
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn an_open_window_extends_fixed_operands_once() {
    let mut operands = OpenValues::default();
    operands.defer(4, Expr::Varargs);
    let fixed = Values {
      first: 2,
      count: Arity::Fixed(2),
    };
    let open = Values {
      first: 2,
      count: Arity::Open,
    };
    assert!(!operands.accepts(Operation::Return(fixed)));
    assert!(operands.accepts(Operation::Return(open)));
    assert!(operands
      .take(Values {
        first: 5,
        count: Arity::Open
      })
      .is_none());

    let values = operands.take(open).unwrap();
    let [Reg(2), Reg(3), Expr::Spread(last)] = values.as_slice() else {
      panic!("unexpected operands: {values:?}");
    };
    assert!(matches!(last.as_ref(), Expr::Varargs));
    assert!(!operands.is_pending());
    assert!(operands.take(open).is_none());
  }
}

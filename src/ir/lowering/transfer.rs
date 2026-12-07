//! Apply control-flow passes at block boundaries.

use super::super::branches::{BranchOutput, JumpStep};
use super::super::local_layout::{AnalyzeGuardLocal, PreserveGuardLocal};
use super::super::Stmt;
use super::linear::LowerStack;
use super::schedule::ScheduledInstruction;
use super::{Boundary, GroupInput, PublishStatement, StatementEdit};
use crate::bytecode::Operation;
use crate::pass::{Analyze, Transform};
use crate::source::OptimizationLevel;

pub(super) struct LowerControlTransfer;

impl<'code> Transform<(GroupInput<'_, 'code>, ScheduledInstruction<'code>)>
  for LowerControlTransfer
{
  type Output = Option<Boundary>;

  fn apply(
    &self,
    (context, entry): (GroupInput<'_, 'code>, ScheduledInstruction<'code>),
  ) -> Self::Output {
    let GroupInput {
      lift,
      bounds,
      state,
    } = context;
    let instruction = entry.instruction;
    let roundtrip = lift.optimization == OptimizationLevel::Roundtrip;
    state.begin_instruction(entry, lift.tracks_assignment_operands())?;
    let (statement, next) = match instruction.operation {
      Operation::Jump => {
        match lift.lift_jump(instruction, bounds, &mut state.body, &mut state.offsets)? {
          JumpStep::End => return Some(Boundary::Stop(instruction.pc)),
          JumpStep::Forward(next) => return Some(Boundary::Continue(next)),
          JumpStep::Arm {
            statement,
            continuation,
          } => {
            state.body.push(statement);
            return Some(Boundary::Continue(continuation));
          }
          JumpStep::Break => (Stmt::Break, instruction.end),
        }
      }
      Operation::Test(_) | Operation::TestSet(_) => {
        let branch =
          lift.lift_conditional(instruction, bounds, &mut state.body, &mut state.offsets)?;
        let continuation = branch.continuation;
        match branch.output {
          BranchOutput::Statement(statement) => state.body.push(statement),
          BranchOutput::Scoped(mut statement) => {
            if let Some(register) = (AnalyzeGuardLocal {
              continuation,
              end: bounds.end,
            })
            .analyze((&*lift, instruction))
            {
              PreserveGuardLocal(register).apply(&mut statement);
            }
            lift.push_statement(&mut state.body, statement, continuation, bounds.end)
          }
          BranchOutput::OperandValue(statement) => {
            if roundtrip && matches!(statement, Stmt::Set(..)) {
              state
                .origins
                .materialized_operand(instruction.pc, continuation, state.body.len());
            }
            state.body.push(statement);
          }
          BranchOutput::GroupedValue(group) => {
            if roundtrip {
              state.origins.materialized_operand(
                group.instructions.start,
                group.instructions.end,
                state.body.len(),
              );
            }
            state.body.push(group.statement);
          }
          BranchOutput::Pair(statements) => state.body.extend(statements),
        }
        return Some(Boundary::Continue(continuation));
      }
      Operation::TailCall { .. } | Operation::Return(_) => {
        return LowerStack.apply((
          GroupInput {
            lift,
            bounds,
            state,
          },
          entry,
        ));
      }
      Operation::Load { destination, value } => (
        lift.lift_register_load(destination, value, instruction.pc, bounds)?,
        instruction.exit.jump()?,
      ),
      _ => return None,
    };
    PublishStatement.apply((
      GroupInput {
        lift,
        bounds,
        state,
      },
      StatementEdit {
        instruction: entry,
        statement,
        next,
        completed_constructor: false,
      },
    ))
  }
}

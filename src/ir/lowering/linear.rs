//! Lower straight-line runs while preserving operand and open-result order.

use super::super::assignments::{LiftNilAssignment, NilAssignment};
use super::super::constructors::{ConstructorInput, LiftConstructor};
use super::super::local_layout::AnalyzeStoredChoiceScope;
use super::super::method::{LiftMethodOperands, MethodCallInput, MethodSetup, PlanMethodCall};
use super::super::stack::{LiftStackOperation, StackInput, StackOutput};
use super::super::{Capture, Expr, LocalScopeEnd, Stmt};
use super::schedule::ScheduledInstruction;
use super::{spend_step, Boundary, GroupInput, PublishStatement, StatementEdit};
use crate::bytecode::{Operand, Operation};
use crate::pass::{Analyze, Plan, Transform};
use crate::source::OptimizationLevel;

pub(super) struct LowerLinearBlock;

impl<'code> Transform<(GroupInput<'_, 'code>, &[ScheduledInstruction<'code>])>
  for LowerLinearBlock
{
  type Output = Option<Boundary>;

  fn apply(
    &self,
    (context, run): (GroupInput<'_, 'code>, &[ScheduledInstruction<'code>]),
  ) -> Self::Output {
    let GroupInput {
      lift,
      bounds,
      state,
    } = context;
    let track_assignments = lift.tracks_assignment_operands();
    let mut continuation = run.first()?.instruction.pc;
    for (index, &entry) in run.iter().enumerate() {
      if entry.instruction.pc >= bounds.end {
        break;
      }
      if index != 0 {
        spend_step(lift)?;
      }
      state.begin_instruction(entry, track_assignments)?;
      let progress = lower_statement(
        GroupInput {
          lift,
          bounds,
          state,
        },
        entry,
      )?;
      match progress {
        Boundary::Continue(next) if next == entry.instruction.end => continuation = next,
        _ => return Some(progress),
      }
    }
    Some(Boundary::Continue(continuation))
  }
}

fn lower_statement<'code>(
  context: GroupInput<'_, 'code>,
  entry: ScheduledInstruction<'code>,
) -> Option<Boundary> {
  let GroupInput {
    lift,
    bounds,
    state,
  } = context;
  let instruction = entry.instruction;
  let pc = instruction.pc;
  let mut next = instruction.end;
  let mut completed_constructor = false;
  let statement = match instruction.operation {
    Operation::Load { destination, value } => {
      lift.lift_register_load(destination, value, pc, bounds)?
    }
    Operation::Store(store) => {
      let value_start = state
        .body
        .len()
        .checked_sub(1)
        .and_then(|index| state.origins.operand_at(index))
        .map(|origin| origin.instruction);
      let statement = lift.lift_store(store, pc, bounds, &state.body, value_start);
      if lift.optimization == OptimizationLevel::Roundtrip {
        if let Some((start, bindings)) = (AnalyzeStoredChoiceScope {
          next,
          end: bounds.end,
        })
        .analyze((lift, &state.body, &state.origins, &statement))
        {
          let mut inner = state.body.split_off(start);
          inner.push(statement);
          state
            .body
            .push(Stmt::Locals(bindings, inner, LocalScopeEnd::Inferred));
          state.offsets.retain(|_, &mut index| index <= start);
          state
            .origins
            .finish_instruction(next, state.body.len(), false, false);
          return Some(Boundary::Continue(next));
        }
      }
      statement
    }
    Operation::Clear { first, last } => {
      match (LiftNilAssignment {
        lift,
        pc,
        end: bounds.end,
      })
      .apply((first, last))?
      {
        NilAssignment::Assignment(statement) => statement,
        NilAssignment::Split { prefix, operand } => {
          state.body.push(prefix);
          state.origins.restart_operands(state.body.len(), pc);
          operand
        }
        NilAssignment::Scoped {
          statements,
          continuation,
        } => {
          state.body.extend(statements);
          return Some(Boundary::Continue(continuation));
        }
      }
    }
    Operation::NewTable { .. } | Operation::List(_) => {
      let step = LiftConstructor.apply(ConstructorInput {
        lift,
        instruction,
        end: bounds.end,
        operands: &mut state.operands,
        body: &state.body,
        origins: &state.origins,
      })?;
      if let Some(slot) = step.starts_constructor {
        state.origins.record_constructor(slot, state.body.len(), pc);
      }
      if let Some(group) = step.replaced_prefix {
        completed_constructor = true;
        next = state.replace_operand_group(group, true);
      }
      step.statement
    }
    Operation::Method {
      destination,
      receiver,
      key,
    } => {
      let mut setup = MethodSetup {
        destination,
        receiver,
        key,
      };
      let loaded_name = state
        .body
        .last()
        .filter(|_| pc > bounds.start)
        .and_then(|previous| setup.loaded_name(lift, pc, previous));
      if let Some(name) = loaded_name {
        setup.key = Operand::Constant(name);
        state.body.pop();
        state.origins.replace_suffix(state.body.len(), false);
      }
      if let Some(group) = PlanMethodCall.plan(MethodCallInput {
        lift,
        setup,
        pc,
        bounds,
        preceding: state.body.last().filter(|_| loaded_name.is_none()),
      }) {
        if group.consumes_receiver {
          state.body.pop();
          state.origins.replace_suffix(state.body.len(), false);
        }
        // The method's results can supply a staged field assignment.
        // Retain the start of its setup across the grouped instructions.
        let returns_values = matches!(group.statement, Stmt::Set(..));
        let tracked = returns_values && state.origins.operand_at(state.body.len()).is_some();
        state.body.push(group.statement);
        state.origins.finish_instruction(
          group.continuation,
          state.body.len(),
          tracked,
          returns_values,
        );
        return Some(Boundary::Continue(group.continuation));
      }
      let [receiver, lookup] = LiftMethodOperands.apply(setup);
      state.body.push(receiver);
      lookup
    }
    Operation::Call { .. } | Operation::Vararg(_) => {
      return LowerStack.apply((
        GroupInput {
          lift,
          bounds,
          state,
        },
        entry,
      ));
    }
    Operation::Close(base) => {
      let Some(close) = lift.lift_local_close(pc, next, bounds.end, base, &state.body) else {
        return Some(Boundary::Continue(next));
      };
      close
    }
    Operation::Closure {
      target,
      prototype,
      bindings,
    } => {
      let captures = bindings
        .iter()
        .map(|binding| match binding.ok()? {
          Capture::Local(index) if index < usize::from(lift.f.signature[3]) => {
            Some(Capture::Local(index))
          }
          Capture::Up(index) if index < usize::from(lift.f.signature[0]) => {
            Some(Capture::Up(index))
          }
          _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
      Stmt::Set(
        vec![Expr::Reg(target)],
        vec![Expr::Closure {
          base: target,
          prototype,
          captures,
          recursive_declaration: false,
        }],
      )
    }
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
      completed_constructor,
    },
  ))
}

pub(super) struct LowerStack;

impl<'code> Transform<(GroupInput<'_, 'code>, ScheduledInstruction<'code>)> for LowerStack {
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
    let step = LiftStackOperation.apply(StackInput {
      lift,
      instruction: entry.instruction,
      bounds,
      operands: &mut state.operands,
      body: &state.body,
      origins: &state.origins,
    })?;
    let next = step.consumed_prefix.map_or(step.continuation, |group| {
      state.replace_operand_group(group, false)
    });
    match step.output {
      StackOutput::Statement(statement) => PublishStatement.apply((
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
      )),
      StackOutput::OpenResult => {
        state.origins.advance(next, state.body.len());
        Some(Boundary::Continue(next))
      }
      StackOutput::Empty => Some(Boundary::Continue(next)),
    }
  }
}

//! Lift a single-entry bytecode region into structured statements.

use super::assignments::{LiftNilAssignment, NilAssignment};
use super::branches::{BranchOutput, JumpStep};
use super::constructors::{ConstructorInput, LiftConstructor};
use super::loops::{LiftLoopEntry, LoopEntry, LoopEntryInput};
use super::method::{CapturedMethodInput, LiftMethodOperands, MethodSetup, PlanCapturedMethod};
use super::origins::{OperandGroup, StatementOrigins};
use super::stack::{LiftStackOperation, OpenValues, StackInput, StackOutput};
use super::{Capture, Expr, Lift, Stmt};
use crate::bytecode::{Exit, Operation, RegisterValue};
use crate::pass::{Plan, Transform};
use crate::source::OptimizationLevel;
use std::collections::BTreeMap;
use Expr::Reg;

pub(super) struct RegionBounds {
  pub start: usize,
  pub end: usize,
  pub depth: usize,
  pub loop_exit: Option<usize>,
  pub threaded_arm_join: Option<usize>,
  join: Option<usize>,
  back_edge: Option<(usize, usize)>,
  exit_targets: Vec<usize>,
}

impl RegionBounds {
  pub fn target(&self, target: usize) -> usize {
    if self.exit_targets.contains(&target) {
      return self.exit_targets[0];
    }
    if Some(target) == self.join {
      return self.end;
    }
    if let Some((head, latch)) = self.back_edge {
      if target == head {
        return latch;
      }
    }
    target
  }
}

impl Lift<'_> {
  fn region_bounds(
    &self,
    start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> RegionBounds {
    // A nested test can jump directly to the then arm's join or loop latch.
    let join = self
      .ins(end)
      .filter(|ins| ins.0 == 22)
      .and_then(|_| self.target(end))
      .filter(|&target| target > end);
    let graph_exit = loop_exit.filter(|_| self.graph_budget.is_some());
    let back_edge = graph_exit.and_then(|exit| {
      let latch = exit.checked_sub(1)?;
      Some((self.unconditional_back_edge(latch)?, latch))
    });
    let exit_targets = graph_exit
      .map(|exit| self.exit_targets(exit))
      .unwrap_or_default();
    RegionBounds {
      start,
      end,
      depth,
      loop_exit,
      threaded_arm_join: self.threaded_arm_join(end, loop_exit),
      join,
      back_edge,
      exit_targets,
    }
  }

  pub(super) fn region_with_end(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<(Vec<Stmt>, usize)> {
    if depth > 38 || end > self.f.code.len() || end < start {
      return None;
    }
    let mut body = Vec::new();
    let mut pc = start;
    let mut operands = OpenValues::default();
    let bounds = self.region_bounds(start, end, depth, loop_exit);
    // Identify the start of repeated condition evaluation, including its operands.
    let mut offsets = BTreeMap::new();
    let mut origins = StatementOrigins::new(start);
    while pc < end {
      if let Some(remaining) = &mut self.graph_budget {
        *remaining = remaining.checked_sub(1)?;
      }
      match LiftLoopEntry.apply(LoopEntryInput {
        lift: self,
        head: pc,
        bounds: &bounds,
        waiting_for_open_values: operands.is_pending(),
      })? {
        LoopEntry::Lifted {
          statement,
          continuation,
        } => {
          body.push(statement);
          pc = continuation;
          continue;
        }
        LoopEntry::Walk {
          remember_head: true,
        } => {
          offsets.insert(pc, body.len());
        }
        LoopEntry::Walk {
          remember_head: false,
        } => {}
      }
      let instruction = self.graph.lift(pc).ok()?;
      let operation = instruction.operation;
      if !instruction.has_structured_operands(self.f) {
        return None;
      }
      let statement_start = body.len();
      let operand_setup = matches!(
        operation,
        Operation::Load { .. }
          | Operation::Clear { .. }
          | Operation::Store(_)
          | Operation::Method { .. }
          | Operation::NewTable { .. }
          | Operation::Call { .. }
          | Operation::Closure { .. }
          | Operation::Vararg(_)
      );
      origins.begin_instruction(
        pc,
        statement_start,
        operand_setup && self.optimization == OptimizationLevel::Roundtrip,
      );
      if !operands.accepts(instruction.operation) {
        return None;
      }
      let mut next = instruction.end;
      let mut completed_constructor = false;
      let stmt = match operation {
        Operation::Load { destination, value } => {
          if let Exit::Jump(target) = instruction.exit {
            next = target;
          }
          self.lift_register_load(destination, value, pc, &bounds)?
        }
        Operation::Clear { first, last } => {
          match (LiftNilAssignment {
            lift: self,
            pc,
            end,
          })
          .apply((first, last))?
          {
            NilAssignment::Assignment(statement) => statement,
            NilAssignment::Split { prefix, operand } => {
              body.push(prefix);
              origins.restart_operands(body.len(), pc);
              operand
            }
            NilAssignment::Scoped {
              statements,
              continuation,
            } => {
              body.extend(statements);
              pc = continuation;
              continue;
            }
          }
        }
        Operation::Store(store) => self.lift_store(store, pc, &bounds, &body),
        Operation::NewTable { .. } | Operation::List(_) => {
          let step = LiftConstructor.apply(ConstructorInput {
            lift: self,
            instruction,
            end,
            operands: &mut operands,
            body: &body,
            origins: &origins,
          })?;
          if let Some(slot) = step.starts_constructor {
            origins.record_constructor(slot, body.len(), pc);
          }
          if let Some(group) = step.replaced_prefix {
            completed_constructor = true;
            next = replace_operand_group(group, &mut body, &mut offsets, &mut origins, true);
          }
          step.statement
        }
        Operation::Method {
          destination,
          receiver,
          key,
        } => {
          let setup = MethodSetup {
            destination,
            receiver,
            key,
          };
          if let Some(group) = PlanCapturedMethod.plan(CapturedMethodInput {
            lift: self,
            setup,
            pc,
            bounds: &bounds,
            preceding: body.last(),
          }) {
            if group.consumes_receiver {
              body.pop();
            }
            body.push(group.statement);
            pc = group.continuation;
            continue;
          }
          let [receiver, lookup] = LiftMethodOperands.apply(setup);
          body.push(receiver);
          lookup
        }
        Operation::Jump => match self.lift_jump(instruction, &bounds, &mut body, &mut offsets)? {
          JumpStep::End => break,
          JumpStep::Forward(target) => {
            pc = target;
            continue;
          }
          JumpStep::Arm {
            statement,
            continuation,
          } => {
            body.push(statement);
            pc = continuation;
            continue;
          }
          JumpStep::Break => Stmt::Break,
        },
        Operation::Test(_) | Operation::TestSet(_) => {
          let branch = self.lift_conditional(instruction, &bounds, &mut body, &mut offsets)?;
          let continuation = branch.continuation;
          match branch.output {
            BranchOutput::Statement(statement) => body.push(statement),
            BranchOutput::Scoped(statement) => {
              self.push_statement(&mut body, statement, continuation, end)
            }
            BranchOutput::OperandValue(statement) => {
              if self.optimization == OptimizationLevel::Roundtrip
                && matches!(statement, Stmt::Set(..))
              {
                origins.materialized_operand(pc, continuation, body.len());
              }
              body.push(statement);
            }
            BranchOutput::GroupedValue(group) => {
              if self.optimization == OptimizationLevel::Roundtrip {
                origins.materialized_operand(
                  group.instructions.start,
                  group.instructions.end,
                  body.len(),
                );
              }
              body.push(group.statement);
            }
            BranchOutput::Pair(statements) => body.extend(statements),
          }
          pc = continuation;
          continue;
        }
        Operation::Call { .. }
        | Operation::TailCall { .. }
        | Operation::Return(_)
        | Operation::Vararg(_) => {
          let step = LiftStackOperation.apply(StackInput {
            lift: self,
            instruction,
            bounds: &bounds,
            operands: &mut operands,
            body: &body,
            origins: &origins,
          })?;
          next = step.continuation;
          if let Some(group) = step.consumed_prefix {
            next = replace_operand_group(group, &mut body, &mut offsets, &mut origins, false);
          }
          match step.output {
            StackOutput::Statement(statement) => statement,
            StackOutput::OpenResult => {
              origins.advance(next, body.len());
              pc = next;
              continue;
            }
            StackOutput::Empty => {
              pc = next;
              continue;
            }
          }
        }
        Operation::Close(base) => {
          let Some(close) = self.lift_local_close(pc, next, end, base, &body) else {
            pc = next;
            continue;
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
              Capture::Local(index) if index < usize::from(self.f.signature[3]) => {
                Some(Capture::Local(index))
              }
              Capture::Up(index) if index < self.f.signature[0] as usize => {
                Some(Capture::Up(index))
              }
              _ => None,
            })
            .collect::<Option<Vec<_>>>()?;
          Stmt::Set(
            vec![Reg(target)],
            vec![Expr::Closure {
              base: target,
              prototype,
              captures,
              recursive_declaration: false,
            }],
          )
        }
        Operation::ForPrepare(_) | Operation::ForStep(_) | Operation::IteratorStep { .. } => {
          return None
        }
      };
      if next > end {
        return None;
      }
      let mut stmt = self.preserve_initializer_layout(&instruction, end, stmt);
      if self.optimization == OptimizationLevel::Roundtrip
        && matches!(operation, Operation::Store(_))
      {
        if self
          .retain_discarded_assignment_values(pc, end, &mut body, &mut stmt)
          .is_some()
        {
          origins.complete_assignment(body.len());
        }
      }
      let returns = matches!(stmt, Stmt::Return { .. });
      let terminates = returns || matches!(stmt, Stmt::Break);
      let raw_setup = (operand_setup || completed_constructor) && matches!(stmt, Stmt::Set(..));
      let raw_assignment = self.optimization == OptimizationLevel::Roundtrip && raw_setup;
      self.push_statement(&mut body, stmt, next, end);
      if raw_assignment
        && matches!(
          operation,
          Operation::Load {
            value: RegisterValue::Copy(_),
            ..
          } | Operation::Store(_)
        )
      {
        self.recover_parallel_assignment(pc, next, end, &mut body, &mut origins);
      }
      // An inner SETLIST ends assignment setup but leaves its outer table open.
      origins.finish_instruction(
        next,
        body.len(),
        raw_assignment,
        raw_setup || matches!(operation, Operation::List(_)),
      );
      pc = next;
      if returns {
        if let Some(continuation) =
          self.recover_terminal_loops(&mut body, &mut offsets, pc, &bounds)
        {
          pc = continuation;
          continue;
        }
      }
      if terminates {
        // The region has a single entry. Other branches entering later
        // instructions are lifted separately by the enclosing region.
        break;
      }
    }
    (!operands.is_pending()).then_some((body, pc))
  }
}

fn replace_operand_group(
  group: OperandGroup,
  body: &mut Vec<Stmt>,
  offsets: &mut BTreeMap<usize, usize>,
  origins: &mut StatementOrigins,
  continues_constructor: bool,
) -> usize {
  let origin = group.origin;
  body.truncate(origin.statement);
  offsets.retain(|&head, _| head <= origin.instruction);
  origins.replace_suffix(origin.statement, continues_constructor);
  group.continuation
}

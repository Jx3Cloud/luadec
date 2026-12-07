//! Lift a single-entry bytecode region into structured statements.

use super::branches::{BranchOutput, JumpStep};
use super::linear::field;
use super::origins::StatementOrigins;
use super::stack::{OpenValues, StackOutput};
use super::{
  regs, retain_local_operand, retained_repeat_test_base, rk, while_loop, Capture, Expr, Lift, Stmt,
};
use crate::bytecode::{Exit, Operation, RegisterValue};
use crate::source::OptimizationLevel;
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
    let mut offsets = std::collections::BTreeMap::new();
    let mut origins = StatementOrigins::new(start);
    while pc < end {
      if let Some(remaining) = &mut self.graph_budget {
        *remaining = remaining.checked_sub(1)?;
      }
      if let Some((stmt, continuation)) = (!operands.is_pending())
        .then(|| self.raise_loop_at(pc, end, depth + 1))
        .flatten()
      {
        body.push(stmt);
        pc = continuation;
        continue;
      }
      let loop_latch = self.loop_headers().get(&pc).copied();
      if let Some(latch) = loop_latch.filter(|&latch| {
        !operands.is_pending() && latch < end && self.ins(latch).is_some_and(|i| i.0 == 22)
      }) {
        if self.graph_budget.is_some() {
          let repeated = if self.unconditional_back_edge(latch) == Some(pc) {
            let mut inner = self.region(pc, latch, depth + 1, Some(latch + 1))?;
            let scope = self.conditional_scope(&mut inner, pc, latch, latch + 1);
            let has_entry_break = (self.optimization == OptimizationLevel::Roundtrip
              || scope.as_ref().is_some_and(|scope| scope.closes_after_test))
              && self.next_guard_test(pc, latch).is_some_and(|test| {
                self.target(test + 1) == Some(test + 3)
                  && self.ins(test + 2).is_some_and(|ins| ins.0 == 22)
                  && self.target(test + 2) == Some(latch + 1)
              });
            Some(while_loop(inner, scope, has_entry_break))
          } else if latch > pc && matches!(self.ins(latch - 1)?.0, 23..=26) {
            let condition = self.predicate(latch - 1)?;
            let (mut inner, after) =
              self.region_with_end(pc, latch - 1, depth + 1, Some(latch + 1))?;
            if self.optimization == OptimizationLevel::Roundtrip
              && after < latch - 1
              && matches!(inner.last(), Some(Stmt::Return { .. } | Stmt::Break))
            {
              if let Some(repeated) =
                self.loop_after_terminal(&mut inner, 0, pc, after..after, latch, depth)
              {
                body.push(repeated);
                pc = latch + 1;
                continue;
              }
            }
            self.append_dead_block(&mut inner, after, latch - 1, depth + 1, Some(latch + 1));
            let scope = self.conditional_scope(&mut inner, pc, latch - 1, latch + 1);
            let base = retained_repeat_test_base(&condition);
            Some(Stmt::Repeat(inner, condition, scope, base))
          } else {
            None
          };
          if let Some(stmt) = repeated {
            body.push(stmt);
            pc = latch + 1;
            continue;
          }
        }
      }
      if loop_latch.is_some() {
        offsets.insert(pc, body.len());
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
          let count = last.checked_sub(first)? + 1;
          if count > 1 && self.optimization == OptimizationLevel::Roundtrip {
            if let Some((after, assignment)) = self.scoped_field_assignment(pc, end, first, last) {
              body.extend(assignment);
              pc = after;
              continue;
            }
            if self.nil_store_reuses_top_slot(pc, end, last) {
              // The last slot supplies the next store's nil.
              body.push(Stmt::Set(
                regs(first, count - 1),
                vec![Expr::RetainedLiteral(Box::new(Expr::Nil))],
              ));
              origins.restart_operands(body.len(), pc);
              Stmt::Set(vec![Reg(last)], vec![Expr::Nil])
            } else {
              Stmt::Set(regs(first, count), vec![Expr::Nil])
            }
          } else {
            Stmt::Set(regs(first, count), vec![Expr::Nil])
          }
        }
        Operation::Store(store) => self.lift_store(store, pc, &bounds, &body),
        Operation::NewTable { .. } | Operation::List(_) => {
          let step = self.lift_constructor(instruction, end, &mut operands, &body, &mut origins)?;
          if let Some(prefix) = step.replaced_prefix {
            completed_constructor = true;
            body.truncate(prefix.statement);
            offsets.retain(|&head, _| head <= prefix.instruction);
            origins.replace_suffix(prefix.statement, true);
          }
          step.statement
        }
        Operation::Method {
          destination,
          receiver,
          key,
        } => {
          let budget = self.graph_budget;
          if let Some((after, call)) = self.method_before_capture(pc, end, depth, &mut body) {
            body.push(call);
            pc = after;
            continue;
          }
          self.graph_budget = budget;
          // A receiver below the call base retains its local slot.
          let receiver = retain_local_operand(receiver, destination);
          body.push(Stmt::Set(vec![Reg(destination + 1)], vec![receiver]));
          Stmt::Set(
            vec![Reg(destination)],
            vec![field(Reg(destination + 1), rk(key.encoded()))],
          )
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
            BranchOutput::Pair(statements) => body.extend(statements),
          }
          pc = continuation;
          continue;
        }
        Operation::Call { .. }
        | Operation::TailCall { .. }
        | Operation::Return(_)
        | Operation::Vararg(_) => {
          let step =
            self.lift_stack_operation(instruction, &bounds, &mut operands, &body, &origins)?;
          if let Some(prefix) = step.consumed_prefix {
            body.truncate(prefix.statement);
            offsets.retain(|&head, _| head <= prefix.instruction);
            origins.replace_suffix(prefix.statement, false);
          }
          next = step.continuation;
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
      if returns && self.optimization == OptimizationLevel::Roundtrip {
        let terminal_end = pc;
        let mut recovered = false;
        while !offsets.is_empty() {
          // An outer loop may share the inner loop's entry. Try each
          // latch within this region until its condition fits the frame.
          // When a while encloses a repeat with the same entry, first
          // recover the until test so its locals can leave scope there.
          let conditional = |latch: usize| {
            latch > 0
              && self
                .ins(latch - 1)
                .is_some_and(|ins| matches!(ins.0, 23..=26))
          };
          let (tests, jumps): (Vec<_>, Vec<_>) = (pc..end)
            .rev()
            .filter(|&latch| self.ins(latch).is_some_and(|ins| ins.0 == 22))
            .partition(|&latch| conditional(latch));
          let repeated = tests.into_iter().chain(jumps).find_map(|latch| {
            let head = self.target(latch)?;
            let &index = offsets.get(&head)?;
            let repeated =
              self.loop_after_terminal(&mut body, index, head, terminal_end..pc, latch, depth)?;
            Some((head, latch + 1, repeated))
          });
          let Some((head, exit, repeated)) = repeated else {
            break;
          };
          body.push(repeated);
          offsets.retain(|&offset, _| offset <= head);
          recovered = true;
          let can_exit = self.has_edge(head..terminal_end, exit..self.f.code.len());
          pc = exit;
          if can_exit {
            break;
          }
        }
        if recovered {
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

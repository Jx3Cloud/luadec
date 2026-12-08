//! Lower a requested bytecode range by applying passes to a function's scheduled blocks.

mod linear;
mod retained;
mod schedule;
mod transfer;

use super::loops::{LiftLoopEntry, LoopEntry, LoopEntryInput};
use super::origins::{OperandGroup, StatementOrigins};
use super::stack::OpenValues;
use super::{Lift, Stmt};
use crate::bytecode::{Operation, RegisterValue};
use crate::pass::{Analyze, Transform};
use crate::registers::Registers;
use crate::source::OptimizationLevel;
use crate::structure::LoopRegion;
use linear::LowerLinearBlock;
use schedule::{AnalyzeLoweringSchedule, Group, ScheduledInstruction};
use std::collections::BTreeMap;
use std::rc::Rc;
use transfer::LowerControlTransfer;

pub(super) use retained::{FunctionOutput, LowerFunction, LowerRetainedRange, RetainDeadBlock};
pub(super) use schedule::LoweringSchedule;

pub(super) struct RegionBounds {
  pub start: usize,
  pub end: usize,
  pub depth: usize,
  pub loop_exit: Option<usize>,
  pub operand_results: Registers,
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

struct AnalyzeRegionBounds;

impl Analyze<(&Lift<'_>, usize, usize, usize, Option<usize>)> for AnalyzeRegionBounds {
  type Facts = RegionBounds;

  fn analyze(
    &self,
    (lift, start, end, depth, loop_exit): (&Lift<'_>, usize, usize, usize, Option<usize>),
  ) -> Self::Facts {
    let graph_exit = loop_exit.filter(|_| lift.graph_budget.is_some());
    let back_edge = loop_exit.and_then(|exit| {
      let latch = exit.checked_sub(1)?;
      let head = lift.unconditional_back_edge(latch)?;
      let threaded_while = lift.loop_regions.get(&head).is_some_and(|regions| {
        regions.iter().any(|region| {
          matches!(region, LoopRegion::While(region)
            if region.threaded_back_edges && region.latch == latch
               && region.body <= start && end <= latch)
        })
      });
      (graph_exit.is_some() || threaded_while).then_some((head, latch))
    });
    // A nested test can jump directly to the enclosing arm's continuation.
    // If the arm ends at a jump to the enclosing loop head, the jump and
    // the head name the same continuation for this arm.
    let join = lift
      .graph
      .lift(end)
      .ok()
      .filter(|ins| matches!(ins.operation, Operation::Jump))
      .and_then(|ins| ins.exit.jump())
      .filter(|&target| {
        target > end
          || back_edge.is_some_and(|(head, latch)| {
            target == head
              && head < start
              && end <= latch
              && lift.unconditional_back_edge(end) == Some(head)
          })
      });
    let exit_targets = graph_exit
      .map(|exit| lift.exit_targets(exit))
      .unwrap_or_default();
    RegionBounds {
      start,
      end,
      depth,
      loop_exit,
      operand_results: Registers::EMPTY,
      threaded_arm_join: lift.threaded_arm_join(end, loop_exit),
      join,
      back_edge,
      exit_targets,
    }
  }
}

pub(super) struct RegionInput<'state, 'code> {
  pub lift: &'state mut Lift<'code>,
  pub start: usize,
  pub end: usize,
  pub depth: usize,
  pub loop_exit: Option<usize>,
}

pub(super) struct RegionOutput {
  pub statements: Vec<Stmt>,
  pub continuation: usize,
}

pub(super) struct LowerRegion;

impl Transform<RegionInput<'_, '_>> for LowerRegion {
  type Output = Option<RegionOutput>;

  fn apply(&self, input: RegionInput<'_, '_>) -> Self::Output {
    self.lower(input, Registers::EMPTY)
  }
}

pub(super) struct LowerOperandRegion {
  pub results: Registers,
}

impl Transform<RegionInput<'_, '_>> for LowerOperandRegion {
  type Output = Option<RegionOutput>;

  fn apply(&self, input: RegionInput<'_, '_>) -> Self::Output {
    LowerRegion.lower(input, self.results)
  }
}

impl LowerRegion {
  fn lower(&self, input: RegionInput<'_, '_>, operand_results: Registers) -> Option<RegionOutput> {
    let RegionInput {
      lift,
      start,
      end,
      depth,
      loop_exit,
    } = input;
    if depth > 38 || end > lift.f.code.len() || end < start {
      return None;
    }
    let mut bounds = AnalyzeRegionBounds.analyze((&*lift, start, end, depth, loop_exit));
    bounds.operand_results = operand_results;
    let schedule = Rc::clone(
      lift
        .lowering
        .get_or_init(|| Rc::new(AnalyzeLoweringSchedule.analyze(lift))),
    );
    let mut state = RegionState::new(start);
    let mut continuation = start;
    while continuation < end {
      spend_step(lift)?;
      let (group, offset, loop_entry) = schedule.group_at(continuation)?;
      if loop_entry {
        match LiftLoopEntry.apply(LoopEntryInput {
          lift,
          head: continuation,
          bounds: &bounds,
          waiting_for_open_values: state.operands.is_pending(),
        })? {
          LoopEntry::Lifted {
            mut statement,
            continuation: next,
          } => {
            if lift
              .fold_iterator_before_capture(continuation, next, &mut state.body, &mut statement)
              .is_some()
            {
              state.origins.replace_suffix(state.body.len(), false);
            }
            state.body.push(statement);
            continuation = next;
            continue;
          }
          LoopEntry::Walk {
            remember_head: true,
          } => {
            state.offsets.insert(continuation, state.body.len());
          }
          LoopEntry::Walk {
            remember_head: false,
          } => {}
        }
      }
      let context = GroupInput {
        lift,
        bounds: &bounds,
        state: &mut state,
      };
      let progress = match group {
        Group::Linear(run) => LowerLinearBlock.apply((context, &run[offset..])),
        Group::Transfer(instruction) => LowerControlTransfer.apply((context, *instruction)),
      }?;
      match progress {
        Boundary::Continue(next) => continuation = next,
        Boundary::Stop(next) => {
          continuation = next;
          break;
        }
      }
    }
    (!state.operands.is_pending()).then_some(RegionOutput {
      statements: state.body,
      continuation,
    })
  }
}

struct GroupInput<'state, 'code> {
  lift: &'state mut Lift<'code>,
  bounds: &'state RegionBounds,
  state: &'state mut RegionState,
}

#[derive(Clone, Copy)]
enum Boundary {
  Continue(usize),
  Stop(usize),
}

struct RegionState {
  body: Vec<Stmt>,
  origins: StatementOrigins,
  operands: OpenValues,
  offsets: BTreeMap<usize, usize>,
}

impl RegionState {
  fn new(start: usize) -> Self {
    Self {
      body: Vec::new(),
      origins: StatementOrigins::new(start),
      operands: OpenValues::default(),
      offsets: BTreeMap::new(),
    }
  }

  fn begin_instruction(
    &mut self,
    instruction: ScheduledInstruction<'_>,
    track_assignments: bool,
  ) -> Option<()> {
    if !instruction.structured_operands {
      return None;
    }
    self.origins.begin_instruction(
      instruction.instruction.pc,
      self.body.len(),
      instruction.operand_setup && track_assignments,
    );
    self
      .operands
      .accepts(instruction.instruction.operation)
      .then_some(())
  }

  fn replace_operand_group(&mut self, group: OperandGroup, continues_constructor: bool) -> usize {
    let origin = group.origin;
    self.body.truncate(origin.statement);
    self.offsets.retain(|&head, _| head <= origin.instruction);
    self
      .origins
      .replace_suffix(origin.statement, continues_constructor);
    group.continuation
  }
}

fn spend_step(lift: &mut Lift<'_>) -> Option<()> {
  if let Some(remaining) = &mut lift.graph_budget {
    *remaining = remaining.checked_sub(1)?;
  }
  Some(())
}

struct PublishStatement;

struct StatementEdit<'code> {
  instruction: ScheduledInstruction<'code>,
  statement: Stmt,
  next: usize,
  completed_constructor: bool,
}

impl<'code> Transform<(GroupInput<'_, 'code>, StatementEdit<'code>)> for PublishStatement {
  type Output = Option<Boundary>;

  fn apply(&self, (context, edit): (GroupInput<'_, 'code>, StatementEdit<'code>)) -> Self::Output {
    let GroupInput {
      lift,
      bounds,
      state,
    } = context;
    let StatementEdit {
      instruction,
      statement,
      next,
      completed_constructor,
    } = edit;
    if next > bounds.end {
      return None;
    }
    let pc = instruction.instruction.pc;
    let operation = instruction.instruction.operation;
    let roundtrip = lift.optimization == OptimizationLevel::Roundtrip;
    let iterator_local = instruction
      .iterator_continuation
      .is_some_and(|continuation| continuation <= bounds.end);
    let mut statement =
      lift.preserve_initializer_layout(&instruction.instruction, bounds, iterator_local, statement);
    if roundtrip
      && matches!(operation, Operation::Store(_))
      && lift
        .retain_discarded_assignment_values(pc, bounds.end, &mut state.body, &mut statement)
        .is_some()
    {
      state.origins.complete_assignment(state.body.len());
    }
    if matches!(operation, Operation::Store(_))
      && lift
        .fold_field_before_reused_call(pc, next, &mut state.body, &mut statement)
        .is_some()
    {
      state.origins.complete_assignment(state.body.len());
    }
    let returns = matches!(statement, Stmt::Return { .. });
    let terminates = returns || matches!(statement, Stmt::Break);
    let raw_setup =
      (instruction.operand_setup || completed_constructor) && matches!(statement, Stmt::Set(..));
    let raw_assignment = lift.tracks_assignment_operands() && raw_setup;
    lift.push_statement(&mut state.body, statement, next, bounds.end);
    if raw_assignment
      && matches!(
        operation,
        Operation::Load {
          value: RegisterValue::Copy(_),
          ..
        } | Operation::Store(_)
      )
    {
      lift.recover_parallel_assignment(pc, next, bounds.end, &mut state.body, &mut state.origins);
    }
    // A list batch can finish an inner table while the outer frame remains open.
    state.origins.finish_instruction(
      next,
      state.body.len(),
      raw_assignment
        || lift.tracks_assignment_operands() && matches!(operation, Operation::List(_)),
      raw_setup || matches!(operation, Operation::List(_)),
    );
    if returns {
      if let Some(exit) =
        lift.recover_terminal_loops(&mut state.body, &mut state.offsets, next, bounds)
      {
        return Some(Boundary::Continue(exit));
      }
    }
    Some(if terminates {
      Boundary::Stop(next)
    } else {
      Boundary::Continue(next)
    })
  }
}

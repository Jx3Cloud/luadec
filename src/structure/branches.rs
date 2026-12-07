//! Prove lexical branch arms against the block graph.
use super::cfg::{BlockId, ControlFlowGraph};
use crate::bytecode::RegisterCopy;
use crate::pass::Analyze;
use crate::registers::{slot, Registers};
use std::collections::BTreeSet;
use std::ops::{Range, RangeInclusive};

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct BranchRegion {
  pub then_arm: Range<usize>,
  pub else_arm: Option<BranchElse>,
  pub on_jump_copy: Option<RegisterCopy>,
  pub continuation: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum BranchElse {
  Lexical(Range<usize>),
  Shared(Range<usize>),
}

pub(crate) struct AnalyzeBranchRegion<'a> {
  pub graph: &'a ControlFlowGraph,
  pub end: usize,
  pub loop_exit: Option<usize>,
  pub allow_shared: bool,
}

impl<F: Fn(usize) -> usize> Analyze<(RangeInclusive<usize>, F)> for AnalyzeBranchRegion<'_> {
  type Facts = Option<BranchRegion>;

  fn analyze(&self, (tests, local_target): (RangeInclusive<usize>, F)) -> Self::Facts {
    let Self {
      graph,
      end,
      loop_exit,
      allow_shared,
    } = *self;
    let last = *tests.end();
    let test = graph.paired_test_block_at(last)?;
    let on_jump_copy = graph.blocks[test].on_jump_copy;
    let (_, fall, otherwise) = if let Some(copy) = on_jump_copy {
      if *tests.start() != last || graph.blocks[test].exit_writes != slot(copy.destination) {
        return None;
      }
      graph.paired_jump(test)?
    } else {
      graph.test_pair(test)?
    };
    let then_start = graph.blocks[fall].words.start;
    let else_start = graph.blocks[otherwise].words.start;
    if otherwise < fall || else_start > end || (otherwise == fall && on_jump_copy.is_none()) {
      return None;
    }

    let guard = *tests.start()..=last + 1;
    let local_target = &local_target;
    let closes_at = |join| {
      move |target| {
        let target = local_target(target);
        target == join || Some(target) == loop_exit
      }
    };
    let skip_id = otherwise - 1;
    let skip = &graph.blocks[skip_id];
    if skip.plain_jump && skip.exit_writes == Registers::EMPTY && !graph.is_test_jump(skip_id) {
      if let [Some(join), None] = skip.successors {
        let continuation = local_target(graph.blocks[join].words.start);
        if continuation >= else_start
          && continuation <= end
          && Some(continuation) != loop_exit
          && graph.arm_is_closed(
            fall..otherwise,
            else_start,
            &guard,
            &[fall],
            closes_at(continuation),
          )
        {
          // A jump threaded to the loop header can stand for the latch at
          // the end of the else arm. That latch can lie inside a block.
          let else_end = graph
            .blocks
            .partition_point(|block| block.words.start < continuation);
          if graph.arm_is_closed(
            otherwise..else_end,
            continuation,
            &guard,
            &[otherwise],
            closes_at(continuation),
          ) {
            return Some(BranchRegion {
              then_arm: then_start..skip.terminator,
              else_arm: Some(BranchElse::Lexical(else_start..continuation)),
              on_jump_copy,
              continuation,
            });
          }
        }
      }
    }
    if allow_shared {
      if let Some(join) = graph.forward_branch_join(fall, otherwise, end, loop_exit, local_target) {
        let continuation = graph.blocks[join].words.start;
        if join > otherwise
          && graph.arm_is_closed(
            fall..join,
            continuation,
            &guard,
            &[fall, otherwise],
            closes_at(continuation),
          )
        {
          return Some(BranchRegion {
            then_arm: then_start..continuation,
            else_arm: Some(BranchElse::Shared(else_start..continuation)),
            on_jump_copy,
            continuation,
          });
        }
      }
    }
    graph
      .arm_is_closed(
        fall..otherwise,
        else_start,
        &guard,
        &[fall],
        closes_at(else_start),
      )
      .then_some(BranchRegion {
        then_arm: then_start..else_start,
        else_arm: None,
        on_jump_copy,
        continuation: else_start,
      })
  }
}

impl ControlFlowGraph {
  fn forward_branch_join(
    &self,
    fall: BlockId,
    otherwise: BlockId,
    end: usize,
    loop_exit: Option<usize>,
    local_target: &impl Fn(usize) -> usize,
  ) -> Option<BlockId> {
    let mut frontier = BTreeSet::from([fall, otherwise]);
    // In a forward region a later block cannot enter a lower frontier
    // block. When a single block remains it is the shared continuation.
    for _ in 0..256 {
      let id = frontier.pop_first()?;
      if frontier.is_empty() {
        return Some(id);
      }
      for next in self.blocks[id].successors.into_iter().flatten() {
        let target = local_target(self.blocks[next].words.start);
        if Some(target) == loop_exit {
          continue;
        }
        let next = self.block_at(target)?;
        if next <= id || target > end {
          return None;
        }
        frontier.insert(next);
      }
    }
    None
  }

  fn arm_is_closed(
    &self,
    arm: Range<BlockId>,
    end: usize,
    guard: &RangeInclusive<usize>,
    entries: &[BlockId],
    exit_allowed: impl Fn(usize) -> bool,
  ) -> bool {
    arm.clone().all(|id| {
      let block = &self.blocks[id];
      block.predecessors.iter().all(|pred| {
        arm.contains(pred)
          || entries.contains(&id) && guard.contains(&self.blocks[*pred].terminator)
      }) && (block.terminator >= end
        || block.successors.into_iter().flatten().all(|next| {
          // Returns have no successor. A break may leave the enclosing
          // loop without passing through the branch's continuation.
          arm.contains(&next) || exit_allowed(self.blocks[next].words.start)
        }))
    })
  }
}

//! Recover post-test loops with one closing test and a shared continuation.
use super::cfg::{BlockId, ControlFlowGraph};
use super::dominators::Dominators;
use crate::bytecode::Exit;
use crate::registers::Registers;
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RepeatRegion {
  pub entry: usize,
  pub condition: usize,
  pub continuation: usize,
}

pub(super) fn recover(graph: &ControlFlowGraph) -> BTreeMap<usize, RepeatRegion> {
  let dominators = Dominators::compute(graph);
  graph
    .blocks
    .iter()
    .enumerate()
    .filter_map(|(latch, block)| {
      let Exit::Jump(entry) = block.exit else {
        return None;
      };
      let header = graph.block_at(entry)?;
      // A later condition can also return to this header. Its back edge
      // belongs to the same loop even if it is beyond this continuation.
      if block.exit_writes != Registers::EMPTY
        || header >= latch
        || !dominators.dominates(header, latch)
        || graph.blocks[header]
          .predecessors
          .iter()
          .any(|&pred| pred != latch && dominators.dominates(header, pred))
      {
        return None;
      }
      let region = repeat_region(graph, header, latch)?;
      Some((region.entry, region))
    })
    .collect()
}

fn repeat_region(
  graph: &ControlFlowGraph,
  header: BlockId,
  latch: BlockId,
) -> Option<RepeatRegion> {
  let back_edge = &graph.blocks[latch];
  let [test] = back_edge.predecessors.as_slice() else {
    return None;
  };
  let condition = &graph.blocks[*test];
  let continuation = graph.block_at(back_edge.words.end)?;
  if *test < header
    || *test + 1 != latch
    || condition.words.end != back_edge.words.start
    || condition.exit_writes != Registers::EMPTY
    || condition.successors != [Some(latch), Some(continuation)]
    || !has_single_entry_and_continuation(graph, header, latch, continuation)
  {
    return None;
  }
  Some(RepeatRegion {
    entry: graph.blocks[header].words.start,
    condition: condition.terminator,
    continuation: back_edge.words.end,
  })
}

fn has_single_entry_and_continuation(
  graph: &ControlFlowGraph,
  header: BlockId,
  latch: BlockId,
  continuation: BlockId,
) -> bool {
  let region = header..=latch;
  region.clone().all(|id| {
    let block = &graph.blocks[id];
    let single_entry = id == header || block.predecessors.iter().all(|pred| region.contains(pred));
    single_entry
      && block.successors.into_iter().flatten().all(|next| {
        next == continuation || (region.contains(&next) && (next != header || id == latch))
      })
  })
}

//! Recover the entry and latch of Lua's numeric and generic iterator loops.
use super::cfg::{BlockId, ControlFlowGraph, IteratorInstruction};
use crate::registers::Registers;
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IteratorKind {
  Numeric,
  Generic { count: usize },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct IteratorRegion {
  pub entry: usize,
  pub base: usize,
  pub body: Range<usize>,
  pub continuation: usize,
  pub kind: IteratorKind,
}

pub(super) fn recover(graph: &ControlFlowGraph) -> impl Iterator<Item = IteratorRegion> + '_ {
  (0..graph.blocks.len()).filter_map(|entry| iterator_region(graph, entry))
}

fn iterator_region(graph: &ControlFlowGraph, entry: BlockId) -> Option<IteratorRegion> {
  let prepare = &graph.blocks[entry];
  let [Some(latch), None] = prepare.successors else {
    return None;
  };
  let body = entry + 1;
  if latch < body {
    return None;
  }
  let advance = &graph.blocks[latch];
  let (base, kind, continuation) = match (prepare.iterator, advance.iterator) {
    (
      Some(IteratorInstruction::PrepareNumeric { base }),
      Some(IteratorInstruction::AdvanceNumeric { base: advance_base }),
    ) if base == advance_base => {
      let [Some(taken), Some(continuation)] = advance.successors else {
        return None;
      };
      if taken != body || continuation != latch + 1 {
        return None;
      }
      (base, IteratorKind::Numeric, continuation)
    }
    (None, Some(IteratorInstruction::AdvanceGeneric { base, count }))
      if count > 0
        && prepare.plain_jump
        && prepare.exit_writes == Registers::EMPTY
        && !graph.is_test_jump(entry) =>
    {
      let (_, continuation, taken) = graph.paired_jump(latch)?;
      if taken != body {
        return None;
      }
      (base, IteratorKind::Generic { count }, continuation)
    }
    _ => return None,
  };
  if !has_iterator_boundaries(graph, entry, body..continuation, latch) {
    return None;
  }
  Some(IteratorRegion {
    entry: prepare.terminator,
    base,
    body: graph.blocks[body].words.start..advance.terminator,
    continuation: graph.blocks[continuation].words.start,
    kind,
  })
}

fn has_iterator_boundaries(
  graph: &ControlFlowGraph,
  entry: BlockId,
  region: Range<BlockId>,
  latch: BlockId,
) -> bool {
  let mut exits = vec![region.end];
  // The compiler can forward a break through the jump after an iterator.
  // Only an instruction-free edge after the loop can supply that alias.
  while let Some(&last) = exits.last() {
    let block = &graph.blocks[last];
    let [Some(next), None] = block.successors else {
      break;
    };
    if !block.plain_jump
      || block.words.start != block.terminator
      || block.exit_writes != Registers::EMPTY
      || exits.contains(&next)
      || region.contains(&next)
      || exits.len() >= 16
    {
      break;
    }
    exits.push(next);
  }
  region.clone().all(|id| {
    let block = &graph.blocks[id];
    block
      .predecessors
      .iter()
      .all(|pred| region.contains(pred) || *pred == entry && id == latch)
      && block
        .successors
        .into_iter()
        .flatten()
        .all(|next| region.contains(&next) || exits.contains(&next))
  })
}

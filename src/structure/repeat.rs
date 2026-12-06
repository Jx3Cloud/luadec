//! Recover post-test loops with one closing test and a shared continuation.
use super::cfg::ControlFlowGraph;
use super::loops::{LoopAnalysis, LoopSpan};
use crate::registers::Registers;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RepeatRegion {
  pub entry: usize,
  pub condition: usize,
  pub continuation: usize,
}

pub(super) fn recover(analysis: &LoopAnalysis) -> impl Iterator<Item = RepeatRegion> + '_ {
  analysis
    .spans
    .iter()
    .copied()
    .filter_map(|span| repeat_region(&analysis.graph, span))
}

fn repeat_region(graph: &ControlFlowGraph, span: LoopSpan) -> Option<RepeatRegion> {
  let LoopSpan {
    header,
    latch,
    continuation,
  } = span;
  let back_edge = &graph.blocks[latch];
  let [test] = back_edge.predecessors.as_slice() else {
    return None;
  };
  let condition = &graph.blocks[*test];
  if *test < header
    || *test + 1 != latch
    || condition.words.end != back_edge.words.start
    || condition.exit_writes != Registers::EMPTY
    || condition.successors != [Some(latch), Some(continuation)]
  {
    return None;
  }
  Some(RepeatRegion {
    entry: graph.blocks[header].words.start,
    condition: condition.terminator,
    continuation: back_edge.words.end,
  })
}

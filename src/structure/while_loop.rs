//! Recover pre-test loops with a single entry test.
use super::cfg::ControlFlowGraph;
use super::loops::{LoopAnalysis, LoopSpan};
use crate::bytecode::Exit;
use crate::registers::Registers;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WhileRegion {
  pub entry: usize,
  pub condition: usize,
  pub body: usize,
  pub latch: usize,
  pub continuation: usize,
}

pub(super) fn recover(analysis: &LoopAnalysis) -> impl Iterator<Item = WhileRegion> + '_ {
  analysis
    .spans
    .iter()
    .copied()
    .filter_map(|span| while_region(&analysis.graph, span))
}

fn while_region(graph: &ControlFlowGraph, span: LoopSpan) -> Option<WhileRegion> {
  let LoopSpan {
    header,
    latch,
    continuation,
  } = span;
  let condition = &graph.blocks[header];
  let [Some(exit_jump), Some(body)] = condition.successors else {
    return None;
  };
  let exit = &graph.blocks[exit_jump];
  let back_edge = &graph.blocks[latch];
  if condition.exit_writes != Registers::EMPTY
    || exit_jump != header + 1 || body != exit_jump + 1 || body > latch
    || exit.predecessors.as_slice() != [header]
    || exit.exit != Exit::Jump(graph.blocks[continuation].words.start)
    || exit.exit_writes != Registers::EMPTY
    // A paired jump belongs to the closing test of a post-test loop.
    || back_edge.predecessors.iter().any(|&pred| {
      let previous = &graph.blocks[pred];
      previous.terminator + 1 == back_edge.terminator && previous.exit.branch().is_some()
    })
  {
    return None;
  }
  Some(WhileRegion {
    entry: condition.words.start,
    condition: condition.terminator,
    body: graph.blocks[body].words.start,
    latch: back_edge.terminator,
    continuation: graph.blocks[continuation].words.start,
  })
}

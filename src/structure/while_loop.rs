//! Recover pre-test loops with a short-circuit condition.
use super::cfg::{BlockId, ControlFlowGraph};
use super::loops::{LoopAnalysis, LoopSpan};
use super::short_circuit::{GuardExpr, GuardReducer, MAX_GUARD_TERMS};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WhileRegion {
  pub entry: usize,
  pub condition: GuardExpr,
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
    back_edges,
  } = span;
  if back_edges != 1 {
    return None;
  }
  let back_edge = &graph.blocks[latch];
  // A paired jump belongs to the closing test of a post-test loop.
  if back_edge.predecessors.iter().any(|&pred| {
    let previous = &graph.blocks[pred];
    previous.terminator + 1 == back_edge.terminator && previous.exit.branch().is_some()
  }) {
    return None;
  }

  let mut reducer = GuardReducer::new();
  let mut current = header;
  let mut last_guard = None;
  for _ in 0..MAX_GUARD_TERMS {
    let Some((next, jump)) = guard_edges(graph, span, current) else {
      break;
    };
    let block = &graph.blocks[current];
    let term = GuardExpr::Test {
      start: block.words.start,
      test: block.terminator,
    };
    reducer.push(next, jump, term, GuardExpr::join);
    if let Some((exit, condition)) = reducer.reduced() {
      if exit == continuation {
        last_guard = Some((condition.clone(), next));
      }
    }
    current = next;
  }
  let (condition, body) = last_guard?;
  Some(WhileRegion {
    entry: graph.blocks[header].words.start,
    condition,
    body: graph.blocks[body].words.start,
    latch: back_edge.terminator,
    continuation: graph.blocks[continuation].words.start,
  })
}

fn guard_edges(
  graph: &ControlFlowGraph,
  span: LoopSpan,
  test: BlockId,
) -> Option<(BlockId, BlockId)> {
  let (_, next, target) = graph.test_pair(test)?;
  if next > span.latch
    || target <= next
    || target > span.continuation
    // Operand preparation can only be entered from earlier terms.
    || test != span.header
      && graph.blocks[test].predecessors.iter().any(|&pred| !(span.header..test).contains(&pred))
  {
    return None;
  }
  Some((next, target))
}

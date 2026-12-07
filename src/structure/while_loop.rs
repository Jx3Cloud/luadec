//! Recover pre-test loops with a short-circuit condition.
use super::cfg::{BlockId, ControlFlowGraph};
use super::loops::{LoopAnalysis, LoopSpan};
use super::short_circuit::{GuardExpr, GuardReducer, MAX_GUARD_TERMS};
use crate::bytecode::Exit;
use crate::registers::Registers;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct WhileRegion {
  pub entry: usize,
  pub condition: GuardExpr,
  pub body: usize,
  pub latch: usize,
  pub continuation: usize,
  pub threaded_back_edges: bool,
  pub shared_entry_break: bool,
}

pub(super) fn recover<'a>(
  analysis: &'a LoopAnalysis<'_>,
) -> impl Iterator<Item = WhileRegion> + 'a {
  analysis
    .spans
    .iter()
    .copied()
    .filter_map(|span| while_region(analysis.graph, span))
}

fn while_region(graph: &ControlFlowGraph, span: LoopSpan) -> Option<WhileRegion> {
  let LoopSpan {
    header,
    latch,
    continuation,
    back_edges,
  } = span;
  let back_edge = &graph.blocks[latch];
  // A paired jump belongs to the closing test of a post-test loop.
  if graph.is_test_jump(latch) {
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
        last_guard = Some((condition.clone(), current, next));
      }
    }
    current = next;
  }
  let (condition, body, shared_entry_break) = if let Some((condition, last_test, body)) = last_guard
  {
    let shared = shares_entry_break(graph, span, last_test, body);
    (condition, body, shared)
  } else {
    let first = entry_value_join(graph, span)?;
    let (next, exit) = guard_edges(graph, span, first)?;
    if exit != continuation || !shares_entry_break(graph, span, first, next) {
      return None;
    }
    let test = &graph.blocks[first];
    (
      GuardExpr::Test {
        start: test.words.start,
        test: test.terminator,
      },
      next,
      true,
    )
  };
  Some(WhileRegion {
    entry: graph.blocks[header].words.start,
    condition,
    body: graph.blocks[body].words.start,
    latch: back_edge.terminator,
    continuation: graph.blocks[continuation].words.start,
    threaded_back_edges: back_edges > 1,
    shared_entry_break,
  })
}

fn entry_value_join(graph: &ControlFlowGraph, span: LoopSpan) -> Option<BlockId> {
  let header = &graph.blocks[span.header];
  header.on_jump_copy?;
  let (copy, fallback, join) = graph.paired_jump(span.header)?;
  let default = &graph.blocks[fallback];
  // Both arms of the value setup enter the first exit test. Keep all
  // setup operations ahead of that test.
  (join == fallback + 1
    && join < span.latch
    && default.predecessors.as_slice() == [span.header]
    && default.exit == Exit::Next
    && default.successors == [Some(join), None]
    && graph.blocks[join].predecessors.as_slice() == [copy, fallback])
  .then_some(join)
}

fn shares_entry_break(
  graph: &ControlFlowGraph,
  span: LoopSpan,
  last_test: BlockId,
  next_test: BlockId,
) -> bool {
  let next = &graph.blocks[next_test];
  if next.words.start != next.terminator || next.predecessors.as_slice() != [last_test] {
    return false;
  }
  let Some((_, break_jump, after_break)) = graph.test_pair(next_test) else {
    return false;
  };
  let jump = &graph.blocks[break_jump];
  // The next test jumps over a pure break. Its other edge and the
  // entry guard's exit both lead to the loop continuation.
  after_break == break_jump + 1
    && after_break <= span.latch
    && jump.plain_jump
    && jump.words.start == jump.terminator
    && jump.predecessors.as_slice() == [next_test]
    && jump.successors == [Some(span.continuation), None]
    && jump.exit_writes == Registers::EMPTY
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

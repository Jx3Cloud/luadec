//! Recover pre-test loops with a short-circuit condition.
use super::cfg::{BlockId, ControlFlowGraph};
use super::loops::{LoopAnalysis, LoopSpan};
use super::short_circuit::{GuardReducer, ShortCircuit, MAX_GUARD_TERMS};
use crate::bytecode::Exit;
use crate::registers::Registers;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum GuardExpr {
  Test { start: usize, test: usize },
  Join(ShortCircuit, Box<GuardExpr>, Box<GuardExpr>),
}

impl GuardExpr {
  pub fn first_test(&self) -> usize {
    match self {
      Self::Test { test, .. } => *test,
      Self::Join(_, left, _) => left.first_test(),
    }
  }
}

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
  } = span;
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
    reducer.push(next, jump, term, |op, left, right| {
      GuardExpr::Join(op, Box::new(left), Box::new(right))
    });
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
  let condition = &graph.blocks[test];
  let [Some(paired_jump), Some(next)] = condition.successors else {
    return None;
  };
  let jump = &graph.blocks[paired_jump];
  let (Exit::Jump(_), [Some(target), None]) = (jump.exit, jump.successors) else {
    return None;
  };
  if condition.exit_writes != Registers::EMPTY
    || paired_jump != test + 1
    || next != paired_jump + 1
    || next > span.latch
    || target <= next
    || target > span.continuation
    || jump.predecessors.as_slice() != [test]
    || jump.exit_writes != Registers::EMPTY
    // Operand preparation can only be entered from earlier terms.
    || test != span.header
      && condition.predecessors.iter().any(|&pred| !(span.header..test).contains(&pred))
  {
    return None;
  }
  Some((next, target))
}

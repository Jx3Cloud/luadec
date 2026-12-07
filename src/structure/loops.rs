//! Common control-flow analysis for the loop recovery passes.
use super::cfg::{BlockId, ControlFlowGraph};
use super::dominators::Dominators;
use crate::bytecode::{Exit, InstructionGraph};
use crate::registers::Registers;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub(super) struct LoopSpan {
  pub header: BlockId,
  pub latch: BlockId,
  pub continuation: BlockId,
  pub back_edges: usize,
}

pub(super) struct LoopAnalysis {
  pub graph: ControlFlowGraph,
  pub spans: Vec<LoopSpan>,
}

impl LoopAnalysis {
  pub fn build(instructions: &InstructionGraph<'_>) -> Option<Self> {
    // A closing jump goes backwards without writing registers. Straight-line
    // functions can skip the block and dominance analyses.
    if !instructions.iter().any(|(pc, instruction)| {
      matches!(instruction.flow.successors,
        [Some((target, writes)), None] if target < pc && writes == Registers::EMPTY)
    }) {
      return None;
    }
    let graph = ControlFlowGraph::build(instructions)?;
    let dominators = Dominators::compute(&graph);
    let spans = loop_spans(&graph, &dominators);
    Some(Self { graph, spans })
  }
}

fn loop_spans(graph: &ControlFlowGraph, dominators: &Dominators) -> Vec<LoopSpan> {
  let mut by_header = BTreeMap::<_, Vec<_>>::new();
  for (latch, block) in graph.blocks.iter().enumerate() {
    if let Exit::Jump(entry) = block.exit {
      if let Some(header) = graph.block_at(entry) {
        if block.exit_writes == Registers::EMPTY
          && header <= latch
          && dominators.dominates(header, latch)
        {
          by_header.entry(header).or_default().push(latch);
        }
      }
    }
  }
  let mut spans = Vec::new();
  for (header, latches) in by_header {
    // Nested loops can share a header. Check each lexical span against
    // its own continuation, including the back edges within that span.
    for (index, &latch) in latches.iter().enumerate().rev() {
      let Some(continuation) = graph.block_at(graph.blocks[latch].words.end) else {
        continue;
      };
      let span = LoopSpan {
        header,
        latch,
        continuation,
        back_edges: index + 1,
      };
      if has_single_entry_and_continuation(graph, span, &latches[..=index]) {
        spans.push(span);
      }
    }
  }
  spans
}

fn has_single_entry_and_continuation(
  graph: &ControlFlowGraph,
  span: LoopSpan,
  back_edges: &[BlockId],
) -> bool {
  let LoopSpan {
    header,
    latch,
    continuation,
    ..
  } = span;
  let region = header..=latch;
  region.clone().all(|id| {
    let block = &graph.blocks[id];
    let single_entry = id == header || block.predecessors.iter().all(|pred| region.contains(pred));
    single_entry
      && block.successors.into_iter().flatten().all(|next| {
        next == continuation
          || (region.contains(&next) && (next != header || back_edges.binary_search(&id).is_ok()))
      })
  })
}

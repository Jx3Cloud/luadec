//! Common control-flow analysis for the loop recovery passes.
use super::cfg::{BlockId, ControlFlowGraph};
use super::dominators::Dominators;
use crate::bytecode::{Exit, InstructionGraph};
use crate::registers::Registers;

#[derive(Clone, Copy)]
pub(super) struct LoopSpan {
  pub header: BlockId,
  pub latch: BlockId,
  pub continuation: BlockId,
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
    let spans = single_latch_loops(&graph, &dominators);
    Some(Self { graph, spans })
  }
}

fn single_latch_loops(graph: &ControlFlowGraph, dominators: &Dominators) -> Vec<LoopSpan> {
  graph
    .blocks
    .iter()
    .enumerate()
    .filter_map(|(latch, block)| {
      let Exit::Jump(entry) = block.exit else {
        return None;
      };
      let header = graph.block_at(entry)?;
      let continuation = graph.block_at(block.words.end)?;
      // A later condition can also return to this header, even when it is
      // beyond the continuation of the first back edge.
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
      let span = LoopSpan {
        header,
        latch,
        continuation,
      };
      has_single_entry_and_continuation(graph, span).then_some(span)
    })
    .collect()
}

fn has_single_entry_and_continuation(graph: &ControlFlowGraph, span: LoopSpan) -> bool {
  let LoopSpan {
    header,
    latch,
    continuation,
  } = span;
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

//! Recover regions from basic-block control flow.
mod cfg;
mod dominators;
mod repeat;
#[cfg(test)]
mod tests;

use crate::bytecode::InstructionGraph;
use crate::registers::Registers;
use std::collections::BTreeMap;

pub(crate) use repeat::RepeatRegion;

pub(crate) fn recover_repeat_regions(
  graph: &InstructionGraph<'_>,
) -> BTreeMap<usize, RepeatRegion> {
  // A closing jump goes backwards without writing registers. Straight-line
  // functions can skip the block and dominance analyses.
  if !graph.iter().any(|(pc, instruction)| {
    matches!(instruction.flow.successors,
      [Some((target, writes)), None] if target < pc && writes == Registers::EMPTY)
  }) {
    return BTreeMap::new();
  }
  let Some(cfg) = cfg::ControlFlowGraph::build(graph) else {
    return BTreeMap::new();
  };
  repeat::recover(&cfg)
}

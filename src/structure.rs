//! Recover regions from basic-block control flow.
mod cfg;
mod dominators;
mod loops;
mod repeat;
pub(crate) mod short_circuit;
#[cfg(test)]
mod tests;
mod while_loop;

use crate::bytecode::InstructionGraph;
use loops::LoopAnalysis;
use std::collections::BTreeMap;

pub(crate) use repeat::RepeatRegion;
pub(crate) use while_loop::{GuardExpr, WhileRegion};

#[derive(Clone, Debug)]
pub(crate) enum LoopRegion {
  Repeat(RepeatRegion),
  While(WhileRegion),
}

impl LoopRegion {
  pub fn continuation(&self) -> usize {
    match self {
      Self::Repeat(region) => region.continuation,
      Self::While(region) => region.continuation,
    }
  }
}

pub(crate) fn recover_loop_regions(graph: &InstructionGraph<'_>) -> BTreeMap<usize, LoopRegion> {
  let Some(analysis) = LoopAnalysis::build(graph) else {
    return BTreeMap::new();
  };
  let repeats = repeat::recover(&analysis).map(|region| (region.entry, LoopRegion::Repeat(region)));
  let whiles =
    while_loop::recover(&analysis).map(|region| (region.entry, LoopRegion::While(region)));
  repeats.chain(whiles).collect()
}

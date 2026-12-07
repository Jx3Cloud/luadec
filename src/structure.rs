//! Recover regions from basic-block control flow.
#[cfg(test)]
mod branch_tests;
mod branches;
mod cfg;
mod dominators;
#[cfg(test)]
mod iterator_tests;
mod iterators;
mod loops;
mod repeat;
pub(crate) mod short_circuit;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod value_tests;
mod values;
mod while_loop;

use crate::pass::Analyze;
use loops::LoopAnalysis;
use std::collections::BTreeMap;

pub(crate) use branches::{AnalyzeBranchRegion, BranchElse, BranchRegion};
pub(crate) use cfg::ControlFlowGraph;
pub(crate) use iterators::{IteratorKind, IteratorRegion};
pub(crate) use repeat::{RepeatExit, RepeatRegion};
pub(crate) use short_circuit::GuardExpr;
pub(crate) use values::{AnalyzeValueRegion, ValueRegion, ValueTerm, ValueTest};
pub(crate) use while_loop::WhileRegion;

#[derive(Clone, Debug)]
pub(crate) enum LoopRegion {
  Iterator(IteratorRegion),
  Repeat(RepeatRegion),
  While(WhileRegion),
}

impl LoopRegion {
  pub fn continuation(&self) -> usize {
    match self {
      Self::Iterator(region) => region.continuation,
      Self::Repeat(region) => region.continuation,
      Self::While(region) => region.continuation,
    }
  }
}

pub(crate) struct AnalyzeLoopRegions;

impl Analyze<&ControlFlowGraph> for AnalyzeLoopRegions {
  type Facts = BTreeMap<usize, Vec<LoopRegion>>;

  fn analyze(&self, graph: &ControlFlowGraph) -> Self::Facts {
    let analysis = LoopAnalysis::new(graph);
    let iterators =
      iterators::recover(graph).map(|region| (region.entry, LoopRegion::Iterator(region)));
    let repeats =
      repeat::recover(&analysis).map(|region| (region.entry, LoopRegion::Repeat(region)));
    let whiles =
      while_loop::recover(&analysis).map(|region| (region.entry, LoopRegion::While(region)));
    let mut regions = BTreeMap::<_, Vec<_>>::new();
    // A while with a final break can have the same closing edges as a
    // repeat. Prefer its proven entry test when both span the same code.
    for (entry, region) in iterators.chain(whiles).chain(repeats) {
      regions.entry(entry).or_default().push(region);
    }
    for candidates in regions.values_mut() {
      candidates.sort_by_key(|region| std::cmp::Reverse(region.continuation()));
    }
    regions
  }
}

use super::cfg::{BlockId, ControlFlowGraph};

pub(super) struct Dominators {
  parent: Vec<Option<BlockId>>,
  order: Vec<usize>,
}

impl Dominators {
  /// Compute immediate dominators in reverse postorder. Unreachable blocks
  /// keep an empty parent and cannot supply a back edge.
  pub fn compute(graph: &ControlFlowGraph) -> Self {
    let traversal = graph.reverse_postorder();
    let mut result = Self {
      parent: vec![None; graph.blocks.len()],
      order: vec![usize::MAX; graph.blocks.len()],
    };
    let Some((&entry, remaining)) = traversal.split_first() else {
      return result;
    };
    result.parent[entry] = Some(entry);
    for (order, &id) in traversal.iter().enumerate() {
      result.order[id] = order;
    }
    loop {
      let mut changed = false;
      for &id in remaining {
        let parent = graph.blocks[id]
          .predecessors
          .iter()
          .copied()
          .filter(|&pred| result.parent[pred].is_some())
          .reduce(|a, b| result.intersect(a, b));
        changed |= result.parent[id] != parent;
        result.parent[id] = parent;
      }
      if !changed {
        return result;
      }
    }
  }

  fn intersect(&self, mut left: BlockId, mut right: BlockId) -> BlockId {
    while left != right {
      if self.order[left] > self.order[right] {
        left = self.parent[left].unwrap();
      } else {
        right = self.parent[right].unwrap();
      }
    }
    left
  }

  pub fn dominates(&self, entry: BlockId, mut block: BlockId) -> bool {
    if self.parent[block].is_none() {
      return false;
    }
    while self.order[block] > self.order[entry] {
      block = self.parent[block].unwrap();
    }
    entry == block
  }
}

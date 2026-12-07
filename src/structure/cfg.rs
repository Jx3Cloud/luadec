use crate::bytecode::{Exit, InstructionGraph, Operation, RegisterCopy};
use crate::registers::Registers;
use std::ops::Range;

pub(super) type BlockId = usize;

#[derive(Clone, Copy)]
pub(super) enum IteratorInstruction {
  PrepareNumeric { base: usize },
  AdvanceNumeric { base: usize },
  AdvanceGeneric { base: usize, count: usize },
}

pub(super) struct Block {
  pub words: Range<usize>,
  pub terminator: usize,
  pub exit: Exit,
  pub plain_jump: bool,
  pub exit_writes: Registers,
  pub on_jump_copy: Option<RegisterCopy>,
  pub close_before_jump: Option<usize>,
  pub iterator: Option<IteratorInstruction>,
  pub successors: [Option<BlockId>; 2],
  pub predecessors: Vec<BlockId>,
}

pub(crate) struct ControlFlowGraph {
  pub(super) blocks: Vec<Block>,
  starts: Vec<Option<BlockId>>,
}

impl ControlFlowGraph {
  pub fn for_regions(graph: &InstructionGraph<'_>) -> Option<Self> {
    graph
      .iter()
      .any(|(pc, ins)| match ins.flow.successors {
        [Some(_), Some(_)] => true,
        [Some((target, writes)), None] => target < pc && writes == Registers::EMPTY,
        _ => false,
      })
      .then(|| Self::build(graph))
      .flatten()
  }

  pub fn build(graph: &InstructionGraph<'_>) -> Option<Self> {
    let boundaries: Vec<_> = graph.block_boundaries().into_iter().collect();
    let mut starts = vec![None; *boundaries.last()?];
    for (id, &start) in boundaries[..boundaries.len() - 1].iter().enumerate() {
      starts[start] = Some(id);
    }
    let block_at = |pc: usize| starts.get(pc).copied().flatten();
    let mut blocks = Vec::new();
    for bounds in boundaries.windows(2) {
      let words = bounds[0]..bounds[1];
      let terminator = graph.lift_block(words.clone()).last()?.ok()?;
      let targets = match terminator.exit {
        Exit::Next => [Some(terminator.end), None],
        Exit::Jump(target) => [Some(target), None],
        Exit::Branch { taken, skipped } => [Some(taken), Some(skipped)],
        Exit::Return => [None, None],
        Exit::TailCall { resume } => [Some(resume), None],
      };
      let successors = [
        map_target(targets[0], block_at)?,
        map_target(targets[1], block_at)?,
      ];
      let close_before_jump =
        if matches!(terminator.exit, Exit::Jump(_)) && terminator.pc == words.start + 1 {
          match graph.lift(words.start).ok()?.operation {
            Operation::Close(base) => Some(base),
            _ => None,
          }
        } else {
          None
        };
      let iterator = match terminator.operation {
        Operation::ForPrepare(base) => Some(IteratorInstruction::PrepareNumeric { base }),
        Operation::ForStep(base) => Some(IteratorInstruction::AdvanceNumeric { base }),
        Operation::IteratorStep { base, results } => Some(IteratorInstruction::AdvanceGeneric {
          base,
          count: results,
        }),
        _ => None,
      };
      blocks.push(Block {
        words,
        terminator: terminator.pc,
        exit: terminator.exit,
        plain_jump: matches!(terminator.operation, Operation::Jump),
        close_before_jump,
        iterator,
        on_jump_copy: match terminator.operation {
          Operation::TestSet(test) => Some(test.copy),
          _ => None,
        },
        exit_writes: graph
          .at(terminator.pc)?
          .flow
          .successors
          .into_iter()
          .flatten()
          .fold(Registers::EMPTY, |writes, (_, edge_writes)| {
            writes | edge_writes
          }),
        successors,
        predecessors: Vec::new(),
      });
    }
    for id in 0..blocks.len() {
      for next in blocks[id].successors.into_iter().flatten() {
        blocks[next].predecessors.push(id);
      }
    }
    Some(Self { blocks, starts })
  }

  pub(super) fn block_at(&self, pc: usize) -> Option<BlockId> {
    self.starts.get(pc).copied().flatten()
  }

  pub(super) fn paired_test_block_at(&self, pc: usize) -> Option<BlockId> {
    let id = self.block_at(pc + 1)?.checked_sub(1)?;
    (self.blocks[id].terminator == pc).then_some(id)
  }

  pub(crate) fn has_private_test_set_jump(&self, pc: usize) -> bool {
    self
      .paired_test_block_at(pc)
      .is_some_and(|id| self.blocks[id].on_jump_copy.is_some() && self.paired_jump(id).is_some())
  }

  pub(super) fn test_pair(&self, test: BlockId) -> Option<(BlockId, BlockId, BlockId)> {
    if self.blocks.get(test)?.exit_writes != Registers::EMPTY {
      return None;
    }
    self.paired_jump(test)
  }

  pub(super) fn paired_jump(&self, test: BlockId) -> Option<(BlockId, BlockId, BlockId)> {
    let block = self.blocks.get(test)?;
    let [Some(paired), Some(next)] = block.successors else {
      return None;
    };
    let jump = &self.blocks[paired];
    let (Exit::Jump(_), [Some(target), None]) = (jump.exit, jump.successors) else {
      return None;
    };
    (jump.plain_jump
      && paired == test + 1
      && next == paired + 1
      && jump.predecessors.as_slice() == [test]
      && jump.exit_writes == Registers::EMPTY)
      .then_some((paired, next, target))
  }

  pub(super) fn is_test_jump(&self, id: BlockId) -> bool {
    let jump = &self.blocks[id];
    jump.predecessors.iter().any(|&pred| {
      let test = &self.blocks[pred];
      test.terminator + 1 == jump.terminator && test.exit.branch().is_some()
    })
  }

  pub(super) fn reverse_postorder(&self) -> Vec<BlockId> {
    let mut order = Vec::new();
    let mut visited = vec![false; self.blocks.len()];
    let mut pending = vec![(0, false)];
    while let Some((block, complete)) = pending.pop() {
      if complete {
        order.push(block);
      } else if let Some(seen) = visited.get_mut(block) {
        if !std::mem::replace(seen, true) {
          pending.push((block, true));
          pending.extend(
            self.blocks[block]
              .successors
              .into_iter()
              .flatten()
              .map(|next| (next, false)),
          );
        }
      }
    }
    order.reverse();
    order
  }
}

fn map_target(
  target: Option<usize>,
  find: impl Fn(usize) -> Option<BlockId>,
) -> Option<Option<BlockId>> {
  match target {
    Some(pc) => Some(Some(find(pc)?)),
    None => Some(None),
  }
}

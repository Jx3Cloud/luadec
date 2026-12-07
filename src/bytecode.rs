//! Lua 5.1 instructions and control-flow edges before source reconstruction.
use crate::func::Function;
use crate::registers::Registers;
use std::collections::BTreeSet;
use std::ops::Range;

mod block;
mod effects;
pub(crate) use block::{
  Arithmetic, Arity, BlockInstruction, Capture, ClosureBindings, Comparison, Exit, ListBatch,
  Operand, Operation, RegisterCopy, RegisterValue, Store, Test, TestSet, Unary, Values,
};

pub(crate) const FIELDS_PER_SETLIST: usize = 50;

#[cfg(test)]
mod tests;

pub(crate) fn fields(word: u32) -> (usize, usize, usize, usize, usize) {
  (
    (word & 63) as usize,
    ((word >> 6) & 255) as usize,
    (word >> 23) as usize,
    ((word >> 14) & 511) as usize,
    (word >> 14) as usize,
  )
}

pub(crate) fn jump_target(code: &[u32], pc: usize) -> Option<usize> {
  let (_, _, _, _, bx) = fields(*code.get(pc)?);
  (pc + 1).checked_add_signed(bx as isize - 131_071)
}

/// Instruction starts are keyed by their original word offsets. Extra words
/// belonging to CLOSURE or SETLIST never become graph vertices.
pub(crate) struct InstructionGraph<'a> {
  code: &'a [u32],
  instructions: Vec<Option<Instruction<'a>>>,
}

#[derive(Clone, Copy)]
pub(crate) struct InstructionFlow {
  pub reads: Registers,
  // Each successor carries the registers overwritten specifically on its edge.
  pub successors: [Option<(usize, Registers)>; 2],
}

pub(crate) struct Instruction<'a> {
  pub end: usize,
  pub flow: InstructionFlow,
  operation: Operation<'a>,
  exit: Exit,
}

impl<'a> InstructionGraph<'a> {
  pub fn new(function: &'a Function) -> Self {
    let code = &function.code;
    let mut instructions: Vec<Option<Instruction<'a>>> =
      std::iter::repeat_with(|| None).take(code.len()).collect();
    let mut pc = 0;
    while pc < code.len() {
      let operands @ (op, _, _, c, bx) = fields(code[pc]);
      let extra = match op {
        34 if c == 0 => 1,
        36 => match function.children.get(bx) {
          Some(child) => usize::from(child.signature[0]),
          None => {
            pc += 1;
            continue;
          }
        },
        _ => 0,
      };
      let end = pc + 1 + extra;
      if end > code.len() {
        break;
      }
      instructions[pc] =
        block::decode(code, pc, end, operands).map(|(operation, exit)| Instruction {
          end,
          flow: effects::flow(operation, exit, end),
          operation,
          exit,
        });
      pc = end;
    }
    Self { code, instructions }
  }

  pub fn at(&self, pc: usize) -> Option<&Instruction<'a>> {
    self.instructions.get(pc)?.as_ref()
  }

  pub fn iter(&self) -> impl Iterator<Item = (usize, &Instruction<'a>)> {
    self
      .instructions
      .iter()
      .enumerate()
      .filter_map(|(pc, instruction)| instruction.as_ref().map(|instruction| (pc, instruction)))
  }

  pub fn block_boundaries(&self) -> BTreeSet<usize> {
    let mut starts = BTreeSet::from([0, self.code.len()]);
    for (_, instruction) in self.iter() {
      if instruction.exit != Exit::Next {
        starts.insert(instruction.end);
        starts.extend(
          instruction
            .flow
            .successors
            .into_iter()
            .flatten()
            .map(|(next, _)| next),
        );
      }
    }
    starts
  }

  pub fn captures_in(&self, pcs: Range<usize>) -> Registers {
    pcs.fold(Registers::EMPTY, |slots, pc| match self.at(pc) {
      Some(instruction) if matches!(instruction.operation, Operation::Closure { .. }) => {
        slots | instruction.flow.reads
      }
      _ => slots,
    })
  }

  pub fn open_input(&self, pc: usize) -> Option<usize> {
    self.at(pc)?.operation.open_input()
  }

  pub fn open_result(&self, pc: usize) -> Option<usize> {
    self.at(pc)?.operation.open_result()
  }

  /// Include every reachable instruction's payload in the prefix. A native
  /// callee can resume execution at the RETURN following a TAILCALL.
  pub fn stays_in_prefix(&self, length: usize) -> bool {
    let mut seen = vec![false; length];
    let mut pending = vec![0];
    while let Some(pc) = pending.pop() {
      let Some(visited) = seen.get_mut(pc) else {
        return false;
      };
      if std::mem::replace(visited, true) {
        continue;
      }
      let Some(instruction) = self.at(pc) else {
        return false;
      };
      if instruction.end > length {
        return false;
      }
      if let Exit::TailCall { resume } = instruction.exit {
        pending.push(resume);
      }
      pending.extend(
        instruction
          .flow
          .successors
          .into_iter()
          .flatten()
          .map(|(next, _)| next),
      );
    }
    true
  }
}

//! Lua 5.1 instructions and control-flow edges before source reconstruction.
use crate::func::Function;
use crate::registers::{range, slot, Registers};
use std::collections::BTreeSet;
use std::ops::Range;

mod block;
pub(crate) use block::{
  Arithmetic, Arity, BlockInstruction, Capture, Comparison, Exit, ListBatch, Operand, Operation,
  RegisterCopy, RegisterValue, Store, Test, TestSet, Unary, Values,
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

pub(crate) fn value_instruction(word: u32) -> bool {
  let (op, _, b, c, _) = fields(word);
  is_value_operation(op, b, c)
}

pub(crate) fn is_value_operation(op: usize, b: usize, c: usize) -> bool {
  matches!(op, 0 | 1 | 3..=6 | 10..=21)
    || op == 2 && c == 0
    || op == 28 && matches!(c, 0 | 2)
    || op == 37 && matches!(b, 0 | 2)
}

pub(crate) fn jump_target(code: &[u32], pc: usize) -> Option<usize> {
  let (_, _, _, _, bx) = fields(*code.get(pc)?);
  (pc + 1).checked_add_signed(bx as isize - 131_071)
}

/// Instruction starts are keyed by their original word offsets. Extra words
/// belonging to CLOSURE or SETLIST never become graph vertices.
pub(crate) struct InstructionGraph<'a> {
  code: &'a [u32],
  instructions: Vec<Option<Instruction>>,
}

#[derive(Clone, Copy)]
pub(crate) struct InstructionFlow {
  pub reads: Registers,
  // Each successor carries the registers overwritten specifically on its edge.
  pub successors: [Option<(usize, Registers)>; 2],
}

pub(crate) struct Instruction {
  pub end: usize,
  pub flow: InstructionFlow,
}

impl<'a> InstructionGraph<'a> {
  pub fn new(function: &'a Function) -> Self {
    let code = &function.code;
    let mut instructions: Vec<Option<Instruction>> =
      std::iter::repeat_with(|| None).take(code.len()).collect();
    let mut pc = 0;
    while pc < code.len() {
      let (op, _, _, c, bx) = fields(code[pc]);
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
      instructions[pc] = decode_flow(code, pc, end).map(|flow| Instruction { end, flow });
      pc = end;
    }
    Self { code, instructions }
  }

  pub fn at(&self, pc: usize) -> Option<&Instruction> {
    self.instructions.get(pc)?.as_ref()
  }

  pub fn iter(&self) -> impl Iterator<Item = (usize, &Instruction)> {
    self
      .instructions
      .iter()
      .enumerate()
      .filter_map(|(pc, instruction)| instruction.as_ref().map(|instruction| (pc, instruction)))
  }

  pub fn block_boundaries(&self) -> BTreeSet<usize> {
    let mut starts = BTreeSet::from([0, self.code.len()]);
    for (pc, instruction) in self.iter() {
      let (op, _, _, skip, _) = fields(self.code[pc]);
      if matches!(op, 22..=27 | 29..=33) || (op == 2 && skip != 0) {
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

  pub fn closure_bindings(&self, pc: usize) -> Option<&'a [u32]> {
    (self.code.get(pc)? & 63 == 36).then_some(())?;
    self.code.get(pc + 1..self.at(pc)?.end)
  }

  pub fn captures_in(&self, pcs: Range<usize>) -> Registers {
    pcs.fold(Registers::EMPTY, |slots, pc| match self.at(pc) {
      Some(instruction) if self.code[pc] & 63 == 36 => slots | instruction.flow.reads,
      _ => slots,
    })
  }

  pub fn open_input(&self, pc: usize) -> Option<usize> {
    self.lift(pc).ok()?.operation.open_input()
  }

  pub fn open_result(&self, pc: usize) -> Option<usize> {
    self.lift(pc).ok()?.operation.open_result()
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
      if self.code[pc] & 63 == 29 {
        pending.push(instruction.end);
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

fn decode_flow(code: &[u32], pc: usize, end: usize) -> Option<InstructionFlow> {
  let (op, a, b, c, _) = fields(code[pc]);
  let mut next = end;
  let mut other = None;
  let (reads, writes) = match op {
    0 | 18..=20 => (slot(b), slot(a)),
    1 | 4 | 5 | 10 => (Registers::EMPTY, slot(a)),
    2 => {
      if c != 0 {
        next += 1;
      }
      (Registers::EMPTY, slot(a))
    }
    3 => (Registers::EMPTY, range(a, b + 1)),
    6 => (slot(b) | slot(c), slot(a)),
    7 | 8 => (slot(a), Registers::EMPTY),
    9 => (slot(a) | slot(b) | slot(c), Registers::EMPTY),
    11 => (slot(b) | slot(c), slot(a) | slot(a + 1)),
    12..=17 => (slot(b) | slot(c), slot(a)),
    21 => (range(b, c + 1), slot(a)),
    22 => {
      let target = jump_target(code, pc)?;
      next = target;
      (Registers::EMPTY, Registers::EMPTY)
    }
    23..=27 => {
      // TESTSET only copies its operand on the edge that takes the JMP.
      other = Some((pc + 2, Registers::EMPTY));
      (
        match op {
          26 => slot(a),
          27 => slot(b),
          _ => slot(b) | slot(c),
        },
        if op == 27 { slot(a) } else { Registers::EMPTY },
      )
    }
    28 => (
      range(a, if b == 0 { 256 } else { a + b }),
      range(a, a + c.saturating_sub(1)),
    ),
    29 | 30 => {
      let end = if b == 0 {
        256
      } else if op == 29 {
        a + b
      } else {
        a + b - 1
      };
      return Some(InstructionFlow {
        reads: range(a, end),
        successors: [None, None],
      });
    }
    31 | 32 => {
      let target = jump_target(code, pc)?;
      if op == 31 {
        other = Some((pc + 1, Registers::EMPTY));
      }
      next = target;
      (
        range(a, a + 3),
        if op == 31 {
          slot(a) | slot(a + 3)
        } else {
          range(a, a + 3)
        },
      )
    }
    33 => {
      let results = range(a + 3, a + 3 + c);
      other = Some((pc + 2, results));
      (range(a, a + 3), results | slot(a + 2))
    }
    34 => (
      range(a, if b == 0 { 256 } else { a + b + 1 }),
      Registers::EMPTY,
    ),
    35 => (Registers::EMPTY, Registers::EMPTY),
    36 => {
      let locals = code[pc + 1..end]
        .iter()
        .fold(Registers::EMPTY, |locals, &binding| {
          let (op, _, index, ..) = fields(binding);
          if op == 0 {
            locals | slot(index)
          } else {
            locals
          }
        });
      (locals, slot(a))
    }
    37 => (Registers::EMPTY, range(a, a + b.saturating_sub(1))),
    _ => return None,
  };
  Some(InstructionFlow {
    reads,
    successors: [Some((next, writes)), other],
  })
}

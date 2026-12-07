//! Recover short-circuit paths that deliver a value to a common register.
use super::ControlFlowGraph;
use crate::bytecode::{is_value_operation, Exit, InstructionGraph, Operation, RegisterCopy};
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ValueTest {
  Comparison,
  Register {
    source: usize,
    on_jump_copy: Option<RegisterCopy>,
    jump_on_truthy: bool,
  },
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ValueTerm {
  pub setup: Range<usize>,
  pub taken: usize,
  pub skipped: usize,
  pub literal_on_jump: Option<bool>,
  pub test: ValueTest,
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct ValueRegion {
  pub terms: Vec<ValueTerm>,
  pub fallback: Range<usize>,
  pub result: usize,
  pub continuation: usize,
  pub has_boolean_tail: bool,
}

struct ValueGraph<'graph, 'code> {
  instructions: &'graph InstructionGraph<'code>,
  blocks: Option<&'graph ControlFlowGraph>,
}

pub(crate) fn recover_value_region(
  instructions: &InstructionGraph<'_>,
  blocks: Option<&ControlFlowGraph>,
  first: usize,
  end: usize,
) -> Option<ValueRegion> {
  ValueGraph {
    instructions,
    blocks,
  }
  .recover(first, end)
}

impl ValueGraph<'_, '_> {
  fn recover(&self, first: usize, end: usize) -> Option<ValueRegion> {
    let mut terms = Vec::new();
    let (mut start, mut test_pc, mut join) = (first, first, first);
    let tail = loop {
      if terms.len() >= 24 {
        return None;
      }
      let (test, taken, skipped) = self.test_edges(test_pc)?;
      if taken <= skipped || taken > end || taken - first > 192 {
        return None;
      }
      join = join.max(taken);
      terms.push(ValueTerm {
        setup: start..test_pc,
        taken,
        skipped,
        literal_on_jump: None,
        test,
      });
      start = skipped;
      test_pc = self.end_of_setup(start, join)?;
      if test_pc == join {
        break None;
      }
      if let Some((result, exit)) = self.boolean_tail(test_pc, end) {
        if join > exit {
          return None;
        }
        join = exit;
        break Some((result, test_pc));
      }
    };

    let (result, fallback_end) = if let Some((result, skip)) = tail {
      for term in &mut terms {
        if term.taken == skip + 1 || term.taken == skip + 2 {
          term.literal_on_jump = Some(term.taken == skip + 2);
        }
      }
      if terms.iter().all(|term| term.literal_on_jump.is_none()) {
        return None;
      }
      (result, skip)
    } else {
      let term = terms.iter().find(|term| term.taken == join)?;
      match term.test {
        ValueTest::Register {
          source,
          on_jump_copy,
          ..
        } => (on_jump_copy.map_or(source, |copy| copy.destination), join),
        ValueTest::Comparison => return None,
      }
    };
    Some(ValueRegion {
      terms,
      fallback: start..fallback_end,
      result,
      continuation: join,
      has_boolean_tail: tail.is_some(),
    })
  }

  fn test_edges(&self, pc: usize) -> Option<(ValueTest, usize, usize)> {
    let instruction = self.instructions.lift(pc).ok()?;
    let test = match (instruction.operands, instruction.operation) {
      ((23..=25, ..), _) => ValueTest::Comparison,
      ((26, source, _, sense, _), _) => ValueTest::Register {
        source,
        on_jump_copy: None,
        jump_on_truthy: sense != 0,
      },
      (_, Operation::TestSet(test)) => ValueTest::Register {
        source: test.copy.source,
        on_jump_copy: Some(test.copy),
        jump_on_truthy: test.jump_on_truthy()?,
      },
      _ => return None,
    };
    let (jump_pc, skipped) = instruction.exit.branch()?;
    if let Some(blocks) = self.blocks {
      let block = blocks.paired_test_block_at(pc)?;
      let (_, fall, taken) = blocks.paired_jump(block)?;
      return Some((
        test,
        blocks.blocks[taken].words.start,
        blocks.blocks[fall].words.start,
      ));
    }
    let jump = self.instructions.lift(jump_pc).ok()?;
    if jump.operands.0 != 22 || jump.end != skipped {
      return None;
    }
    Some((test, jump.exit.jump()?, skipped))
  }

  fn end_of_setup(&self, mut pc: usize, join: usize) -> Option<usize> {
    while pc < join {
      let instruction = self.instructions.lift(pc).ok()?;
      let (op, _, b, c, _) = instruction.operands;
      // Closure binding words belong to the producer. Choice branches
      // inside a call argument also belong to this operand's setup.
      if matches!(instruction.operation, Operation::Closure { .. }) || is_value_operation(op, b, c)
      {
        pc = instruction.end;
      } else if let Some(call_end) = self.argument_call_end(pc, join) {
        pc = call_end;
      } else {
        return Some(pc);
      }
    }
    (pc == join).then_some(pc)
  }

  fn argument_call_end(&self, start: usize, end: usize) -> Option<usize> {
    let (26 | 27, argument, ..) = self.instructions.lift(start).ok()?.operands else {
      return None;
    };
    let (mut pc, mut join) = (start, start);
    while pc < end {
      let instruction = self.instructions.lift(pc).ok()?;
      let (op, dst, inputs, results, _) = instruction.operands;
      match op {
        26 | 27 if dst == argument => {
          let (_, target, skipped) = self.test_edges(pc)?;
          if target <= skipped || target >= end {
            return None;
          }
          join = join.max(target);
          pc = skipped;
        }
        28 if dst < argument && argument < dst + inputs && results == 2 && pc >= join => {
          return Some(instruction.end);
        }
        _ if dst >= argument && is_value_operation(op, inputs, results) => pc = instruction.end,
        _ => return None,
      }
    }
    None
  }

  fn boolean_tail(&self, skip_pc: usize, end: usize) -> Option<(usize, usize)> {
    let skip = self.instructions.lift(skip_pc).ok()?;
    if skip.operands.0 != 22 {
      return None;
    }
    let target = skip.exit.jump()?;
    let false_value = self.instructions.lift(skip.end).ok()?;
    let (2, result, 0, 1, _) = false_value.operands else {
      return None;
    };
    let true_value = self.instructions.lift(false_value.end).ok()?;
    if !matches!(true_value.operands, (2, slot, 1, 0, _) if slot == result) {
      return None;
    }
    let join = true_value.end;
    // The skip can be threaded through a jump at the continuation.
    if join > end
      || target != join
        && !self
          .instructions
          .lift(join)
          .is_ok_and(|next| matches!(next.operands, (22, 0, ..)) && next.exit == Exit::Jump(target))
    {
      return None;
    }
    Some((result, join))
  }
}

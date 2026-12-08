//! Recover short-circuit paths that deliver a value to a common register.
use super::ControlFlowGraph;
use crate::bytecode::{
  Arity, BlockInstruction, Exit, InstructionFlow, InstructionGraph, Operation, RegisterCopy, Store,
  Test, Values,
};
use crate::pass::Analyze;
use crate::registers::{slot, Registers};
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

impl ValueTest {
  fn result_on_jump(self) -> Option<usize> {
    match self {
      Self::Register {
        source,
        on_jump_copy,
        ..
      } => Some(on_jump_copy.map_or(source, |copy| copy.destination)),
      Self::Comparison => None,
    }
  }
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
  pub literal_true: Option<Range<usize>>,
  pub fallback: Range<usize>,
  pub result: usize,
  pub continuation: usize,
  pub has_boolean_tail: bool,
}

struct BooleanTail {
  result: usize,
  fallback_end: usize,
  continuation: usize,
  literal_true: Option<Range<usize>>,
}

pub(crate) struct AnalyzeValueRegion<'graph, 'code> {
  instructions: &'graph InstructionGraph<'code>,
  blocks: Option<&'graph ControlFlowGraph>,
}

impl<'graph, 'code> AnalyzeValueRegion<'graph, 'code> {
  pub fn new(
    instructions: &'graph InstructionGraph<'code>,
    blocks: Option<&'graph ControlFlowGraph>,
  ) -> Self {
    Self {
      instructions,
      blocks,
    }
  }
}

impl Analyze<Range<usize>> for AnalyzeValueRegion<'_, '_> {
  type Facts = Option<ValueRegion>;

  fn analyze(&self, requested: Range<usize>) -> Self::Facts {
    let Range { start: first, end } = requested;
    let mut terms = Vec::new();
    let (mut start, mut test_pc, mut join) = (first, first, first);
    let (tail, has_boolean_tail) = loop {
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
        break (None, false);
      }
      if self.comparison_result(test_pc, join).is_some_and(|result| {
        terms
          .iter()
          .find(|term| term.taken == join)
          .is_some_and(|term| {
            matches!(term.test,
            ValueTest::Register { on_jump_copy: Some(copy), .. } if copy.destination == result)
          })
      }) {
        // TESTSET supplies the result on the short-circuit edge. The
        // comparison's tests and loads supply it on the fallback edge.
        break (None, true);
      }
      if let Some(tail) = self.boolean_tail(test_pc, end).or_else(|| {
        if test_pc == start {
          self.literal_true_tail(test_pc, end)
        } else {
          None
        }
      }) {
        if join > tail.continuation {
          return None;
        }
        join = tail.continuation;
        break (Some(tail), true);
      }
    };

    let (result, fallback_end, literal_true) = if let Some(tail) = tail {
      for term in &mut terms {
        if (tail.fallback_end + 1..join).contains(&term.taken) {
          term.literal_on_jump = Some(term.taken + 1 == join);
        }
      }
      if tail.literal_true.is_none() && terms.iter().all(|term| term.literal_on_jump.is_none()) {
        return None;
      }
      if let Some(literal) = &tail.literal_true {
        start = literal.end;
      }
      (tail.result, tail.fallback_end, tail.literal_true)
    } else {
      let term = terms.iter().find(|term| term.taken == join)?;
      (term.test.result_on_jump()?, join, None)
    };
    Some(ValueRegion {
      terms,
      literal_true,
      fallback: start..fallback_end,
      result,
      continuation: join,
      has_boolean_tail,
    })
  }
}

impl AnalyzeValueRegion<'_, '_> {
  fn comparison_result(&self, pc: usize, join: usize) -> Option<usize> {
    if pc + 4 != join {
      return None;
    }
    let (ValueTest::Comparison, taken, skipped) = self.test_edges(pc)? else {
      return None;
    };
    if taken != pc + 3 || skipped != pc + 2 {
      return None;
    }
    let result = self
      .instructions
      .lift(skipped)
      .ok()?
      .boolean_load(false, true)?;
    (self
      .instructions
      .lift(taken)
      .ok()?
      .boolean_load(true, false)
      == Some(result))
    .then_some(result)
  }

  pub(crate) fn is_fixed_argument(&self, start: usize, end: usize, argument: usize) -> bool {
    let mut pc = start;
    let mut open_tail = None;
    while pc <= end.min(start + 32) {
      let Ok(instruction) = self.instructions.lift(pc) else {
        return false;
      };
      if let Operation::Call { arguments, .. } | Operation::TailCall { arguments, .. } =
        instruction.operation
      {
        if uses_fixed_argument(arguments, open_tail, argument) {
          return true;
        }
      }
      if instruction.exit != Exit::Next
        || !instruction
          .value_destination()
          .is_some_and(|slot| slot > argument)
      {
        return false;
      }
      open_tail = instruction.operation.open_result();
      pc = instruction.end;
    }
    false
  }

  fn test_edges(&self, pc: usize) -> Option<(ValueTest, usize, usize)> {
    let instruction = self.instructions.lift(pc).ok()?;
    let test = match instruction.operation {
      Operation::Test(Test::Compare { .. }) => ValueTest::Comparison,
      Operation::Test(Test::Truth {
        register,
        jump_on_truthy,
      }) => ValueTest::Register {
        source: register,
        on_jump_copy: None,
        jump_on_truthy,
      },
      Operation::TestSet(test) => ValueTest::Register {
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
    if !matches!(jump.operation, Operation::Jump) || jump.end != skipped {
      return None;
    }
    Some((test, jump.exit.jump()?, skipped))
  }

  fn end_of_setup(&self, mut pc: usize, join: usize) -> Option<usize> {
    let mut setup = OperandSetup::default();
    while pc < join {
      let instruction = self.instructions.lift(pc).ok()?;
      if setup.advance(instruction, self.instructions.at(pc)?.flow) {
        pc = instruction.end;
      } else if let Some(call_end) = self.argument_call_end(pc, join) {
        // The call skipped a branch. Any pending constructor may have
        // escaped on one of its paths.
        setup = OperandSetup::default();
        pc = call_end;
      } else {
        return Some(pc);
      }
    }
    (pc == join).then_some(pc)
  }

  fn argument_call_end(&self, start: usize, end: usize) -> Option<usize> {
    let argument = tested_destination(self.instructions.lift(start).ok()?.operation)?;
    let (mut pc, mut join) = (start, start);
    let mut open_tail = None;
    while pc < end {
      let instruction = self.instructions.lift(pc).ok()?;
      if tested_destination(instruction.operation) == Some(argument) {
        let (_, target, skipped) = self.test_edges(pc)?;
        if target <= skipped || target >= end {
          return None;
        }
        join = join.max(target);
        pc = skipped;
        open_tail = None;
        continue;
      }
      if let Operation::Call {
        arguments,
        results: Arity::Fixed(1) | Arity::Open,
        ..
      } = instruction.operation
      {
        if uses_fixed_argument(arguments, open_tail, argument) && pc >= join {
          return Some(instruction.end);
        }
      }
      if !instruction
        .value_destination()
        .is_some_and(|slot| slot >= argument)
      {
        return None;
      }
      open_tail = instruction.operation.open_result();
      pc = instruction.end;
    }
    None
  }

  fn boolean_tail(&self, skip_pc: usize, end: usize) -> Option<BooleanTail> {
    let skip = self.instructions.lift(skip_pc).ok()?;
    if !matches!(skip.operation, Operation::Jump) {
      return None;
    }
    let target = skip.exit.jump()?;
    let false_value = self.instructions.lift(skip.end).ok()?;
    let result = false_value.boolean_load(false, true)?;
    let true_value = self.instructions.lift(false_value.end).ok()?;
    let join = true_value.end;
    // The skip can be threaded through a jump at the continuation.
    if true_value.boolean_load(true, false) != Some(result)
      || join > end
      || target != join
        && !self
          .instructions
          .lift(join)
          .is_ok_and(|next| next.has_zero_jump_operand() && next.exit == Exit::Jump(target))
    {
      return None;
    }
    Some(BooleanTail {
      result,
      fallback_end: skip_pc,
      continuation: join,
      literal_true: None,
    })
  }

  fn literal_true_tail(&self, pc: usize, end: usize) -> Option<BooleanTail> {
    // In `test and true or fallback`, the truthy path jumps over the
    // fallback to the literal. The fallback itself skips the boolean loads.
    let jump = self.instructions.lift(pc).ok()?;
    if !jump.has_zero_jump_operand() {
      return None;
    }
    let skip = jump.exit.jump()?.checked_sub(2)?;
    if skip <= jump.end {
      return None;
    }
    Some(BooleanTail {
      literal_true: Some(pc..jump.end),
      ..self.boolean_tail(skip, end)?
    })
  }
}

#[derive(Default)]
struct OperandSetup {
  fresh_constructors: Registers,
}

impl OperandSetup {
  fn advance(&mut self, instruction: BlockInstruction<'_>, flow: InstructionFlow) -> bool {
    let initialized = match instruction.operation {
      Operation::Store(Store::Field { table, .. }) => slot(table) & self.fresh_constructors,
      Operation::List(batch) => slot(batch.table) & self.fresh_constructors,
      _ => Registers::EMPTY,
    };
    if initialized == Registers::EMPTY
      && !matches!(instruction.operation, Operation::Closure { .. })
      && instruction.value_destination().is_none()
    {
      return false;
    }
    let [Some((_, writes)), None] = flow.successors else {
      return false;
    };
    // A constructor belongs to this operand until its register is reused
    // or the table is read by something other than its initialization.
    self.fresh_constructors &= !(writes | (flow.reads & !initialized));
    match instruction.operation {
      Operation::NewTable { target, .. } => self.fresh_constructors |= slot(target),
      Operation::Call { callee, .. } => self.fresh_constructors &= Registers::below(callee),
      _ => {}
    }
    true
  }
}

fn uses_fixed_argument(arguments: Values, open_tail: Option<usize>, argument: usize) -> bool {
  let fixed_end = match arguments.count {
    Arity::Fixed(count) => Some(arguments.first + count),
    // Only slots below the final producer are fixed arguments.
    Arity::Open => open_tail,
  };
  fixed_end.is_some_and(|end| (arguments.first..end).contains(&argument))
}

fn tested_destination(operation: Operation<'_>) -> Option<usize> {
  match operation {
    Operation::Test(Test::Truth { register, .. }) => Some(register),
    Operation::TestSet(test) => Some(test.copy.destination),
    _ => None,
  }
}

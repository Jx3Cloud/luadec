//! Ordered operations and exits that can be read without recovering Lua regions.
use super::{fields, jump_target, InstructionGraph, FIELDS_PER_SETLIST};
use crate::func::Function;
use std::ops::Range;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Capture {
  Local(usize),
  Up(usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arity {
  Fixed(usize),
  Open,
}

impl Arity {
  fn biased(operand: usize) -> Self {
    match operand.checked_sub(1) {
      Some(count) => Self::Fixed(count),
      None => Self::Open,
    }
  }

  fn list(operand: usize) -> Self {
    if operand == 0 {
      Self::Open
    } else {
      Self::Fixed(operand)
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Values {
  pub first: usize,
  pub count: Arity,
}

#[derive(Clone, Copy)]
pub(crate) struct ListBatch {
  pub table: usize,
  pub block: usize,
  pub values: Values,
}

impl ListBatch {
  pub fn offset(self) -> Option<usize> {
    self.block.checked_sub(1)?.checked_mul(FIELDS_PER_SETLIST)
  }

  pub fn reads_fixed_operand(self, register: usize) -> bool {
    match self.values.count {
      Arity::Fixed(count) => (self.values.first..self.values.first + count).contains(&register),
      Arity::Open => false,
    }
  }
}

#[derive(Clone, Copy)]
pub(crate) enum Operation<'a> {
  Load {
    destination: usize,
    value: RegisterValue,
  },
  Clear {
    first: usize,
    last: usize,
  },
  Store(Store),
  Method {
    destination: usize,
    receiver: usize,
    key: Operand,
  },
  NewTable {
    target: usize,
    record_capacity: u64,
  },
  Jump,
  Test(Test),
  TestSet(TestSet),
  Call {
    callee: usize,
    arguments: Values,
    results: Arity,
  },
  TailCall {
    callee: usize,
    arguments: Values,
  },
  Return(Values),
  ForStep(usize),
  ForPrepare(usize),
  IteratorStep {
    base: usize,
    results: usize,
  },
  List(ListBatch),
  Close(usize),
  Closure {
    target: usize,
    prototype: usize,
    bindings: ClosureBindings<'a>,
  },
  Vararg(Values),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operand {
  Register(usize),
  Constant(usize),
}

impl Operand {
  fn decode(encoded: usize) -> Self {
    match encoded.checked_sub(256) {
      Some(index) => Self::Constant(index),
      None => Self::Register(encoded),
    }
  }

  // Bytecode layout recognizers still compare nearby encoded operands.
  pub fn encoded(self) -> usize {
    match self {
      Self::Register(register) => register,
      Self::Constant(index) => 256 + index,
    }
  }

  pub fn constant(self) -> Option<usize> {
    match self {
      Self::Constant(index) => Some(index),
      Self::Register(_) => None,
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Arithmetic {
  Add,
  Subtract,
  Multiply,
  Divide,
  Modulo,
  Power,
}

impl Arithmetic {
  pub fn symbol(self) -> &'static str {
    match self {
      Self::Add => "+",
      Self::Subtract => "-",
      Self::Multiply => "*",
      Self::Divide => "/",
      Self::Modulo => "%",
      Self::Power => "^",
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Unary {
  Minus,
  Not,
  Length,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum RegisterValue {
  Copy(usize),
  Constant(usize),
  Boolean(bool),
  Upvalue(usize),
  Global(usize),
  Field {
    table: usize,
    key: Operand,
  },
  Arithmetic {
    operator: Arithmetic,
    left: Operand,
    right: Operand,
  },
  Unary {
    operator: Unary,
    register: usize,
  },
  Concat {
    first: usize,
    last: usize,
  },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Store {
  Global {
    name: usize,
    source: usize,
  },
  Upvalue {
    index: usize,
    source: usize,
  },
  Field {
    table: usize,
    key: Operand,
    value: Operand,
  },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Comparison {
  Equal,
  Less,
  LessEqual,
}

impl Comparison {
  pub fn symbol(self) -> &'static str {
    match self {
      Self::Equal => "==",
      Self::Less => "<",
      Self::LessEqual => "<=",
    }
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Test {
  Compare {
    operator: Comparison,
    left: Operand,
    right: Operand,
    sense: usize,
  },
  Truth {
    register: usize,
    jump_on_truthy: bool,
  },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RegisterCopy {
  pub source: usize,
  pub destination: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct TestSet {
  pub copy: RegisterCopy,
  sense: usize,
}

impl TestSet {
  // The VM compares this field to l_isfalse, which can only be 0 or 1.
  // Other values make the copy edge unconditional.
  pub fn jump_on_truthy(self) -> Option<bool> {
    match self.sense {
      0 => Some(false),
      1 => Some(true),
      _ => None,
    }
  }
}

impl Operation<'_> {
  fn value_destination(self, exit: Exit) -> Option<usize> {
    match self {
      Operation::Load { destination, .. } if exit == Exit::Next => Some(destination),
      Operation::Clear { first, .. } => Some(first),
      Operation::Method { destination, .. } => Some(destination),
      Operation::NewTable { target, .. } => Some(target),
      Operation::Call {
        callee,
        results: Arity::Open | Arity::Fixed(1),
        ..
      } => Some(callee),
      Operation::Vararg(Values {
        first,
        count: Arity::Open | Arity::Fixed(1),
      }) => Some(first),
      _ => None,
    }
  }

  // Calls and list stores also read their base register, before the open values.
  pub fn open_input(self) -> Option<usize> {
    match self {
      Self::Call {
        callee,
        arguments: Values {
          count: Arity::Open, ..
        },
        ..
      }
      | Self::TailCall {
        callee,
        arguments: Values {
          count: Arity::Open, ..
        },
      } => Some(callee),
      Self::List(ListBatch {
        table,
        values: Values {
          count: Arity::Open, ..
        },
        ..
      }) => Some(table),
      Self::Return(Values {
        first,
        count: Arity::Open,
      }) => Some(first),
      _ => None,
    }
  }

  pub fn open_result(self) -> Option<usize> {
    match self {
      Self::Call {
        callee,
        results: Arity::Open,
        ..
      } => Some(callee),
      Self::Vararg(Values {
        first,
        count: Arity::Open,
      }) => Some(first),
      _ => None,
    }
  }
}

#[derive(Clone, Copy)]
pub(crate) struct ClosureBindings<'a>(&'a [u32]);

impl ClosureBindings<'_> {
  pub fn iter(&self) -> impl Iterator<Item = Result<Capture, &'static str>> + '_ {
    self.0.iter().map(|&word| match fields(word) {
      (0, _, index, ..) => Ok(Capture::Local(index)),
      (4, _, index, ..) => Ok(Capture::Up(index)),
      _ => Err("unexpected closure binding"),
    })
  }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Exit {
  Next,
  Jump(usize),
  Branch { taken: usize, skipped: usize },
  Return,
  // Native callees can resume at the following RETURN.
  TailCall { resume: usize },
}

impl Exit {
  pub fn jump(self) -> Option<usize> {
    match self {
      Self::Jump(target) | Self::Branch { taken: target, .. } => Some(target),
      _ => None,
    }
  }

  pub fn branch(self) -> Option<(usize, usize)> {
    match self {
      Self::Branch { taken, skipped } => Some((taken, skipped)),
      _ => None,
    }
  }
}

#[derive(Clone, Copy)]
pub(crate) struct BlockInstruction<'a> {
  pub pc: usize,
  pub end: usize,
  word: u32,
  pub operation: Operation<'a>,
  pub exit: Exit,
}

impl BlockInstruction<'_> {
  pub fn has_structured_operands(&self, function: &Function) -> bool {
    let register = |slot| slot < usize::from(function.signature[3]);
    let constant = |index| index < function.constants.len();
    let upvalue = |index| index < usize::from(function.signature[0]);
    let operand = |operand| match operand {
      Operand::Register(slot) => register(slot),
      Operand::Constant(index) => constant(index),
    };
    let window = |first, count| match count {
      Arity::Fixed(count) if count > 0 => register(first + count - 1),
      _ => true,
    };
    match self.operation {
      Operation::Load { destination, value } => {
        register(destination)
          && match value {
            RegisterValue::Copy(source)
            | RegisterValue::Unary {
              register: source, ..
            } => register(source),
            RegisterValue::Constant(index) | RegisterValue::Global(index) => constant(index),
            RegisterValue::Boolean(_) => true,
            RegisterValue::Upvalue(index) => upvalue(index),
            RegisterValue::Field { table, key } => register(table) && operand(key),
            RegisterValue::Arithmetic { left, right, .. } => operand(left) && operand(right),
            RegisterValue::Concat { first, last } => register(first) && register(last),
          }
      }
      Operation::Clear { first, last } => register(first) && register(last),
      Operation::Store(store) => match store {
        Store::Global { name, source } => constant(name) && register(source),
        Store::Upvalue { index, source } => upvalue(index) && register(source),
        Store::Field { table, key, value } => register(table) && operand(key) && operand(value),
      },
      Operation::Method {
        destination,
        receiver,
        key,
      } => register(destination + 1) && register(receiver) && operand(key),
      Operation::NewTable { target, .. }
      | Operation::Close(target)
      | Operation::Closure { target, .. } => register(target),
      Operation::Jump => true,
      Operation::Test(Test::Compare { left, right, .. }) => operand(left) && operand(right),
      Operation::Test(Test::Truth {
        register: tested, ..
      }) => register(tested),
      Operation::TestSet(test) => register(test.copy.source) && register(test.copy.destination),
      Operation::Call {
        callee,
        arguments,
        results,
      } => register(callee) && window(arguments.first, arguments.count) && window(callee, results),
      Operation::TailCall { callee, arguments } => {
        // A tail call has no result window. Preserve the existing check
        // on a nonzero C operand when deciding whether it can be lifted.
        register(callee)
          && window(arguments.first, arguments.count)
          && window(callee, Arity::biased(fields(self.word).3))
      }
      Operation::Return(values) | Operation::Vararg(values) => {
        (values.count == Arity::Fixed(0) || register(values.first))
          && window(values.first, values.count)
      }
      Operation::List(batch) => {
        register(batch.table) && window(batch.values.first, batch.values.count)
      }
      Operation::ForPrepare(_) | Operation::ForStep(_) | Operation::IteratorStep { .. } => false,
    }
  }

  pub fn value_destination(&self) -> Option<usize> {
    self.operation.value_destination(self.exit)
  }

  // Compiler layout patterns require the canonical encodings.
  pub fn boolean_load(&self, value: bool, skip: bool) -> Option<usize> {
    match fields(self.word) {
      (2, destination, literal, skips, _)
        if literal == usize::from(value) && skips == usize::from(skip) =>
      {
        Some(destination)
      }
      _ => None,
    }
  }

  pub fn has_zero_jump_operand(&self) -> bool {
    matches!(fields(self.word), (22, 0, ..))
  }
}

impl<'a> InstructionGraph<'a> {
  pub fn value_destination(&self, pc: usize) -> Option<usize> {
    let instruction = self.at(pc)?;
    instruction.operation.value_destination(instruction.exit)
  }

  pub fn test_set(&self, pc: usize) -> Option<TestSet> {
    match self.at(pc)?.operation {
      Operation::TestSet(test) => Some(test),
      _ => None,
    }
  }

  pub fn lift(&self, pc: usize) -> Result<BlockInstruction<'a>, &'static str> {
    let word = *self.code.get(pc).ok_or("instruction outside prototype")?;
    let instruction = self.at(pc).ok_or_else(|| match fields(word) {
      (34, _, _, 0, _) => "missing SETLIST data",
      (36, ..) => "unknown child prototype or missing closure binding",
      (22 | 31 | 32, ..) => "invalid jump",
      _ => "unknown instruction or branch into instruction data",
    })?;
    Ok(BlockInstruction {
      pc,
      end: instruction.end,
      word,
      operation: instruction.operation,
      exit: instruction.exit,
    })
  }

  pub fn lift_block(
    &self,
    range: Range<usize>,
  ) -> impl Iterator<Item = Result<BlockInstruction<'a>, &'static str>> + '_ {
    let mut pc = range.start;
    std::iter::from_fn(move || {
      if pc >= range.end {
        return None;
      }
      let instruction = self.lift(pc).and_then(|instruction| {
        (instruction.end <= range.end)
          .then_some(instruction)
          .ok_or("branch into instruction data")
      });
      pc = instruction
        .as_ref()
        .map_or(range.end, |instruction| instruction.end);
      Some(instruction)
    })
  }
}

pub(super) fn decode(
  code: &[u32],
  pc: usize,
  end: usize,
  (op, a, b, c, bx): (usize, usize, usize, usize, usize),
) -> Option<(Operation<'_>, Exit)> {
  let arguments = || Values {
    first: a + 1,
    count: Arity::biased(b),
  };
  let load = |value| Operation::Load {
    destination: a,
    value,
  };
  let rk = Operand::decode;
  let operation = match op {
    0 => load(RegisterValue::Copy(b)),
    1 => load(RegisterValue::Constant(bx)),
    2 => load(RegisterValue::Boolean(b != 0)),
    3 => Operation::Clear { first: a, last: b },
    4 => load(RegisterValue::Upvalue(b)),
    5 => load(RegisterValue::Global(bx)),
    6 => load(RegisterValue::Field {
      table: b,
      key: rk(c),
    }),
    7 => Operation::Store(Store::Global {
      name: bx,
      source: a,
    }),
    8 => Operation::Store(Store::Upvalue {
      index: b,
      source: a,
    }),
    9 => Operation::Store(Store::Field {
      table: a,
      key: rk(b),
      value: rk(c),
    }),
    10 => Operation::NewTable {
      target: a,
      // NEWTABLE's C operand uses Lua's floating-byte size encoding.
      record_capacity: match c >> 3 {
        0 => c as u64,
        exponent => (1u64 << (exponent - 1)).saturating_mul((8 + (c & 7)) as u64),
      },
    },
    11 => Operation::Method {
      destination: a,
      receiver: b,
      key: rk(c),
    },
    12..=17 => load(RegisterValue::Arithmetic {
      operator: [
        Arithmetic::Add,
        Arithmetic::Subtract,
        Arithmetic::Multiply,
        Arithmetic::Divide,
        Arithmetic::Modulo,
        Arithmetic::Power,
      ][op - 12],
      left: rk(b),
      right: rk(c),
    }),
    18..=20 => load(RegisterValue::Unary {
      operator: [Unary::Minus, Unary::Not, Unary::Length][op - 18],
      register: b,
    }),
    21 => load(RegisterValue::Concat { first: b, last: c }),
    22 => Operation::Jump,
    23..=25 => Operation::Test(Test::Compare {
      operator: [Comparison::Equal, Comparison::Less, Comparison::LessEqual][op - 23],
      left: rk(b),
      right: rk(c),
      sense: a,
    }),
    26 => Operation::Test(Test::Truth {
      register: a,
      jump_on_truthy: c != 0,
    }),
    27 => Operation::TestSet(TestSet {
      copy: RegisterCopy {
        source: b,
        destination: a,
      },
      sense: c,
    }),
    28 => Operation::Call {
      callee: a,
      arguments: arguments(),
      results: Arity::biased(c),
    },
    29 => Operation::TailCall {
      callee: a,
      arguments: arguments(),
    },
    30 => Operation::Return(Values {
      first: a,
      count: Arity::biased(b),
    }),
    31 => Operation::ForStep(a),
    32 => Operation::ForPrepare(a),
    33 => Operation::IteratorStep {
      base: a,
      results: c,
    },
    34 => Operation::List(ListBatch {
      table: a,
      block: if c == 0 { code[pc + 1] as usize } else { c },
      values: Values {
        first: a + 1,
        count: Arity::list(b),
      },
    }),
    35 => Operation::Close(a),
    36 => Operation::Closure {
      target: a,
      prototype: bx,
      bindings: ClosureBindings(&code[pc + 1..end]),
    },
    37 => Operation::Vararg(Values {
      first: a,
      count: Arity::biased(b),
    }),
    _ => return None,
  };
  let exit = match operation {
    Operation::Load {
      value: RegisterValue::Boolean(_),
      ..
    } if c != 0 => Exit::Jump(end + 1),
    Operation::Jump | Operation::ForPrepare(_) => Exit::Jump(jump_target(code, pc)?),
    Operation::Test(_) | Operation::TestSet(_) | Operation::IteratorStep { .. } => Exit::Branch {
      taken: end,
      skipped: end + 1,
    },
    Operation::ForStep(_) => Exit::Branch {
      taken: jump_target(code, pc)?,
      skipped: end,
    },
    Operation::TailCall { .. } => Exit::TailCall { resume: end },
    Operation::Return(_) => Exit::Return,
    _ => Exit::Next,
  };
  Some((operation, exit))
}

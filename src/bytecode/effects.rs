//! Derive register effects from decoded instructions and their exits.

use super::{
  Arity, Capture, Exit, InstructionFlow, Operand, Operation, RegisterValue, Store, Test, Values,
};
use crate::registers::{range, slot, Registers};

impl Values {
  fn registers(self) -> Registers {
    let end = match self.count {
      Arity::Fixed(count) => self.first + count,
      Arity::Open => 256,
    };
    range(self.first, end)
  }
}

impl Operand {
  fn reads(self) -> Registers {
    match self {
      Self::Register(register) => slot(register),
      Self::Constant(_) => Registers::EMPTY,
    }
  }
}

impl RegisterValue {
  fn reads(self) -> Registers {
    match self {
      Self::Copy(register) | Self::Unary { register, .. } => slot(register),
      Self::Field { table, key } => slot(table) | key.reads(),
      Self::Arithmetic { left, right, .. } => left.reads() | right.reads(),
      Self::Concat { first, last } => range(first, last + 1),
      Self::Constant(_) | Self::Boolean(_) | Self::Upvalue(_) | Self::Global(_) => Registers::EMPTY,
    }
  }
}

pub(super) fn flow(operation: Operation<'_>, exit: Exit, end: usize) -> InstructionFlow {
  let none = Registers::EMPTY;
  let (reads, writes, skipped_writes) = match operation {
    Operation::Load { destination, value } => (value.reads(), slot(destination), none),
    Operation::Clear { first, last } => (none, range(first, last + 1), none),
    Operation::Store(store) => {
      let reads = match store {
        Store::Upvalue { source, .. } | Store::Global { source, .. } => slot(source),
        Store::Field { table, key, value } => slot(table) | key.reads() | value.reads(),
      };
      (reads, none, none)
    }
    Operation::Method {
      destination,
      receiver,
      key,
    } => (
      slot(receiver) | key.reads(),
      range(destination, destination + 2),
      none,
    ),
    Operation::NewTable { target, .. } => (none, slot(target), none),
    Operation::Jump | Operation::Close(_) => (none, none, none),
    Operation::Test(test) => {
      let reads = match test {
        Test::Compare { left, right, .. } => left.reads() | right.reads(),
        Test::Truth { register, .. } => slot(register),
      };
      (reads, none, none)
    }
    // TESTSET copies its operand only when the following jump executes.
    Operation::TestSet(test) => (slot(test.copy.source), slot(test.copy.destination), none),
    Operation::Call {
      callee,
      arguments,
      results,
    } => {
      // An open result has no statically known last register.
      let writes = match results {
        Arity::Fixed(count) => range(callee, callee + count),
        Arity::Open => none,
      };
      (slot(callee) | arguments.registers(), writes, none)
    }
    Operation::TailCall { callee, arguments } => (slot(callee) | arguments.registers(), none, none),
    Operation::Return(values) => (values.registers(), none, none),
    Operation::ForStep(base) => (range(base, base + 3), slot(base) | slot(base + 3), none),
    Operation::ForPrepare(base) => {
      let controls = range(base, base + 3);
      (controls, controls, none)
    }
    Operation::IteratorStep { base, results } => {
      let outputs = range(base + 3, base + 3 + results);
      // The iterator writes its result window regardless of how it exits.
      (range(base, base + 3), outputs | slot(base + 2), outputs)
    }
    Operation::List(batch) => (slot(batch.table) | batch.values.registers(), none, none),
    Operation::Closure {
      target, bindings, ..
    } => {
      let reads = bindings.iter().fold(none, |reads, binding| match binding {
        Ok(Capture::Local(register)) => reads | slot(register),
        _ => reads,
      });
      (reads, slot(target), none)
    }
    Operation::Vararg(values) => {
      let writes = match values.count {
        Arity::Fixed(_) => values.registers(),
        Arity::Open => none,
      };
      (none, writes, none)
    }
  };
  let successors = match exit {
    Exit::Next => [Some((end, writes)), None],
    Exit::Jump(target) => [Some((target, writes)), None],
    Exit::Branch { taken, skipped } => [Some((taken, writes)), Some((skipped, skipped_writes))],
    Exit::Return | Exit::TailCall { .. } => [None, None],
  };
  InstructionFlow { reads, successors }
}

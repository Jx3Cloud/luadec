//! Compare executable references without changing registers or control flow.

use super::{Chunk, Constant, Function};
use crate::bytecode::{
  fields, BlockInstruction, Capture, ClosureBindings, Exit, InstructionGraph, Operand, Operation,
  RegisterValue, Store, Test,
};

const B_MASK: u32 = 511 << 23;
const C_MASK: u32 = 511 << 14;

impl Chunk {
  /// Check whether every instruction has the same operands after resolving
  /// constants by value and upvalues by their enclosing closure bindings.
  /// Register slots, control flow, prototype order, and numeric representation
  /// must agree. Debug information and unreferenced constants are outside this
  /// comparison.
  pub fn matches_after_resolving_references(&self, other: &Self) -> bool {
    (self.layout.number, self.layout.integral) == (other.layout.number, other.layout.integral)
      && match_prototype(&self.main, &other.main, &identity_bindings(&self.main)).is_some()
  }
}

fn identity_bindings(function: &Function) -> Vec<usize> {
  (0..usize::from(function.signature[0])).collect()
}

fn match_prototype(left: &Function, right: &Function, upvalues: &[usize]) -> Option<()> {
  let len = left.code.len();
  if left.signature != right.signature
    || len == 0
    || len != right.code.len()
    || left.children.len() != right.children.len()
  {
    return None;
  }

  let left_graph = InstructionGraph::new(left);
  let right_graph = InstructionGraph::new(right);
  let right_upvalues = identity_bindings(right);
  let references = References {
    left: &left.constants,
    right: &right.constants,
    upvalues,
  };
  let mut child_maps = vec![None; left.children.len()];
  for (a, b) in left_graph
    .lift_block(0..len)
    .zip(right_graph.lift_block(0..len))
  {
    let (a, b) = (a.ok()?, b.ok()?);
    if a.pc != b.pc || a.end != b.end || a.exit != b.exit || !valid_targets(a, &left_graph) {
      return None;
    }
    if !references.matches_word(a.operation, left.code[a.pc], right.code[b.pc]) {
      return None;
    }
    let left_payload = &left.code[a.pc + 1..a.end];
    let right_payload = &right.code[b.pc + 1..b.end];
    if let (
      Operation::Closure {
        prototype,
        bindings: a,
        ..
      },
      Operation::Closure { bindings: b, .. },
    ) = (a.operation, b.operation)
    {
      let stack = usize::from(left.signature[3]);
      let from = capture_keys(a, left_payload, upvalues, stack)?;
      let to = capture_keys(b, right_payload, &right_upvalues, stack)?;
      match_bindings(&mut child_maps[prototype], from, to)?;
    } else if left_payload != right_payload {
      return None;
    }
  }
  for ((a, b), mapping) in left.children.iter().zip(&right.children).zip(child_maps) {
    let upvalues = mapping.unwrap_or_else(|| identity_bindings(a));
    match_prototype(a, b, &upvalues)?;
  }
  Some(())
}

fn valid_targets(instruction: BlockInstruction<'_>, graph: &InstructionGraph<'_>) -> bool {
  let is_start = |target| graph.at(target).is_some();
  match instruction.exit {
    Exit::Next => is_start(instruction.end),
    Exit::Jump(target) | Exit::TailCall { resume: target } => is_start(target),
    Exit::Branch { taken, skipped } => {
      let uses_jump_word = matches!(
        instruction.operation,
        Operation::Test(_) | Operation::TestSet(_) | Operation::IteratorStep { .. }
      );
      is_start(skipped)
        && graph
          .lift(taken)
          .is_ok_and(|target| !uses_jump_word || matches!(target.operation, Operation::Jump))
    }
    Exit::Return => true,
  }
}

// Capture payloads encode MOVE or GETUPVAL. Match the cell and preserve the
// other fields, even when the payload's position within the closure changes.
fn capture_keys(
  bindings: ClosureBindings<'_>,
  payload: &[u32],
  upvalues: &[usize],
  stack: usize,
) -> Option<Vec<(Capture, u32)>> {
  bindings
    .iter()
    .zip(payload)
    .map(|(binding, word)| {
      let capture = match binding.ok()? {
        Capture::Local(register) if register < stack => Capture::Local(register),
        Capture::Up(index) => Capture::Up(*upvalues.get(index)?),
        _ => return None,
      };
      Some((capture, word & !B_MASK))
    })
    .collect()
}

fn match_bindings(
  mapping: &mut Option<Vec<usize>>,
  from: Vec<(Capture, u32)>,
  to: Vec<(Capture, u32)>,
) -> Option<()> {
  if from.len() != to.len() {
    return None;
  }
  if let Some(map) = mapping {
    // A prototype may be instantiated more than once. The same slot
    // permutation must account for each of those closure instructions.
    return (map.len() == from.len()
      && from
        .iter()
        .zip(map)
        .all(|(binding, target)| to.get(*target) == Some(binding)))
    .then_some(());
  }
  let mut available: Vec<_> = to.into_iter().map(Some).collect();
  *mapping = Some(
    from
      .into_iter()
      .map(|binding| {
        let target = available.iter().position(|slot| *slot == Some(binding))?;
        available[target] = None;
        Some(target)
      })
      .collect::<Option<_>>()?,
  );
  Some(())
}

struct References<'a> {
  left: &'a [Constant],
  right: &'a [Constant],
  upvalues: &'a [usize],
}

impl References<'_> {
  fn matches_word(&self, operation: Operation<'_>, left: u32, right: u32) -> bool {
    let (_, _, b, c, bx) = fields(right);
    let (mask, matches) = match operation {
      Operation::Load {
        value: RegisterValue::Constant(index) | RegisterValue::Global(index),
        ..
      }
      | Operation::Store(Store::Global { name: index, .. }) => {
        (B_MASK | C_MASK, self.constant(index, bx))
      }
      Operation::Load {
        value: RegisterValue::Upvalue(index),
        ..
      }
      | Operation::Store(Store::Upvalue { index, .. }) => {
        (B_MASK, self.upvalues.get(index) == Some(&b))
      }
      Operation::Load {
        value: RegisterValue::Field { key, .. },
        ..
      }
      | Operation::Method { key, .. } => (C_MASK, self.operand(key, c)),
      Operation::Store(Store::Field {
        key: first,
        value: second,
        ..
      })
      | Operation::Load {
        value:
          RegisterValue::Arithmetic {
            left: first,
            right: second,
            ..
          },
        ..
      }
      | Operation::Test(Test::Compare {
        left: first,
        right: second,
        ..
      }) => (
        B_MASK | C_MASK,
        self.operand(first, b) && self.operand(second, c),
      ),
      _ => (0, true),
    };
    matches && left & !mask == right & !mask
  }

  fn operand(&self, left: Operand, right: usize) -> bool {
    match left {
      Operand::Register(register) => register == right,
      Operand::Constant(index) => right
        .checked_sub(256)
        .is_some_and(|right| self.constant(index, right)),
    }
  }

  fn constant(&self, left: usize, right: usize) -> bool {
    self
      .left
      .get(left)
      .is_some_and(|value| self.right.get(right) == Some(value))
  }
}

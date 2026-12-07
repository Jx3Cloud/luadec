//! Preserve staged values when inlining would change reference order.

use crate::bytecode::{InstructionFlow, Operand, Operation, Store};
use crate::ir::constructors::remaining_record_fields;
use crate::ir::{Lift, Stmt};
use crate::pass::Analyze;
use crate::registers::{range, slot, Registers};
use crate::source::OptimizationLevel;
use std::ops::Range;

pub(super) struct AnalyzeParallelNameOrder;

impl Analyze<(&Lift<'_>, Range<usize>)> for AnalyzeParallelNameOrder {
  type Facts = bool;

  fn analyze(&self, (lift, assignment): (&Lift<'_>, Range<usize>)) -> bool {
    let references = lift.first_references();
    let mut constant = None;
    let mut upvalue = None;
    for pc in assignment.clone() {
      let Ok(instruction) = lift.graph.lift(pc) else {
        continue;
      };
      let target = match instruction.operation {
        Operation::Store(Store::Global { name, .. })
        | Operation::Store(Store::Field {
          key: Operand::Constant(name),
          ..
        }) => Some((name, &references.constants, &mut constant, true)),
        Operation::Store(Store::Upvalue { index, .. }) => {
          Some((index, &references.upvalues, &mut upvalue, false))
        }
        _ => None,
      };
      let Some((index, first, previous, interned)) = target else {
        continue;
      };
      if first.get(index) != Some(&pc) {
        continue;
      }
      // Targets precede the RHS in source, even when their constants
      // first appear in store instructions after the values are loaded.
      let target_precedes_values = interned
        && first[index + 1..]
          .iter()
          .any(|reference| (assignment.start..pc).contains(reference));
      if target_precedes_values || previous.is_some_and(|higher| higher > index) {
        return true;
      }
      *previous = Some(index);
    }
    false
  }
}

pub(in crate::ir) struct AnalyzeStoredValueOrder {
  pub start: usize,
  pub store_pc: usize,
}

impl Analyze<(&Lift<'_>, Store, &[Stmt])> for AnalyzeStoredValueOrder {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, store, body): (&Lift<'_>, Store, &[Stmt])) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let references = lift.first_references();
    let (base, target, references) = match store {
      Store::Global { name, source } => (source, name, &references.constants),
      Store::Upvalue { index, source } => (source, index, &references.upvalues),
      Store::Field {
        table,
        key: Operand::Constant(index),
        value: Operand::Register(source),
      } if table < source => (source, index, &references.constants),
      _ => return None,
    };
    if references.get(target) != Some(&self.store_pc) {
      return None;
    }
    if matches!(store, Store::Field { table, .. } if remaining_record_fields(body, table).is_some_and(|fields| fields != 0))
    {
      // An enclosing constructor's key can be interned before this field
      // even though its first instruction reference appears in the value.
      return None;
    }

    // Walk back over the value's dependencies. The compiler interns a
    // direct assignment's destination before parsing the value. A first
    // reference in the value with a smaller index proves the reverse order.
    let mut needed = slot(base);
    for at in (self.start..self.store_pc).rev() {
      lift.graph.value_destination(at)?;
      let InstructionFlow {
        reads,
        successors: [Some((next, writes)), None],
      } = lift.graph.at(at)?.flow
      else {
        return None;
      };
      if next != at + 1 {
        return None;
      }
      let writes = match (lift.graph.open_result(at), lift.graph.open_input(next)) {
        (Some(producer), Some(consumer)) if producer > consumer => range(producer, 256),
        _ => writes,
      };
      if needed & writes == Registers::EMPTY {
        return None;
      }
      if references[..target].contains(&at) {
        return (!lift.has_external_entry(at, self.store_pc + 1)).then_some(base);
      }
      needed = ((needed & !writes) | reads) & !Registers::below(base);
    }
    None
  }
}

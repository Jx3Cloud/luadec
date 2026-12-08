//! Preserve staged values when inlining would change reference order.

use crate::bytecode::{InstructionFlow, Operand, Operation, Store};
use crate::ir::constructors::remaining_record_fields;
use crate::ir::{Expr, Lift, Stmt};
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
      let Some(&reference) = first.get(index) else {
        continue;
      };
      // Targets precede the RHS in source, even when their constants
      // first appear in an operand that reads the same field, or in the
      // store after the values are loaded.
      let target_precedes_values = interned
        && reference <= pc
        && first[index + 1..]
          .iter()
          .any(|at| (assignment.start..reference).contains(at));
      if target_precedes_values || reference == pc && previous.is_some_and(|higher| higher > index)
      {
        return true;
      }
      if reference == pc {
        *previous = Some(index);
      }
    }
    false
  }
}

pub(in crate::ir) struct AnalyzeStoredValueOrder {
  pub start: usize,
  pub store_pc: usize,
  pub value_start: Option<usize>,
}

// A direct assignment interns its target before the RHS. A smaller
// reference index first used in the value proves it was evaluated separately.
fn references_before_store<'a>(
  lift: &'a Lift<'_>,
  store: Store,
  pc: usize,
) -> Option<(usize, &'a [usize])> {
  let references = lift.first_references();
  let (source, target, references) = match store {
    Store::Global { name, source } => (source, name, &references.constants),
    Store::Upvalue { index, source } => (source, index, &references.upvalues),
    Store::Field {
      table,
      key: Operand::Constant(index),
      value: Operand::Register(source),
    } if table < source => (source, index, &references.constants),
    _ => return None,
  };
  (references.get(target) == Some(&pc)).then(|| (source, &references[..target]))
}

pub(in crate::ir) fn ordered_store_source(lift: &Lift<'_>, value: Range<usize>) -> Option<usize> {
  let Operation::Store(store) = lift.graph.lift(value.end).ok()?.operation else {
    return None;
  };
  let (source, preceding) = references_before_store(lift, store, value.end)?;
  preceding
    .iter()
    .any(|at| value.contains(at))
    .then_some(source)
}

impl Analyze<(&Lift<'_>, Store, &[Stmt])> for AnalyzeStoredValueOrder {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, store, body): (&Lift<'_>, Store, &[Stmt])) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (base, preceding) = references_before_store(lift, store, self.store_pc)?;
    if matches!(store, Store::Field { table, .. } if remaining_record_fields(body, table).is_some_and(|fields| fields != 0))
    {
      // An enclosing constructor's key can be interned before this field
      // even though its first instruction reference appears in the value.
      return None;
    }

    // A short-circuit value can reach the store through a jump from an
    // earlier operand. Check the entire value span for references and entries.
    if let Some(first) = self.value_start {
      if matches!(body.last(), Some(Stmt::Set(to, from))
        if matches!((to.as_slice(), from.as_slice()),
          ([Expr::Reg(dst)], [Expr::Binary("and" | "or", ..)]) if *dst == base))
        && preceding
          .iter()
          .any(|at| (first..self.store_pc).contains(at))
        && !lift.has_external_entry(first, self.store_pc + 1)
      {
        return Some(base);
      }
    }

    // Walk back over the value's dependencies for a straight-line producer.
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
      if preceding.contains(&at) {
        return (!lift.has_external_entry(at, self.store_pc + 1)).then_some(base);
      }
      needed = ((needed & !writes) | reads) & !Registers::below(base);
    }
    None
  }
}

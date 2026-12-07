//! Follow stores between operand frames and retain their register reads.

use crate::bytecode::{Exit, Operand, Operation, RegisterValue, Store};
use crate::ir::Lift;
use crate::pass::Analyze;
use crate::registers::{slot, Registers};
use std::ops::RangeInclusive;

pub(in crate::ir) struct AnalyzeStoreRun {
  pub end: usize,
}

pub(in crate::ir) struct StoreRun {
  pub next: usize,
  pub reads: Registers,
  pub constant_values: bool,
  // A parallel assignment can store prepared values from highest to
  // lowest. Retain that leading range and stop it at the first gap.
  pub staged_sources: Option<RangeInclusive<usize>>,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeStoreRun {
  type Facts = StoreRun;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> StoreRun {
    let mut stores = StoreRun {
      next: start,
      reads: Registers::EMPTY,
      constant_values: true,
      staged_sources: None,
    };
    let mut staged_end = start;
    let limit = self.end.min(start + 32);
    for step in lift.graph.lift_block(start..limit) {
      let Ok(step) = step else { break };
      if step.exit != Exit::Next {
        break;
      }
      if let (true, Operation::Store(store)) = (step.pc == stores.next, step.operation) {
        let Some(instruction) = lift.graph.at(step.pc) else {
          break;
        };
        stores.next = step.end;
        stores.reads |= instruction.flow.reads;
        stores.constant_values &= matches!(
          store,
          Store::Field {
            value: Operand::Constant(_),
            ..
          }
        );
      }
      if let Some(source) = staged_store(step.operation)
        .map(|store| store.source)
        .filter(|source| {
          step.pc == staged_end
            && stores
              .staged_sources
              .as_ref()
              .is_none_or(|range| source + 1 == *range.start())
        })
      {
        let highest = stores
          .staged_sources
          .as_ref()
          .map_or(source, |range| *range.end());
        stores.staged_sources = Some(source..=highest);
        staged_end = step.end;
      }
      // A copy can continue a staged assignment. Keep its instruction
      // as the end of the plain store prefix for allocation analysis.
      if step.pc >= stores.next && step.pc >= staged_end {
        break;
      }
    }
    stores
  }
}

pub(in crate::ir) struct StagedStore {
  pub source: usize,
  pub target_reads: Registers,
}

pub(in crate::ir) fn staged_store(operation: Operation<'_>) -> Option<StagedStore> {
  let (source, target_reads) = match operation {
    Operation::Load {
      destination,
      value: RegisterValue::Copy(source),
    } if destination < source => (source, Registers::EMPTY),
    Operation::Store(Store::Global { source, .. } | Store::Upvalue { source, .. }) => {
      (source, Registers::EMPTY)
    }
    Operation::Store(Store::Field {
      table,
      key,
      value: Operand::Register(source),
    }) if table < source && !matches!(key, Operand::Register(key) if key >= source) => {
      let key = match key {
        Operand::Register(key) => slot(key),
        Operand::Constant(_) => Registers::EMPTY,
      };
      (source, slot(table) | key)
    }
    _ => return None,
  };
  Some(StagedStore {
    source,
    target_reads,
  })
}

//! Recover table allocations and list writes while their origins are known.
use super::origins::{StatementOrigin, StatementOrigins};
use super::stack::OpenValues;
use super::{Expr, Lift, Stmt};
use crate::bytecode::{
  Arity, BlockInstruction, ListBatch, Operation, RegisterValue, FIELDS_PER_SETLIST,
};
use crate::registers::Registers;
use crate::source::OptimizationLevel;
use Expr::Reg;

pub(super) struct ConstructorStep {
  pub statement: Stmt,
  pub replaced_prefix: Option<StatementOrigin>,
}

impl Lift<'_> {
  pub(super) fn lift_constructor(
    &self,
    instruction: BlockInstruction<'_>,
    end: usize,
    operands: &mut OpenValues,
    body: &[Stmt],
    origins: &mut StatementOrigins,
  ) -> Option<ConstructorStep> {
    match instruction.operation {
      Operation::NewTable {
        target,
        record_capacity,
      } => {
        let follows_nil_operands = self.optimization == OptimizationLevel::Roundtrip
          && matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Expr::Nil]));
        if follows_nil_operands || self.all_captures & !Registers::below(target) != Registers::EMPTY
        {
          origins.record_constructor(target, body.len(), instruction.pc);
        }
        Some(ConstructorStep {
          statement: Stmt::Set(
            vec![Reg(target)],
            vec![Expr::Table {
              base: target,
              fields: Vec::new(),
              remaining_records: record_capacity,
            }],
          ),
          replaced_prefix: None,
        })
      }
      Operation::List(batch) => {
        let list = Stmt::List(batch.table, batch.offset()?, operands.take(batch.values)?);
        if let Some(origin) = origins.constructor_at(batch.table) {
          if let Some(statement) =
            self.fold_constructor_batch(&instruction, end, batch, body, origin, &list)
          {
            return Some(ConstructorStep {
              statement,
              replaced_prefix: Some(origin),
            });
          }
        }
        Some(ConstructorStep {
          statement: list,
          replaced_prefix: None,
        })
      }
      _ => None,
    }
  }

  fn fold_constructor_batch(
    &self,
    instruction: &BlockInstruction<'_>,
    end: usize,
    batch: ListBatch,
    body: &[Stmt],
    origin: StatementOrigin,
    list: &Stmt,
  ) -> Option<Stmt> {
    let next = instruction.end;
    if next > end
      || matches!(batch.values.count, Arity::Fixed(count) if count > FIELDS_PER_SETLIST)
      || body.get(origin.statement)?.table_destination()? != batch.table
      || self.has_external_entry(origin.instruction, next)
    {
      return None;
    }
    // Finish the frame before an enclosing scope combines captures
    // that never observed this allocation.
    crate::simplify::constructor_frame(
      batch.table,
      &body[origin.statement..],
      Some(list),
      self.live_at(next),
      self.captured_at(origin.instruction) | self.captured_at(instruction.pc),
      &self.f.constants,
    )
  }

  pub(super) fn copy_feeds_list_batch(&self, pc: usize, destination: usize) -> bool {
    // An unbroken run of MOVE instructions prepares the list registers.
    // Keep these copies available to the constructor pass.
    for at in pc + 1..=pc + FIELDS_PER_SETLIST {
      match self
        .graph
        .lift(at)
        .ok()
        .map(|instruction| instruction.operation)
      {
        Some(Operation::Load {
          value: RegisterValue::Copy(_),
          ..
        }) => {}
        Some(Operation::List(batch)) => return batch.reads_fixed_operand(destination),
        _ => return false,
      }
    }
    false
  }

  pub(super) fn retains_constructor_receiver(
    &self,
    body: &[Stmt],
    table: usize,
    pc: usize,
    end: usize,
  ) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip
      || !self
        .prepared_value_base(pc + 1, end)
        .is_some_and(|base| base > table)
      || self.captured_at(pc).contains(table)
    {
      return false;
    }

    let mut records = 0;
    for statement in body.iter().rev().take(64) {
      match statement {
        Stmt::Set(targets, values) => {
          if targets
            .iter()
            .any(|target| matches!(target, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table))
          {
            // NEWTABLE encodes an upper bound on the record count. A store
            // beyond that count must follow the initializer, even for a mixed
            // constructor whose list fields are flushed separately.
            return matches!(
              (targets.as_slice(), values.as_slice()),
              ([Expr::Reg(slot)], [Expr::Table { base, remaining_records, .. }])
                if *slot == table && *base == table && records >= *remaining_records
            );
          }
          if matches!(targets.as_slice(), [Expr::Field(receiver, _)]
            if matches!(&**receiver, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table))
          {
            records += 1;
          }
        }
        Stmt::List(..) => {}
        Stmt::Call { base, .. } if *base > table => {}
        _ => break,
      }
    }
    false
  }
}

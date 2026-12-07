//! Recover table allocations and list writes while their origins are known.
use super::origins::{OperandGroup, StatementOrigin, StatementOrigins};
use super::stack::OpenValues;
use super::{Expr, Lift, Stmt};
use crate::bytecode::{
  Arity, BlockInstruction, ListBatch, Operation, RegisterValue, FIELDS_PER_SETLIST,
};
use crate::pass::{Plan, Transform};
use crate::registers::Registers;
use crate::source::OptimizationLevel;
use Expr::Reg;

pub(super) struct ConstructorStep {
  pub statement: Stmt,
  pub replaced_prefix: Option<OperandGroup>,
  pub starts_constructor: Option<usize>,
}

pub(super) struct ConstructorInput<'state, 'code> {
  pub lift: &'state Lift<'code>,
  pub instruction: BlockInstruction<'code>,
  pub end: usize,
  pub operands: &'state mut OpenValues,
  pub body: &'state [Stmt],
  pub origins: &'state StatementOrigins,
}

pub(super) struct LiftConstructor;

impl Transform<ConstructorInput<'_, '_>> for LiftConstructor {
  type Output = Option<ConstructorStep>;

  fn apply(&self, input: ConstructorInput<'_, '_>) -> Self::Output {
    let ConstructorInput {
      lift,
      instruction,
      end,
      operands,
      body,
      origins,
    } = input;
    match instruction.operation {
      Operation::NewTable {
        target,
        record_capacity,
      } => {
        let follows_nil_operands = lift.optimization == OptimizationLevel::Roundtrip
          && matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Expr::Nil]));
        let starts_constructor = (follows_nil_operands
          || lift.all_captures & !Registers::below(target) != Registers::EMPTY)
          .then_some(target);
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
          starts_constructor,
        })
      }
      Operation::List(batch) => {
        let list = Stmt::List(batch.table, batch.offset()?, operands.take(batch.values)?);
        if let Some(step) = origins.constructor_at(batch.table).and_then(|origin| {
          PlanListBatch.plan(ListBatchInput {
            lift,
            instruction,
            end,
            batch,
            body,
            origin,
            list: &list,
          })
        }) {
          return Some(step);
        }
        Some(ConstructorStep {
          statement: list,
          replaced_prefix: None,
          starts_constructor: None,
        })
      }
      _ => None,
    }
  }
}

struct PlanListBatch;

struct ListBatchInput<'state, 'code> {
  lift: &'state Lift<'code>,
  instruction: BlockInstruction<'code>,
  end: usize,
  batch: ListBatch,
  body: &'state [Stmt],
  origin: StatementOrigin,
  list: &'state Stmt,
}

impl Plan<ListBatchInput<'_, '_>> for PlanListBatch {
  type Output = Option<ConstructorStep>;

  fn plan(&self, input: ListBatchInput<'_, '_>) -> Self::Output {
    let ListBatchInput {
      lift,
      instruction,
      end,
      batch,
      body,
      origin,
      list,
    } = input;
    let continuation = instruction.end;
    if continuation > end
      || matches!(batch.values.count, Arity::Fixed(count) if count > FIELDS_PER_SETLIST)
      || body.get(origin.statement)?.table_destination()? != batch.table
      || lift.has_external_entry(origin.instruction, continuation)
    {
      return None;
    }
    // Finish the frame before an enclosing scope combines captures
    // that never observed this allocation.
    let statement = crate::simplify::constructor_frame(
      batch.table,
      &body[origin.statement..],
      Some(list),
      lift.live_at(continuation),
      lift.captured_at(origin.instruction) | lift.captured_at(instruction.pc),
      &lift.f.constants,
    )?;
    Some(ConstructorStep {
      statement,
      replaced_prefix: Some(OperandGroup {
        origin,
        continuation,
      }),
      starts_constructor: None,
    })
  }
}

impl Lift<'_> {
  pub(super) fn list_batch_for_copy(&self, pc: usize, destination: usize) -> Option<ListBatch> {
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
        Some(Operation::List(batch)) => {
          return batch.reads_fixed_operand(destination).then_some(batch)
        }
        _ => return None,
      }
    }
    None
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

    remaining_record_fields(body, table) == Some(0)
  }
}

pub(super) fn remaining_record_fields(body: &[Stmt], table: usize) -> Option<u64> {
  let mut records: u64 = 0;
  for statement in body.iter().rev().take(64) {
    match statement {
      Stmt::Set(targets, values) => {
        if targets.iter().any(
          |target| matches!(target, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table),
        ) {
          // NEWTABLE encodes an upper bound on the record count. A store
          // beyond that count must follow the initializer, even for a mixed
          // constructor whose list fields are flushed separately.
          return match (targets.as_slice(), values.as_slice()) {
            (
              [Expr::Reg(slot)],
              [Expr::Table {
                base,
                remaining_records,
                ..
              }],
            ) if *slot == table && *base == table => {
              Some(remaining_records.saturating_sub(records))
            }
            _ => None,
          };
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
  None
}

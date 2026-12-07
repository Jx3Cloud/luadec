//! Preserve local allocation evidence carried by literal initializers.
use super::{CloseKind, Expr, Lift, LocalScopeEnd, Stmt, UnaryOp};
use crate::bytecode::{BlockInstruction, Exit, Operand, Operation, RegisterValue, Store, Test};
use crate::pass::{Analyze, Transform};
use crate::registers::{slot, Registers};
use crate::source::OptimizationLevel;
use crate::structure::{IteratorRegion, LoopRegion};
use std::collections::{BTreeMap, BTreeSet};

enum InitializerLayout {
  Ordinary,
  RetainValue,
  EndBeforeReuse(usize),
}

pub(super) struct AnalyzeStoredBinding {
  pub pc: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, Store, &[Stmt])> for AnalyzeStoredBinding {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, store, prefix): (&Lift<'_>, Store, &[Stmt])) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip || self.pc + 1 >= self.end {
      return None;
    }
    let source = match store {
      Store::Global { source, .. } | Store::Upvalue { source, .. } => source,
      Store::Field {
        table,
        key,
        value: Operand::Register(source),
      } if table < source && !matches!(key, Operand::Register(key) if key >= source) => source,
      _ => return None,
    };
    let Some(Stmt::Set(targets, values)) = prefix.last() else {
      return None;
    };
    if !matches!((targets.as_slice(), values.as_slice()),
      ([Expr::Reg(target)], [Expr::Call(..) | Expr::Method(..) | Expr::Closure { .. }])
        if *target == source)
    {
      return None;
    }
    // The store is the local's last bytecode read. A subsequent operand
    // frame above it is evidence that the source slot remains allocated.
    let (next, _, _) = lift.assignment_successor(self.pc + 1, self.end);
    if next >= self.end || lift.live_at(self.pc + 1).contains(source) {
      return None;
    }
    let base = source + 1;
    (lift.graph.value_destination(next) == Some(base)
      && (lift.prepared_value_base(next, self.end) == Some(base)
        || lift.assignment_reuse_base(next, self.end, false) == Some(base)))
    .then_some(source)
  }
}

pub(super) struct AnalyzeIteratorLocals;

impl Analyze<(&Lift<'_>, &BTreeSet<usize>)> for AnalyzeIteratorLocals {
  // Literal instruction to the continuation of the loop that needs its slot.
  type Facts = BTreeMap<usize, usize>;

  fn analyze(&self, (lift, block_starts): (&Lift<'_>, &BTreeSet<usize>)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return BTreeMap::new();
    }
    lift
      .loop_regions
      .values()
      .flatten()
      .filter_map(|region| {
        let LoopRegion::Iterator(iterator) = region else {
          return None;
        };
        let start = *block_starts.range(..=iterator.entry).next_back()?;
        let initializer = literal_below_iterator(lift, iterator, start)?;
        Some((initializer, iterator.continuation))
      })
      .collect()
  }
}

fn literal_below_iterator(
  lift: &Lift<'_>,
  iterator: &IteratorRegion,
  start: usize,
) -> Option<usize> {
  // Lua starts the control frame at the first slot above its active locals.
  // Track the scalar write to the slot immediately below it across the
  // straight-line instructions that can share the iterator's entry block.
  let register = iterator.base.checked_sub(1)?;
  let incoming = usize::from(lift.f.signature[1]) + usize::from(lift.f.signature[2] & 4 != 0);
  if register < incoming {
    return None;
  }
  let mut initializer = None;
  let mut pc = start;
  while pc < iterator.entry {
    let instruction = lift.graph.lift(pc).ok()?;
    let flow = lift.graph.at(pc)?.flow;
    let [Some((next, writes)), None] = flow.successors else {
      return None;
    };
    if instruction.exit != Exit::Next || next > iterator.entry {
      return None;
    }
    match instruction.operation {
      Operation::Load {
        destination,
        value: RegisterValue::Constant(_) | RegisterValue::Boolean(_),
      } if destination == register => initializer = Some(pc),
      Operation::Clear { first, last } if first == register && last == register => {
        initializer = Some(pc);
      }
      Operation::Close(base) if base <= register => initializer = None,
      operation
        if flow.reads.contains(register)
          || writes.contains(register)
          || operation.open_result().is_some_and(|base| base <= register) =>
      {
        initializer = None;
      }
      _ => {}
    }
    pc = next;
  }
  initializer
}

pub(super) struct AnalyzeGuardLocal {
  pub continuation: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, BlockInstruction<'_>)> for AnalyzeGuardLocal {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, test): (&Lift<'_>, BlockInstruction<'_>)) -> Self::Facts {
    let join = self.continuation;
    let Operation::Test(Test::Truth { register, .. }) = test.operation else {
      return None;
    };
    let jump = lift.graph.lift(test.end).ok()?;
    if lift.optimization != OptimizationLevel::Roundtrip
      || join >= self.end
      || !matches!(jump.operation, Operation::Jump)
      || jump.exit != Exit::Jump(join)
      || jump.end >= join
      || lift.graph.value_destination(test.pc.checked_sub(1)?) != Some(register)
    {
      return None;
    }
    // The skipped arm reaches a fresh operand frame. A temporary used
    // only for a truth test would be released before this allocation.
    let next = register + 1;
    let allocation = lift.graph.lift(join).ok()?;
    let closure =
      matches!(allocation.operation, Operation::Closure { target, .. } if target == next);
    let iterator = (join + 3 < self.end)
      && (0..3).all(|offset| lift.graph.value_destination(join + offset) == Some(next + offset))
      && lift.graph.lift(join + 3).is_ok_and(
        |instruction| matches!(instruction.operation, Operation::ForPrepare(base) if base == next),
      );
    let reserves_slot =
      closure || iterator || lift.assignment_reuse_base(join, self.end, false) == Some(next);
    (reserves_slot && !lift.live_at(join).contains(register)).then_some(register)
  }
}

pub(super) struct PreserveGuardLocal(pub usize);

impl Transform<&mut Stmt> for PreserveGuardLocal {
  type Output = ();

  fn apply(&self, statement: &mut Stmt) {
    let Stmt::If(condition, yes, no) = statement else {
      return;
    };
    if !no.is_empty() || !matches!(yes.as_slice(), [Stmt::Return { .. } | Stmt::Break]) {
      return;
    }
    let tested = match condition {
      Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) => inner.as_mut(),
      condition => condition,
    };
    if matches!(*tested, Expr::Reg(register) if register == self.0) {
      *tested = Expr::RetainedLocal(self.0);
    }
  }
}

impl Lift<'_> {
  pub(super) fn preserve_initializer_layout(
    &self,
    instruction: &BlockInstruction<'_>,
    end: usize,
    iterator_local: bool,
    statement: Stmt,
  ) -> Stmt {
    if self.optimization != OptimizationLevel::Roundtrip {
      return statement;
    }
    let layout = if iterator_local {
      InitializerLayout::RetainValue
    } else {
      self.initializer_layout(instruction, end)
    };
    match layout {
      InitializerLayout::Ordinary => statement,
      InitializerLayout::EndBeforeReuse(register) => {
        Stmt::Locals(slot(register), vec![statement], LocalScopeEnd::BeforeReuse)
      }
      InitializerLayout::RetainValue => {
        let Stmt::Set(targets, mut values) = statement else {
          unreachable!();
        };
        let literal = Expr::RetainedLiteral(Box::new(values.pop().unwrap()));
        Stmt::Set(targets, vec![literal])
      }
    }
  }

  fn initializer_layout(
    &self,
    instruction: &BlockInstruction<'_>,
    end: usize,
  ) -> InitializerLayout {
    let (base, scalar, nil_end) = match instruction.operation {
      Operation::Load {
        destination,
        value: RegisterValue::Constant(_) | RegisterValue::Boolean(_),
      } if instruction.exit == Exit::Next => (destination, true, None),
      Operation::Clear { first, last } => (first, first == last, Some(last)),
      _ => return InitializerLayout::Ordinary,
    };
    let pc = instruction.pc;
    if scalar {
      if self.releases_literal_slot(pc, end, base) {
        return InitializerLayout::EndBeforeReuse(base);
      }
      if self.scalar_initializer_reserves_slot(pc, end, base) {
        return InitializerLayout::RetainValue;
      }
    }
    if nil_end.is_some_and(|last| self.nil_initializer_reserves_slots(pc, end, base, last)) {
      return InitializerLayout::RetainValue;
    }
    InitializerLayout::Ordinary
  }

  fn scalar_initializer_reserves_slot(&self, pc: usize, end: usize, register: usize) -> bool {
    self.guard_reserves_literal_slot(pc, end, register)
      || self.condition_reserves_slot(pc, end, register)
      || self.lower_guard_reserves_slot(pc, end, register)
      || self.calls_reserve_literal_slot(pc, end, register)
      || self.literal_after_call_copy(pc, register)
      || self.arithmetic_reassigns_below_literal(pc, end, register)
  }

  fn nil_initializer_reserves_slots(
    &self,
    pc: usize,
    end: usize,
    base: usize,
    last: usize,
  ) -> bool {
    base < last
      && (self.call_reassigns_nil_group(pc, end, base, last)
        || self.field_store_reuses_slot_above_nil_group(pc, end, base, last))
      || self.closures_reserve_nil_group(pc, end, base, last)
  }

  pub(super) fn lift_local_close(
    &self,
    pc: usize,
    next: usize,
    end: usize,
    base: usize,
    body: &[Stmt],
  ) -> Option<Stmt> {
    let closes = self.all_captures & !Registers::below(base);
    // When a return also ends the lexical arm, its table's slot may
    // still separate this arm's allocation from the next one.
    let ends_lexical_arm = self.optimization == OptimizationLevel::Roundtrip
      && next == end
      && closes == slot(base)
      && match self.ins(next) {
        Some((30, _, 1, _, _))
          if next + 1 == self.f.code.len()
            && body.first().and_then(Stmt::local_initializer) == Some(slot(base)) =>
        {
          true
        }
        Some((30, ..)) => {
          self.dead_from(vec![(next, closes)])
            && body
              .iter()
              .any(|stmt| stmt.table_destination() == Some(base))
        }
        _ => false,
      };
    if closes == Registers::EMPTY || self.ins(next).is_some_and(|i| i.0 == 30) && !ends_lexical_arm
    {
      return None;
    }
    Some(Stmt::Close {
      slots: closes,
      pc,
      base,
      live_after: self.live_at(next),
      kind: CloseKind::Scope(Registers::EMPTY),
    })
  }
}

//! Preserve bindings whose register slots affect subsequent allocations.
use super::frames::{
  AnalyzeConditionOperandFrame, AnalyzeDeadInitializerFrame, AnalyzeFrameFrontier,
  AnalyzeGuardedScalarFrame, AnalyzeNilStatementFrame, AnalyzeNumericIteratorFrame,
  AnalyzeReassignedInitializerFrame,
};
use super::{CloseKind, Expr, Lift, LocalScopeEnd, Stmt, UnaryOp};
use crate::bytecode::{
  Arity, BlockInstruction, Exit, Operand, Operation, RegisterValue, Store, Test,
};
use crate::pass::{Analyze, Transform};
use crate::registers::{range, slot, Registers};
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

impl Analyze<(&Lift<'_>, &[Stmt])> for AnalyzeStoredBinding {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, prefix): (&Lift<'_>, &[Stmt])) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip || self.pc + 1 >= self.end {
      return None;
    }
    let Some(Stmt::Set(targets, values)) = prefix.last() else {
      return None;
    };
    let (
      [Expr::Reg(source)],
      [Expr::Call(..)
      | Expr::Method(..)
      | Expr::Closure { .. }
      | Expr::Binary(..)
      | Expr::Field(..)
      | Expr::Global(_)
      | Expr::Up(_)],
    ) = (targets.as_slice(), values.as_slice())
    else {
      return None;
    };
    let source = *source;
    let reads = lift.graph.at(self.pc)?.flow.reads;
    // The store is the local's last bytecode read. A subsequent operand
    // frame above it is evidence that the source slot remains allocated.
    if !reads.contains(source)
      || reads & !Registers::below(source + 1) != Registers::EMPTY
      || lift.live_at(self.pc + 1).contains(source)
    {
      return None;
    }
    let frontier = AnalyzeFrameFrontier {
      reserved: source,
      end: self.end,
    };
    (frontier.analyze((lift, &[self.pc + 1])) == Some(source + 1)).then_some(source)
  }
}

pub(super) struct AnalyzeArithmeticCallBinding {
  pub start: usize,
  pub pc: usize,
  pub end: usize,
}

pub(super) struct AnalyzeStoredFieldKey {
  pub pc: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, &[Stmt], Store)> for AnalyzeStoredFieldKey {
  type Facts = bool;

  fn analyze(&self, (lift, prefix, store): (&Lift<'_>, &[Stmt], Store)) -> bool {
    let Store::Field {
      table,
      key: Operand::Register(key),
      value: Operand::Register(source),
    } = store
    else {
      return false;
    };
    lift.optimization == OptimizationLevel::Roundtrip
      && table < key
      && source == key + 1
      && matches!(prefix.last(), Some(Stmt::Set(to, from))
        if matches!((to.as_slice(), from.as_slice()),
          ([Expr::Reg(dest)], [Expr::Closure { base, .. }]) if *dest == source && *base == source))
      && (AnalyzeFrameFrontier {
        reserved: key,
        end: self.end,
      })
      .analyze((lift, &[self.pc + 1]))
        == Some(key + 1)
  }
}

impl Analyze<(&Lift<'_>, usize, usize)> for AnalyzeArithmeticCallBinding {
  type Facts = bool;

  fn analyze(&self, (lift, target, operand): (&Lift<'_>, usize, usize)) -> bool {
    let next = self.pc + 1;
    if lift.optimization != OptimizationLevel::Roundtrip
      || operand <= target
      || operand >= usize::from(lift.f.signature[3])
      || next >= self.end
    {
      return false;
    }
    let frame = !Registers::below(operand);
    if lift.live_at(next) & frame != Registers::EMPTY {
      return false;
    }
    for producer in (self.start.max(self.pc.saturating_sub(16))..self.pc).rev() {
      let Ok(instruction) = lift.graph.lift(producer) else {
        return false;
      };
      if matches!(instruction.operation, Operation::Call { callee, results: Arity::Fixed(1), .. }
        if callee == operand)
      {
        // The arithmetic reads the result for the last time. A new call
        // frame above that slot shows that the binding is still active.
        return (AnalyzeFrameFrontier {
          reserved: operand,
          end: self.end,
        })
        .analyze((lift, &[next]))
          == Some(operand + 1)
          && !lift.enters_span_after_start(producer, next);
      }
      if instruction.exit != Exit::Next
        || !matches!(instruction.operation, Operation::Load { destination, .. } if destination > operand)
        || lift
          .graph
          .at(producer)
          .is_none_or(|step| step.flow.reads.contains(operand))
      {
        break;
      }
    }
    false
  }
}

pub(super) struct AnalyzeFieldReceiver {
  pub pc: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize, usize)> for AnalyzeFieldReceiver {
  type Facts = bool;

  fn analyze(&self, (lift, target, receiver): (&Lift<'_>, usize, usize)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip || target >= receiver {
      return false;
    }
    let next = self.pc + 1;
    let Some(previous) = self
      .pc
      .checked_sub(1)
      .and_then(|pc| lift.graph.lift(pc).ok())
    else {
      return false;
    };
    if !matches!(previous.operation, Operation::Call { callee, results: Arity::Fixed(1), .. }
      if callee == receiver)
      || next >= self.end
      || lift.live_at(next).contains(receiver)
    {
      return false;
    }
    let base = receiver + 1;
    let frontier = AnalyzeFrameFrontier {
      reserved: receiver,
      end: self.end,
    };
    if frontier.analyze((lift, &[next])) == Some(base) {
      return true;
    }
    let Ok(test) = lift.graph.lift(next) else {
      return false;
    };
    let Some((taken, skipped)) = test.exit.branch() else {
      return false;
    };
    if !matches!(test.operation, Operation::Test(_))
      || !lift
        .graph
        .at(next)
        .is_some_and(|instruction| instruction.flow.reads.contains(target))
    {
      return false;
    }
    // A guard can leave the local reserved within the arm even if the
    // alternate path releases it. Keep the field receiver through the test.
    let Some(join) = lift
      .graph
      .lift(taken)
      .ok()
      .and_then(|jump| jump.exit.jump())
    else {
      return false;
    };
    skipped < join
      && (AnalyzeFrameFrontier {
        end: self.end.min(join),
        ..frontier
      })
      .analyze((lift, &[skipped]))
        == Some(base)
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
    let iterator =
      (AnalyzeNumericIteratorFrame { end: self.end }).analyze((lift, join)) == Some(next);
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
        let retained = Expr::RetainedInitializer(Box::new(values.pop().unwrap()));
        Stmt::Set(targets, vec![retained])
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
        value: RegisterValue::Upvalue(_),
      } => {
        return if (AnalyzeDeadInitializerFrame { end }).analyze((self, *instruction, destination))
          || (AnalyzeGuardedScalarFrame { end }).analyze((self, *instruction, destination))
        {
          InitializerLayout::RetainValue
        } else {
          InitializerLayout::Ordinary
        };
      }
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
      if self.scalar_initializer_reserves_slot(*instruction, end, base)
        || (AnalyzeGuardedScalarFrame { end }).analyze((self, *instruction, base))
        || (AnalyzeReassignedInitializerFrame { end }).analyze((self, *instruction, base))
        || nil_end.is_none()
          && (AnalyzeDeadInitializerFrame { end }).analyze((self, *instruction, base))
      {
        return InitializerLayout::RetainValue;
      }
    }
    if nil_end.is_some_and(|last| self.nil_initializer_reserves_slots(pc, end, base, last)) {
      return InitializerLayout::RetainValue;
    }
    InitializerLayout::Ordinary
  }

  fn scalar_initializer_reserves_slot(
    &self,
    initializer: BlockInstruction<'_>,
    end: usize,
    register: usize,
  ) -> bool {
    let pc = initializer.pc;
    self.guard_reserves_literal_slot(pc, end, register)
      || (AnalyzeConditionOperandFrame { end }).analyze((self, initializer, register))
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
    let next = pc + 1;
    let slots = range(base, last + 1);
    // An unread clear can still reserve the slots for later assignments.
    // A nil operand passed to an expression would be live at this point.
    let reserves_frame = next < end
      && self.live_at(next) & slots == Registers::EMPTY
      && (AnalyzeFrameFrontier {
        reserved: last,
        end,
      })
      .analyze((self, &[next]))
        == Some(last + 1);
    reserves_frame
      || (AnalyzeNilStatementFrame { end }).analyze((self, pc, base..last + 1))
      || base < last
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
    if closes == Registers::EMPTY {
      return None;
    }
    let mut kind = CloseKind::Scope(Registers::EMPTY);
    if let Some((30, _, results, ..)) = self.ins(next) {
      if self.optimization != OptimizationLevel::Roundtrip || next != end {
        return None;
      }
      // The covering return also closes upvalues, but this CLOSE ends an
      // arm whose slot boundaries still matter to declaration recovery.
      let single_binding = closes == slot(base)
        && (results == 1
          && next + 1 == self.f.code.len()
          && body.first().and_then(Stmt::local_initializer) == Some(closes)
          || self.live_subset(next, closes) == Registers::EMPTY
            && body
              .iter()
              .any(|stmt| stmt.table_destination() == Some(base)));
      if !single_binding {
        // Consecutive closes at function exit have their own ordered
        // declaration recovery, with the inner close already available.
        let consecutive_closes =
          next + 1 == self.f.code.len() && super::prototype::ends_with_nested_closes(self);
        if consecutive_closes || self.captured_at(pc) & closes == Registers::EMPTY {
          return None;
        }
        kind = CloseKind::ReturnJoin;
      }
    }
    Some(Stmt::Close {
      slots: closes,
      pc,
      base,
      live_after: self.live_at(next),
      kind,
    })
  }
}

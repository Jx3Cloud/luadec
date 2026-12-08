//! Preserve bindings whose register slots affect subsequent allocations.
mod arithmetic;

use super::constructors::remaining_record_fields;
use super::frames::{
  AnalyzeConditionOperandFrame, AnalyzeDeadInitializerFrame, AnalyzeFrameFrontier,
  AnalyzeGuardedScalarFrame, AnalyzeNilStatementFrame, AnalyzeNumericIteratorFrame,
  AnalyzeReassignedInitializerFrame, AnalyzeReusedOperandFrame,
};
use super::lowering::RegionBounds;
use super::origins::StatementOrigins;
use super::results::AnalyzeRegisterResult;
use super::{CloseKind, Expr, Lift, LocalScopeEnd, Stmt, UnaryOp};
use crate::bytecode::{
  Arity, BlockInstruction, Exit, Operand, Operation, RegisterValue, Store, Test,
};
use crate::pass::{Analyze, Transform};
use crate::registers::{range, slot, Registers};
use crate::source::OptimizationLevel;
use crate::structure::{AnalyzeValueRegion, IteratorRegion, LoopRegion};
pub(super) use arithmetic::AnalyzeArithmeticOperandBinding;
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
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let reads = lift.graph.at(self.pc)?.flow.reads;
    let stored = reads.iter().last()?;
    let source = match prefix.last()? {
      Stmt::If(_, yes, no) => {
        let (source, _) = AnalyzeRegisterResult.analyze(yes.as_slice())?;
        let (other, _) = AnalyzeRegisterResult.analyze(no.as_slice())?;
        // A later rewrite can fold both paths into one expression. Keep
        // the store's register binding visible through that rewrite.
        (source == other).then_some(source)?
      }
      statement => AnalyzeRegisterResult
        .analyze(statement)
        .and_then(|(source, value)| {
          matches!(
            value,
            Expr::Call(..)
              | Expr::Method(..)
              | Expr::Closure { .. }
              | Expr::Binary(..)
              | Expr::Field(..)
              | Expr::Global(_)
              | Expr::Up(_)
              | Expr::Unary(..)
          )
          .then_some(source)
        })
        // The last statement can fill a field of the stored constructor.
        .or_else(|| (remaining_record_fields(prefix, stored) == Some(0)).then_some(stored))?,
    };
    if source != stored {
      return None;
    }
    // Concatenation can write directly into an existing local below its
    // operands. Inlining the store would put the result in the operand frame.
    if self.pc.checked_sub(1).is_some_and(|previous| {
      matches!(lift.graph.lift(previous), Ok(BlockInstruction {
        operation: Operation::Load { destination, value: RegisterValue::Concat { first, .. } }, ..
      }) if destination == source && destination < first)
        && !lift.has_external_entry(previous, self.pc + 1)
    }) {
      return Some(source);
    }
    // The store is the local's last bytecode read. A subsequent operand
    // frame above it is evidence that the source slot remains allocated.
    if self.pc + 1 >= self.end || lift.live_at(self.pc + 1).contains(source) {
      return None;
    }
    let frontier = AnalyzeFrameFrontier {
      reserved: source,
      end: self.end,
    };
    let next = self.pc + 1;
    (frontier
      .analyze((lift, &[next]))
      .or_else(|| self.stored_choice_base(lift, next))
      == Some(source + 1))
    .then_some(source)
  }
}

impl AnalyzeStoredBinding {
  fn stored_choice_base(&self, lift: &Lift<'_>, start: usize) -> Option<usize> {
    let copy = lift.test_set_for_lift(start)?.copy;
    let base = copy.destination;
    if copy.source >= base {
      return None;
    }
    let choice =
      AnalyzeValueRegion::new(&lift.graph, lift.blocks.as_ref()).analyze(start..self.end)?;
    let fallback = lift.graph.lift(choice.fallback.start).ok()?;
    // The fallback prepares its receiver in the result slot before the
    // field read. That slot must be free when the choice begins.
    if choice.result != base
      || !matches!(fallback.operation, Operation::Load {
        destination, value: RegisterValue::Upvalue(_) | RegisterValue::Global(_),
      } if destination == base)
      || !matches!(lift.graph.lift(fallback.end).ok()?.operation, Operation::Load {
        destination, value: RegisterValue::Field { table, .. },
      } if destination == base && table == base)
    {
      return None;
    }
    let store = lift.graph.lift(choice.continuation).ok()?;
    let consumed = match store.operation {
      Operation::Store(Store::Upvalue { source, .. } | Store::Global { source, .. }) => {
        source == base
      }
      Operation::Store(Store::Field {
        table,
        key,
        value: Operand::Register(source),
      }) => source == base && table < base && (key.encoded() < base || key.constant().is_some()),
      _ => false,
    };
    (consumed && !lift.has_external_entry(start, store.end)).then_some(base)
  }

  pub(super) fn retains_receiver(&self, lift: &Lift<'_>, prefix: &[Stmt], receiver: usize) -> bool {
    if lift.optimization != OptimizationLevel::Roundtrip
      || self.pc + 1 >= self.end
      || lift.live_at(self.pc + 1).contains(receiver)
    {
      return false;
    }
    // A field's RHS may use slots above a held receiver. The frame
    // after the store shows whether the receiver still occupies its slot.
    let initialized = prefix
      .iter()
      .rev()
      .map_while(|stmt| AnalyzeRegisterResult.analyze(stmt))
      .find(|&(slot, _)| slot <= receiver)
      .is_some_and(|(slot, value)| {
        slot == receiver
          && (matches!(value, Expr::Call(.., base) | Expr::Method(.., base) if *base == receiver)
            || matches!(value, Expr::Field(..))
              && value.reads() & !Registers::below(receiver) == Registers::EMPTY)
      });
    (initialized || self.initializes_record_above_receiver(lift, receiver))
      && (AnalyzeFrameFrontier {
        reserved: receiver,
        end: self.end,
      })
      .analyze((lift, &[self.pc + 1]))
        == Some(receiver + 1)
  }

  fn initializes_record_above_receiver(&self, lift: &Lift<'_>, receiver: usize) -> bool {
    let record = receiver + 1;
    if !matches!(lift.ins(self.pc), Some((9, table, _, value, _)) if table == receiver && value == record)
    {
      return false;
    }
    // The record stores can separate the receiver lookup from the
    // assignment that consumes the finished constructor.
    let first_field = (self.pc.saturating_sub(super::guards::MAX_GUARD_SETUP)..self.pc)
      .rev()
      .take_while(|&at| matches!(lift.ins(at), Some((9, table, ..)) if table == record))
      .last();
    let Some(start) = first_field.and_then(|at| at.checked_sub(2)) else {
      return false;
    };
    matches!(lift.ins(start), Some((6, destination, ..)) if destination == receiver)
      && matches!(lift.ins(start + 1), Some((10, table, ..)) if table == record)
      && !lift.has_external_entry(start, self.pc + 1)
  }
}

pub(super) struct AnalyzeStoredChoiceScope {
  pub next: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, &[Stmt], &StatementOrigins, &Stmt)> for AnalyzeStoredChoiceScope {
  type Facts = Option<(usize, Registers)>;

  fn analyze(
    &self,
    (lift, prefix, origins, store): (&Lift<'_>, &[Stmt], &StatementOrigins, &Stmt),
  ) -> Self::Facts {
    let (Stmt::Set(_, stored), Some((Stmt::Set(to, from), leading))) = (store, prefix.split_last())
    else {
      return None;
    };
    let ([Expr::RetainedLocal(base)], [Expr::Reg(result)], [Expr::Binary("and" | "or", ..)]) =
      (stored.as_slice(), to.as_slice(), from.as_slice())
    else {
      return None;
    };
    if base != result
      || !(AnalyzeReusedOperandFrame {
        base: *base,
        end: self.end,
      })
      .analyze((lift, self.next))
    {
      return None;
    }
    let frame = !Registers::below(*base);
    // Include the setup of an in-place test before closing the choice's
    // scope. Its first write has no incoming value in the reused frame.
    for start in (0..=leading.len()).rev() {
      let origin = origins.operand_at(start)?.instruction;
      if lift.live_at(origin) & frame == Registers::EMPTY {
        let fresh = !prefix[..start]
          .iter()
          .any(|stmt| stmt.free_registers().contains(*base));
        return (fresh && !lift.has_external_entry(origin, self.next))
          .then_some((start, slot(*base)));
      }
      let Stmt::Set(targets, _) = leading.get(start.checked_sub(1)?)? else {
        return None;
      };
      if !matches!(targets.as_slice(), [Expr::Reg(register)] if *register >= *base) {
        return None;
      }
    }
    None
  }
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

pub(super) struct AnalyzeFieldReceiver {
  pub start: usize,
  pub pc: usize,
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize, usize)> for AnalyzeFieldReceiver {
  type Facts = bool;

  fn analyze(&self, (lift, target, receiver): (&Lift<'_>, usize, usize)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip
      || target >= receiver
      || self.pc <= self.start
    {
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
    let initialized = match previous.operation {
      Operation::Call {
        callee,
        results: Arity::Fixed(1),
        ..
      } => callee == receiver,
      Operation::Store(Store::Field { table, .. }) if table == receiver => {
        // The last record write can be followed by a lookup that uses
        // the completed table as a local through the next operand frame.
        (self.start.max(self.pc.saturating_sub(64))..previous.pc)
          .rev()
          .find(|&pc| lift.graph.value_destination(pc) == Some(receiver))
          .is_some_and(|pc| {
            matches!(lift.ins(pc), Some((10, ..))) && !lift.has_external_entry(pc, self.pc)
          })
      }
      _ => false,
    };
    if !initialized || next >= self.end || lift.live_at(next).contains(receiver) {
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
  pub(super) fn call_key_reserves_slot(&self, pc: usize, end: usize, key: usize) -> bool {
    // A call result used as an index remains a local when the next
    // operand frame starts above its slot, even after intervening stores.
    self.optimization == OptimizationLevel::Roundtrip
      && pc + 1 < end
      && pc.checked_sub(1).is_some_and(|previous| {
        matches!(self.ins(previous), Some((28, callee, _, 2, _)) if callee == key)
          && !self.has_external_entry(previous, pc + 1)
      })
      && (AnalyzeFrameFrontier { reserved: key, end }).analyze((self, &[pc + 1])) == Some(key + 1)
  }

  pub(super) fn preserve_initializer_layout(
    &self,
    instruction: &BlockInstruction<'_>,
    bounds: &RegionBounds,
    iterator_local: bool,
    statement: Stmt,
  ) -> Stmt {
    if self.optimization != OptimizationLevel::Roundtrip {
      return statement;
    }
    let layout = if iterator_local {
      InitializerLayout::RetainValue
    } else {
      self.initializer_layout(instruction, bounds)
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
    bounds: &RegionBounds,
  ) -> InitializerLayout {
    let end = bounds.end;
    let (base, scalar, nil_end) = match instruction.operation {
      Operation::Load {
        destination,
        value: RegisterValue::Upvalue(_),
      }
      | Operation::NewTable {
        target: destination,
        record_capacity: 0,
      } => {
        return if (AnalyzeDeadInitializerFrame { end }).analyze((self, *instruction, destination))
          || (AnalyzeGuardedScalarFrame { bounds }).analyze((self, *instruction, destination))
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
        || (AnalyzeGuardedScalarFrame { bounds }).analyze((self, *instruction, base))
        || (AnalyzeReassignedInitializerFrame { end }).analyze((self, *instruction, base))
        || nil_end.is_none()
          && (AnalyzeDeadInitializerFrame { end }).analyze((self, *instruction, base))
      {
        return InitializerLayout::RetainValue;
      }
    }
    if nil_end.is_some_and(|last| {
      self.nil_initializer_reserves_slots(pc, end, base, last)
        || base == last
          && (self.nil_before_comparison_update(pc, end, base)
            || self.nil_before_method_loop(pc, end, base))
    }) {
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
      || self.literal_before_result_copy(pc, end, register)
      || self.literal_before_copy_and_guard(pc, end, register)
      || self.guarded_arithmetic_reads_initializer(pc, end, register)
      || self.arithmetic_reassigns_below_literal(pc, end, register)
  }

  fn nil_before_comparison_update(&self, pc: usize, end: usize, base: usize) -> bool {
    let (Some(result), Some(producer)) = (base.checked_sub(1), pc.checked_sub(1)) else {
      return false;
    };
    let join = pc + 4;
    // The clear opens a local above the result that the comparison
    // uses to update an older binding.
    join <= end
      && matches!(self.ins(producer), Some((12..=17, dst, ..)) if dst == result)
      && matches!(self.ins(pc + 1), Some((23..=25, _, left, right, _))
        if (left == result && right < result) || (right == result && left < result))
      && self.plain_jump_target(pc + 2) == Some(join)
      && matches!(self.ins(pc + 3), Some((0, dst, source, ..))
        if dst < result && source == result)
      && !self.has_external_entry(producer, join)
  }

  fn nil_before_method_loop(&self, pc: usize, end: usize, base: usize) -> bool {
    let head = pc + 1;
    let Some(join) = self.plain_jump_target(head + 1) else {
      return false;
    };
    let first = head + 2;
    let scratch = base + 1;
    if join <= first
      || join > end
      || !matches!(self.ins(head), Some((26, tested, _, 0, _)) if tested + 1 == base)
      || self.unconditional_back_edge(join - 1) != Some(head)
      || !matches!(self.ins(first), Some((11, callee, receiver, ..))
        if callee == scratch && receiver + 1 == base)
    {
      return false;
    }
    let call = (first + 1..join.min(first + 16)).find(|&at| {
      self
        .graph
        .value_destination(at)
        .is_none_or(|destination| destination < scratch + 2)
    });
    // The loop updates the nil binding from a method result evaluated
    // above it. Keep the declaration outside the loop's test and body.
    call.is_some_and(|call| {
      matches!(self.ins(call), Some((28, callee, _, 2, _)) if callee == scratch)
        && matches!(self.ins(call + 1), Some((0, dst, value, ..))
          if dst == base && value == scratch)
        && !self.has_external_entry(head, call + 2)
    })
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
      || base < last && self.nil_group_before_field_update(next, end, base, last)
      || base < last && self.nil_group_before_indexed_branches(next, end, base, last)
      || (AnalyzeNilStatementFrame { end }).analyze((self, pc, base..last + 1))
      || base < last
        && (self.call_reassigns_nil_group(pc, end, base, last)
          || self.field_store_reuses_slot_above_nil_group(pc, end, base, last))
      || self.closures_reserve_nil_group(pc, end, base, last)
  }

  fn nil_group_before_field_update(
    &self,
    update: usize,
    end: usize,
    base: usize,
    last: usize,
  ) -> bool {
    let direct_field = |at| {
      matches!(self.ins(at), Some((6, into, table, key, _))
        if into == base && table < base && (key < base || key >= 256))
    };
    // A lower local can be updated while the nil group is already open.
    // The guard's arms initialize those slots directly or from a fallback.
    matches!(self.ins(update), Some((6, into, table, key, _))
      if into < base && table < base && (key < base || key >= 256))
      && matches!(self.ins(update + 1), Some((26, tested, ..)) if tested < base)
      && direct_field(update + 3)
      && self.plain_jump_target(update + 2).is_some_and(|other| {
        other < end
          && other > update + 3
          && (direct_field(other)
            || (matches!(self.ins(other), Some((26, tested, _, 0, _)) if tested < base)
              && matches!(self.ins(other + 2), Some((6, into, table, key, _))
                if into == last + 1 && table < base && (key < base || key >= 256))
              && self.test_set_for_lift(other + 3).is_some_and(|test| {
                test.copy.destination == last
                  && test.copy.source == last + 1
                  && test.jump_on_truthy() == Some(true)
              })))
      })
  }

  fn nil_group_before_indexed_branches(
    &self,
    mut at: usize,
    end: usize,
    base: usize,
    last: usize,
  ) -> bool {
    let scratch = last + 1;
    let field_chain = |start, destination, limit| {
      if !matches!(self.ins(start), Some((4, into, ..)) if into == scratch) {
        return None;
      }
      let reads_field = |pc, out| {
        matches!(self.ins(pc), Some((6, into, table, key, _))
          if into == out && table == scratch && (key < base || key >= 256))
      };
      let finish = (start + 1..limit).find(|&pc| !reads_field(pc, scratch))?;
      (finish > start + 1 && reads_field(finish, destination)).then_some(finish + 1)
    };
    // One field chain updates the first local. Subsequent comparison
    // guards can skip updates to the remaining locals, leaving them nil.
    let Some(next) = field_chain(at, base, end) else {
      return false;
    };
    at = next;
    for destination in base + 1..=last {
      let Some(skip) = self.plain_jump_target(at + 1) else {
        return false;
      };
      if skip > end
        || !matches!(self.ins(at), Some((23..=25, _, left, right, _))
          if (left < base && right >= 256) || (right < base && left >= 256))
        || field_chain(at + 2, destination, skip) != Some(skip)
        || self.has_external_entry(at + 2, skip)
      {
        return false;
      }
      at = skip;
    }
    true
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
      // A final lexical block can close several live captures before
      // the function's implicit return. Keep that scope boundary.
      let closes_final_block = results == 1
        && next + 1 == end
        && end == self.f.code.len()
        && closes.count() > 1
        && !super::prototype::ends_with_nested_closes(self)
        && self.captured_at(pc) & closes != Registers::EMPTY;
      if self.optimization != OptimizationLevel::Roundtrip || next != end && !closes_final_block {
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
      if !single_binding && !closes_final_block {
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

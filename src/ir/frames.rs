//! Find the first operand frame reached along forward control-flow paths.

mod branch;
mod initializers;
mod paths;
mod reuse;
mod stores;

use super::{lowering::RegionBounds, Lift};
use crate::bytecode::{Arity, BlockInstruction, Capture, Exit, Operation, RegisterValue, Store};
use crate::pass::Analyze;
use crate::registers::{range, Registers};
use crate::source::OptimizationLevel;
use crate::structure::{AnalyzeBranchRegion, BranchElse, BranchRegion, IteratorKind, LoopRegion};
use branch::AnalyzeNilBranchFrame;
pub(super) use initializers::{
  AnalyzeAdjacentValueFrames, AnalyzeConditionOperandFrame, AnalyzeReassignedInitializerFrame,
};
use paths::{AnalyzeOperandFramePaths, FramePathStep};
pub(super) use reuse::AnalyzeReusedOperandFrame;
use std::ops::Range;
pub(super) use stores::{staged_store, AnalyzeStoreRun};

pub(super) struct AnalyzeFrameFrontier {
  pub reserved: usize,
  pub end: usize,
}

pub(super) struct AnalyzeInitializerFrame {
  pub end: usize,
}

pub(super) struct AnalyzeNumericIteratorFrame {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeNumericIteratorFrame {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> Self::Facts {
    // The initial value, limit, and step occupy three consecutive slots.
    let prepare = start + 3;
    if prepare >= self.end {
      return None;
    }
    let Operation::ForPrepare(base) = lift.graph.lift(prepare).ok()?.operation else {
      return None;
    };
    (0..3)
      .all(|offset| lift.graph.value_destination(start + offset) == Some(base + offset))
      .then_some(base)
  }
}

pub(super) struct AnalyzeNilStatementFrame {
  pub end: usize,
}

impl Analyze<(&Lift<'_>, usize, Range<usize>)> for AnalyzeNilStatementFrame {
  type Facts = bool;

  fn analyze(&self, (lift, clear, slots): (&Lift<'_>, usize, Range<usize>)) -> bool {
    let base = slots.end;
    let cleared = range(slots.start, base);
    if slots.len() < 2 || lift.captured_at(clear) & cleared != Registers::EMPTY {
      return false;
    }
    let Ok(frame) = lift.graph.lift(clear + 1) else {
      return false;
    };
    // The next statement starts above the entire declaration. Its
    // allocation still needs the slots whose nil values are unused.
    let following = match frame.operation {
      Operation::Closure {
        target, bindings, ..
      } if target == base => {
        let captures_local = bindings.iter().any(
          |binding| matches!(binding, Ok(Capture::Local(register)) if slots.contains(&register)),
        );
        let store = lift.graph.lift(frame.end).ok().filter(|store| {
          matches!(store.operation, Operation::Store(Store::Global { source, .. } | Store::Upvalue { source, .. }) if source == base)
        });
        store.filter(|_| captures_local).map(|store| store.end)
      }
      Operation::Method { destination, .. } if destination == base => {
        discarded_call_end(lift, frame.end, self.end, base, 1)
          .or_else(|| method_statement_after_results(lift, frame.pc, self.end, base))
          .or_else(|| nil_frame_before_iterator_limit(lift, frame.end, self.end, base))
      }
      Operation::Load { destination, .. }
        if destination == base
          && lift
            .graph
            .at(frame.pc)
            .is_some_and(|instruction| instruction.flow.reads & cleared == Registers::EMPTY) =>
      {
        discarded_call_end(lift, frame.end, self.end, base, 0)
          .or_else(|| nil_frame_before_field_pair(lift, frame.pc, slots.start, base))
      }
      _ => None,
    }
    .or_else(|| {
      (AnalyzeNilBranchFrame { end: self.end }).analyze((lift, frame, slots))
    });
    following.is_some_and(|next| next <= self.end && !lift.has_external_entry(clear, next))
  }
}

fn nil_frame_before_iterator_limit(
  lift: &Lift<'_>,
  call: usize,
  end: usize,
  base: usize,
) -> Option<usize> {
  let controls = base + 1;
  // A method computes a local limit before the numeric loop opens its controls.
  (matches!(lift.ins(call), Some((28, into, 2, 2, _)) if into == base)
    && matches!(lift.ins(call + 1), Some((1, into, ..)) if into == controls)
    && matches!(lift.ins(call + 2), Some((0, into, value, ..))
      if into == controls + 1 && value == base)
    && matches!(lift.ins(call + 3), Some((1, into, ..)) if into == controls + 2)
    && (AnalyzeNumericIteratorFrame { end }).analyze((lift, call + 1)) == Some(controls))
  .then_some(call + 5)
}

fn nil_frame_before_field_pair(
  lift: &Lift<'_>,
  start: usize,
  first: usize,
  scratch: usize,
) -> Option<usize> {
  let (6, into, table, key, _) = lift.ins(start)? else {
    return None;
  };
  // The first lookup is saved above the declared locals while the
  // second lookup writes its destination directly.
  (into == scratch
    && table < first
    && (key < first || key >= 256)
    && matches!(lift.ins(start + 1), Some((6, target, receiver, key, _))
      if target == first + 1 && receiver == table && (key < first || key >= 256))
    && matches!(lift.ins(start + 2), Some((0, target, source, ..))
      if target == first && source == scratch)
    && matches!(lift.ins(start + 3), Some((26, tested, ..)) if tested == first)
    && lift.plain_jump_target(start + 4).is_some())
  .then_some(start + 5)
}

fn method_statement_after_results(
  lift: &Lift<'_>,
  start: usize,
  end: usize,
  base: usize,
) -> Option<usize> {
  for step in lift.graph.lift_block(start..end.min(start + 64)) {
    let step = step.ok()?;
    if step.exit != Exit::Next {
      return None;
    }
    match step.operation {
      Operation::Call {
        callee,
        arguments,
        results: Arity::Fixed(0),
      } if callee >= base && matches!(arguments.count, Arity::Fixed(_)) => {
        // A following method starts its own frame. A pending parallel
        // assignment with surplus call arguments would need its stores first.
        let next = lift.graph.lift(step.end).ok()?;
        return matches!(next.operation, Operation::Method { destination, .. } if destination >= base)
          .then_some(step.end);
      }
      Operation::Load { destination, .. } | Operation::Method { destination, .. }
        if destination >= base => {}
      Operation::Call {
        callee,
        arguments,
        results: Arity::Fixed(1),
      } if callee >= base && matches!(arguments.count, Arity::Fixed(_)) => {}
      _ => return None,
    }
  }
  None
}

fn discarded_call_end(
  lift: &Lift<'_>,
  start: usize,
  end: usize,
  base: usize,
  receiver_slots: usize,
) -> Option<usize> {
  let mut top = base + 1 + receiver_slots;
  let mut pc = start;
  while pc < end.min(start + 32) {
    let instruction = lift.graph.lift(pc).ok()?;
    match (instruction.operation, instruction.exit) {
      (Operation::Load { destination, .. }, Exit::Next) if destination == top => top += 1,
      (Operation::Clear { first, last }, Exit::Next) if first == top && last >= first => {
        top = last + 1;
      }
      (
        Operation::Call {
          callee,
          arguments,
          results: Arity::Fixed(0),
        },
        Exit::Next,
      ) if callee == base && arguments.count == Arity::Fixed(top - base - 1) => {
        return Some(instruction.end);
      }
      _ => return None,
    }
    pc = instruction.end;
  }
  None
}

pub(super) struct AnalyzeGuardedScalarFrame<'a> {
  pub bounds: &'a RegionBounds,
}

pub(super) struct AnalyzeDeadInitializerFrame {
  pub end: usize,
}

pub(super) struct AnalyzeEntryGuardFrame;

pub(super) struct AnalyzeEntryBranchFrame;

impl Analyze<(&Lift<'_>, usize)> for AnalyzeEntryBranchFrame {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, guard): (&Lift<'_>, usize)) -> Self::Facts {
    let register = usize::from(lift.f.signature[1]);
    let parameters = Registers::below(register);
    let test = lift.graph.lift(guard).ok()?;
    if !matches!(test.operation, Operation::Test(_))
      || lift.graph.at(guard)?.flow.reads & !parameters != Registers::EMPTY
    {
      return None;
    }
    let end = lift.f.code.len();
    let BranchRegion {
      then_arm,
      else_arm: Some(BranchElse::Lexical(otherwise)),
      continuation,
      ..
    } = (AnalyzeBranchRegion {
      graph: lift.blocks.as_ref()?,
      end,
      loop_exit: None,
      allow_shared: false,
    })
    .analyze((guard..=guard, |target| target))?
    else {
      return None;
    };
    let direct = lift.graph.lift(then_arm.start).ok()?;
    if direct.end != then_arm.end
      || !matches!(direct.operation, Operation::Load { destination, value: RegisterValue::Field { .. } }
        if destination == register)
      || lift.graph.at(direct.pc)?.flow.reads & !parameters != Registers::EMPTY
    {
      return None;
    }
    // One arm can assign the field into the local directly. The other
    // computes a value above it and moves that value into the same slot.
    // The next expression still allocates above the local at the join.
    let top = register + 1;
    let copy = lift.graph.lift(otherwise.end.checked_sub(1)?).ok()?;
    (otherwise.contains(&copy.pc)
      && matches!(copy.operation, Operation::Load { destination, value: RegisterValue::Copy(source) }
        if destination == register && source == top)
      && lift.prepared_value_base(otherwise.start, otherwise.end) == Some(top)
      && lift.prepared_value_base(continuation, end) == Some(top)
      && !lift.has_external_entry(guard, continuation + 1))
    .then_some(top)
  }
}

impl Analyze<(&Lift<'_>, BlockInstruction<'_>, usize)> for AnalyzeDeadInitializerFrame {
  type Facts = bool;

  fn analyze(&self, (lift, initializer, slot): (&Lift<'_>, BlockInstruction<'_>, usize)) -> bool {
    // An overwritten value can still have occupied its own slot while
    // the next operand frame was being prepared.
    let next = initializer.end;
    if initializer.exit != Exit::Next
      || (lift.live_at(next) | lift.captured_at(initializer.pc)).contains(slot)
    {
      return false;
    }
    let base = (AnalyzeFrameFrontier {
      reserved: slot,
      end: self.end,
    })
    .analyze((lift, &[next]))
    .or_else(|| lift.closure_frame_base(next, self.end));
    if base == Some(slot + 1) {
      return true;
    }
    if matches!(
      initializer.operation,
      Operation::NewTable {
        record_capacity: 0,
        ..
      }
    ) {
      // An unused table can reserve the slot below a group of nil locals.
      // A later read of a cleared slot establishes the group's lifetime.
      if let Ok(clear) = lift.graph.lift(next) {
        if matches!(clear.operation, Operation::Clear { first, last }
          if first == slot + 1 && lift.live_at(clear.end) & range(first, last + 1) != Registers::EMPTY)
        {
          return !lift.has_external_entry(initializer.pc, clear.end);
        }
      }
    }
    // An unread flag update can leave several existing locals below
    // the next frame, or reach an adjacent nil declaration at the join.
    matches!(initializer.operation, Operation::Load { value: RegisterValue::Boolean(_), .. })
      && (base.is_some_and(|base| base > slot)
        || lift.graph.lift(next).is_ok_and(|instruction| {
          matches!(instruction.operation, Operation::Clear { first, .. } if first == slot + 1)
        }))
  }
}

impl Lift<'_> {
  pub(super) fn closure_frame_base(&self, pc: usize, end: usize) -> Option<usize> {
    let instruction = self.graph.lift(pc).ok()?;
    let Operation::Closure {
      target, bindings, ..
    } = instruction.operation
    else {
      return None;
    };
    // The closure can start a new frame when it only captures local
    // bindings below its destination.
    (instruction.end <= end
      && bindings.iter().all(|binding| match binding {
        Ok(Capture::Local(register)) => register < target,
        Ok(Capture::Up(_)) => true,
        Err(_) => false,
      }))
    .then_some(target)
  }
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeEntryGuardFrame {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, guard): (&Lift<'_>, usize)) -> Self::Facts {
    let parameters = usize::from(lift.f.signature[1]);
    let stack = usize::from(lift.f.signature[3]);
    if lift.f.signature[2] != 0
      || !matches!(lift.graph.lift(guard).ok()?.operation, Operation::Test(_))
    {
      return None;
    }
    // An entry guard can use parameters before the first register load.
    // Until a path allocates, the next frame still starts after the
    // locals whose nil initialization the compiler omitted at entry.
    first_frame(
      lift,
      &[guard],
      lift.f.code.len(),
      parameters,
      Some(GuardedPaths {
        writes_below: parameters,
        bounds: None,
      }),
    )
    .filter(|base| (parameters + 1..stack).contains(base))
  }
}

impl Analyze<(&Lift<'_>, BlockInstruction<'_>, usize)> for AnalyzeGuardedScalarFrame<'_> {
  type Facts = bool;

  fn analyze(
    &self,
    (lift, initializer, register): (&Lift<'_>, BlockInstruction<'_>, usize),
  ) -> bool {
    if (lift.live_at(initializer.end) | lift.captured_at(initializer.pc)).contains(register) {
      return false;
    }
    let mut top = register;
    let mut next = initializer.end;
    while next < self.bounds.end {
      let Ok(instruction) = lift.graph.lift(next) else {
        return false;
      };
      match (instruction.operation, instruction.exit) {
        (
          Operation::Load {
            destination,
            value:
              RegisterValue::Constant(_) | RegisterValue::Boolean(_) | RegisterValue::Upvalue(_),
          },
          Exit::Next,
        ) if destination == top + 1 => {
          top = destination;
          next = instruction.end;
        }
        (Operation::Test(_), Exit::Branch { .. }) => {
          if lift
            .graph
            .at(next)
            .is_none_or(|test| test.flow.reads & !Registers::below(register) != Registers::EMPTY)
          {
            return false;
          }
          // A direct guard can write to an existing local before it
          // allocates any temporaries. Follow those writes to find the
          // first frame above the whole initialized group.
          let base = top + 1;
          let guard = GuardedPaths {
            writes_below: base,
            bounds: Some(self.bounds),
          };
          return first_frame(lift, &[next], self.bounds.end, base, Some(guard)) == Some(base)
            && !lift.enters_span_after_start(initializer.pc, next);
        }
        _ => return false,
      }
    }
    false
  }
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeInitializerFrame {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let mut instruction = lift.graph.lift(start).ok()?;
    let (first, mut next, fixed) = fixed_initializer_slots(instruction)
      .map(|slots| (slots.start, slots.end, true))
      .or_else(|| match (instruction.operation, instruction.exit) {
        (
          Operation::Load {
            destination,
            value:
              RegisterValue::Global(_) | RegisterValue::Upvalue(_) | RegisterValue::Field { .. },
          },
          Exit::Next,
        ) => Some((destination, destination + 1, false)),
        _ => None,
      })?;
    while lift.prepared_value_base(instruction.end, self.end) != Some(next) {
      // Consecutive literals and nil declarations can occupy several slots
      // before the next call, as in the setup for a generic loop.
      if instruction.end >= self.end {
        return None;
      }
      instruction = lift.graph.lift(instruction.end).ok()?;
      let slots = fixed_initializer_slots(instruction)?;
      if slots.start != next {
        return None;
      }
      next = slots.end;
    }
    // The initializer remains live beyond the next call or test. Its
    // slot is already set aside when the later operand frame opens.
    let limit = self.end.min(instruction.end + 32);
    let mut pc = instruction.end;
    while pc < limit {
      let instruction = lift.graph.lift(pc).ok()?;
      let flow = lift.graph.at(pc)?.flow;
      match instruction.operation {
        Operation::Call {
          callee,
          arguments,
          results,
        } if callee == next => {
          if fixed && lift.live_at(instruction.end).contains(first) {
            return Some(first);
          }
          // A generic iterator can consume the initializer's final use.
          // Moving it to the argument slot proves it was already a local.
          if arguments.count != Arity::Fixed(1)
            || results != Arity::Fixed(3)
            || !matches!(lift.ins(pc.checked_sub(1)?),
              Some((0, dst, src, ..)) if dst == next + 1 && src == first)
          {
            return None;
          }
          let initializes_iterator =
            lift
              .loop_regions
              .get(&instruction.end)?
              .iter()
              .any(|region| {
                let LoopRegion::Iterator(iterator) = region else {
                  return false;
                };
                iterator.base == next
                  && matches!(iterator.kind, IteratorKind::Generic { .. })
                  && iterator.continuation <= self.end
              });
          return (initializes_iterator && !lift.has_external_entry(start, instruction.end + 1))
            .then_some(first);
        }
        Operation::Test(_) if fixed && flow.reads.contains(next) => {
          let (taken, skipped) = instruction.exit.branch()?;
          return (lift.live_at(taken) | lift.live_at(skipped))
            .contains(first)
            .then_some(first);
        }
        _ if lift
          .graph
          .value_destination(pc)
          .is_some_and(|dst| dst >= next) =>
        {
          pc = instruction.end;
        }
        _ => return None,
      }
    }
    None
  }
}

fn fixed_initializer_slots(instruction: BlockInstruction<'_>) -> Option<Range<usize>> {
  match (instruction.operation, instruction.exit) {
    (
      Operation::Load {
        destination,
        value: RegisterValue::Constant(_) | RegisterValue::Boolean(_),
      },
      Exit::Next,
    ) => Some(destination..destination + 1),
    (Operation::Clear { first, last }, Exit::Next) => Some(first..last + 1),
    _ => None,
  }
}

impl Analyze<(&Lift<'_>, &[usize])> for AnalyzeFrameFrontier {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, entries): (&Lift<'_>, &[usize])) -> Self::Facts {
    first_frame(lift, entries, self.end, self.reserved + 1, None)
  }
}

struct GuardedPaths<'a> {
  writes_below: usize,
  bounds: Option<&'a RegionBounds>,
}

fn first_frame(
  lift: &Lift<'_>,
  entries: &[usize],
  end: usize,
  minimum_base: usize,
  guard: Option<GuardedPaths<'_>>,
) -> Option<usize> {
  if lift.optimization != OptimizationLevel::Roundtrip {
    return None;
  }
  let writes_below = guard
    .as_ref()
    .map_or(minimum_base.saturating_sub(1), |guard| guard.writes_below);
  let higher = !Registers::below(minimum_base);
  let bases = AnalyzeOperandFramePaths.analyze((lift, entries, |pc| {
    if pc >= end {
      // Lowering already identifies the destinations that end this
      // region. Read liveness at the actual destination of a threaded
      // jump, which can skip over a sibling arm and its scratch writes.
      return guard
        .as_ref()
        .filter(|guard| {
          guard.bounds.map_or(pc, |bounds| bounds.target(pc)) == end
            && lift.graph.at(pc).is_some()
            && (lift.live_at(pc) | lift.captured_at(pc)) & higher == Registers::EMPTY
        })
        .map(|_| FramePathStep::Exit);
    }
    let instruction = lift.graph.lift(pc).ok()?;
    let flow = lift.graph.at(pc)?.flow;
    match (instruction.operation, instruction.exit) {
      (Operation::Return(values), _)
        if matches!(values.count, Arity::Fixed(0 | 1))
          && flow.reads & higher == Registers::EMPTY =>
      {
        Some(FramePathStep::Exit)
      }
      (Operation::Jump, Exit::Jump(target)) if target > pc => Some(FramePathStep::Follow),
      (Operation::Test(_), Exit::Branch { taken, .. })
        if flow.reads & higher == Registers::EMPTY
          && matches!(lift.graph.lift(taken).ok()?.operation, Operation::Jump) =>
      {
        Some(FramePathStep::Follow)
      }
      (Operation::Store(_), Exit::Next) if flow.reads & higher == Registers::EMPTY => {
        Some(FramePathStep::Follow)
      }
      (Operation::Load { destination, .. }, Exit::Next)
        if destination < writes_below && flow.reads & higher == Registers::EMPTY =>
      {
        Some(FramePathStep::Follow)
      }
      _ => {
        let base = lift
          .prepared_value_base(pc, end)
          .or_else(|| lift.assignment_reuse_base(pc, end, false))
          .or_else(|| AnalyzeDirectAssignmentFrame { end }.analyze((lift, pc)))
          .or_else(|| AnalyzeCallAboveLiveInitializer { end }.analyze((lift, pc)))
          .or_else(|| AnalyzeAdjacentValueFrames { end }.analyze((lift, pc)))
          .or_else(|| {
            // A branch entered with no live higher operands can begin
            // with a plain value load, before a call or an indexed store.
            let (Operation::Load { destination, .. }, Exit::Next) =
              (instruction.operation, instruction.exit)
            else {
              return None;
            };
            (guard.is_some() && lift.live_at(pc) & higher == Registers::EMPTY)
              .then_some(destination)
          })?;
        (base >= minimum_base).then_some(FramePathStep::Allocate(base))
      }
    }
  }))?;
  bases.iter().next()
}

struct AnalyzeDirectAssignmentFrame {
  end: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeDirectAssignmentFrame {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> Self::Facts {
    let Operation::Load {
      destination: base, ..
    } = lift.graph.lift(start).ok()?.operation
    else {
      return None;
    };
    let frame = !Registers::below(base);
    if (lift.live_at(start) | lift.captured_at(start)) & frame != Registers::EMPTY {
      return None;
    }
    let mut prepared = Registers::below(base);
    let mut pc = start;
    while pc < self.end.min(start + super::guards::MAX_GUARD_SETUP) {
      let instruction = lift.graph.lift(pc).ok()?;
      let Operation::Load { destination, value } = instruction.operation else {
        return None;
      };
      let reads = lift.graph.at(pc)?.flow.reads;
      if instruction.exit != Exit::Next || reads & !prepared != Registers::EMPTY {
        return None;
      }
      if destination < base {
        // The expression uses temporary operands above the active locals
        // and writes its result directly to one of those locals.
        return (matches!(
          value,
          RegisterValue::Arithmetic { .. }
            | RegisterValue::Field { .. }
            | RegisterValue::Unary { .. }
            | RegisterValue::Concat { .. }
        ) && reads.contains(base)
          && lift.live_at(instruction.end) & frame == Registers::EMPTY
          && !lift.has_external_entry(start, instruction.end))
        .then_some(base);
      }
      prepared |= crate::registers::slot(destination);
      pc = instruction.end;
    }
    None
  }
}

struct AnalyzeCallAboveLiveInitializer {
  end: usize,
}

impl Analyze<(&Lift<'_>, usize)> for AnalyzeCallAboveLiveInitializer {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, start): (&Lift<'_>, usize)) -> Self::Facts {
    let instruction = lift.graph.lift(start).ok()?;
    let Operation::Load {
      destination: local, ..
    } = instruction.operation
    else {
      return None;
    };
    if instruction.exit != Exit::Next
      || lift.live_at(start) & !Registers::below(local) != Registers::EMPTY
    {
      return None;
    }
    let callee_slot = local + 1;
    let mut pc = instruction.end;
    let mut loads_callee = false;
    while pc < self.end.min(start + super::guards::MAX_GUARD_SETUP) {
      let instruction = lift.graph.lift(pc).ok()?;
      let flow = lift.graph.at(pc)?.flow;
      // A field lookup can finish initializing the lower slot before
      // the next call starts to prepare its own operands.
      let extends_field = !loads_callee
        && matches!(instruction.operation,
          Operation::Load { destination, value: RegisterValue::Field { table, key } }
            if destination == local && table == local
              && (key.encoded() < local || key.constant().is_some()));
      if instruction.exit != Exit::Next || flow.reads.contains(local) && !extends_field {
        return None;
      }
      match instruction.operation {
        _ if extends_field => {}
        Operation::Method { destination, .. } if destination == callee_slot => loads_callee = true,
        Operation::Load { destination, .. } if destination >= callee_slot => {
          loads_callee |= destination == callee_slot;
        }
        Operation::Call { callee, .. } if callee == callee_slot && loads_callee => {
          // The lower value is neither a call operand nor overwritten by
          // the call. Its later read proves it occupies an enclosing slot.
          return (lift.live_at(instruction.end).contains(local)
            && !lift.enters_span_after_start(start, instruction.end))
          .then_some(local);
        }
        _ => return None,
      }
      pc = instruction.end;
    }
    None
  }
}

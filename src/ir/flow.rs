//! Register capture and liveness along Lua 5.1 control-flow edges.
use super::Lift;
use crate::bytecode::{fields, Exit, InstructionFlow, Operation};
use crate::pass::Analyze;
use crate::registers::{range, slot, Registers};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct RegisterLiveness(Vec<Registers>);

impl RegisterLiveness {
  pub fn at(&self, pc: usize) -> Registers {
    self.0.get(pc).copied().unwrap_or(Registers::ALL)
  }
}

struct AnalyzeRegisterLiveness;

impl Lift<'_> {
  // Lua may forward a break past the JMP following a for loop. Both paths
  // leave the iterator at the same place without executing any Lua code.
  pub(super) fn exit_targets(&self, exit: usize) -> Vec<usize> {
    let mut targets = vec![exit];
    let mut pc = exit;
    while self.ins(pc).is_some_and(|i| i.0 == 22) {
      let Some(next) = self.target(pc) else { break };
      if targets.contains(&next) || targets.len() >= 16 {
        break;
      }
      targets.push(next);
      pc = next;
    }
    targets
  }

  // The lowest pending PC can only reach later instructions in a forward
  // region. Once a single PC remains, both arms meet there or have exited.
  pub(super) fn forward_join(
    &self,
    fall: usize,
    jump: usize,
    end: usize,
    loop_exit: Option<usize>,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<usize> {
    let mut pending = BTreeSet::from([fall, jump]);
    for _ in 0..256 {
      let pc = pending.pop_first()?;
      if pending.is_empty() {
        return Some(pc);
      }
      if let Some(&latch) = self.loop_headers().get(&pc) {
        if latch < end && self.unconditional_back_edge(latch) == Some(pc) {
          pending.insert(latch + 1);
          continue;
        }
      }
      if let Some(continuation) = self.iterator_continuation(pc) {
        if continuation > end {
          return None;
        }
        if Some(continuation) != loop_exit {
          pending.insert(continuation);
        }
        continue;
      }
      let (op, _, _, c, bx) = self.ins(pc)?;
      let next = match op {
        2 if c != 0 => pc + 2,
        22 => local_target(self.target(pc)?),
        23..=27 => {
          if self.ins(pc + 1)?.0 != 22 {
            return None;
          }
          let target = local_target(self.target(pc + 1)?);
          if Some(target) != loop_exit {
            if target <= pc || target > end {
              return None;
            }
            pending.insert(target);
          }
          pc + 2
        }
        29 | 30 => continue, // A returning path cannot reach the continuation.
        31..=33 => return None,
        34 if c == 0 => pc + 2,
        36 => pc + 1 + usize::from(self.f.children.get(bx)?.signature[0]),
        // Count straight-line runs as one step. Stop at the other pending
        // path even if its entry lies in the middle of this run.
        0..=37 => self.next_control()[pc + 1].min(*pending.first()?),
        _ => return None,
      };
      if Some(next) == loop_exit {
        continue;
      }
      if next <= pc || next > end {
        return None;
      }
      pending.insert(next);
    }
    None
  }

  fn next_control(&self) -> &[usize] {
    self.next_control.get_or_init(|| {
      let end = self.f.code.len();
      let mut next = vec![end; end + 1];
      for pc in (0..end).rev() {
        let (op, _, _, c, _) = fields(self.f.code[pc]);
        next[pc] = if matches!(op, 22..=27 | 29..=33 | 36 | 38..)
          || (op == 2 && c != 0)
          || (op == 34 && c == 0)
        {
          pc
        } else {
          next[pc + 1]
        };
      }
      next
    })
  }

  pub(super) fn loop_headers(&self) -> &BTreeMap<usize, usize> {
    self.loop_headers.get_or_init(|| {
      self
        .graph
        .iter()
        .filter_map(|(pc, instruction)| {
          if !matches!(self.f.code[pc] & 63, 22 | 31 | 32) {
            return None;
          }
          let (head, _) = instruction.flow.successors[0]?;
          (head <= pc).then_some((head, pc))
        })
        .collect()
    })
  }
  // Folding across a back-edge target would move a one-time guard into
  // the repeated condition, or remove the entry point of the loop.
  pub(super) fn crosses_loop_header(&self, start: usize, end: usize) -> bool {
    self
      .loop_headers()
      .range(..end)
      .next_back()
      .is_some_and(|(&head, _)| head > start)
  }

  pub(super) fn cuts_loop(&self, start: usize, end: usize) -> bool {
    self
      .loop_headers()
      .range(start + 1..end)
      .any(|(_, &latch)| latch >= end)
  }

  // A folded instruction span must still have a single entry.
  pub(super) fn enters_span_after_start(&self, start: usize, end: usize) -> bool {
    (0..self.f.code.len()).any(|pc| {
      self.instruction_flow(pc).is_some_and(|flow| {
        flow
          .successors
          .into_iter()
          .flatten()
          .any(|(next, _)| next != pc + 1 && (start + 1..=end).contains(&next))
      })
    })
  }

  pub(super) fn has_external_entry(&self, start: usize, end: usize) -> bool {
    self.has_edge((0..start).chain(end..self.f.code.len()), start + 1..end)
  }

  pub(super) fn has_edge(
    &self,
    mut from: impl Iterator<Item = usize>,
    to: std::ops::Range<usize>,
  ) -> bool {
    from.any(|pc| {
      self.instruction_flow(pc).is_some_and(|flow| {
        flow
          .successors
          .into_iter()
          .flatten()
          .any(|(next, _)| to.contains(&next))
      })
    })
  }

  pub(super) fn unconditional_back_edge(&self, pc: usize) -> Option<usize> {
    if self.ins(pc)?.0 != 22
      || pc
        .checked_sub(1)
        .and_then(|prev| self.ins(prev))
        .is_some_and(|i| matches!(i.0, 23..=27 | 33))
    {
      return None;
    }
    self.target(pc).filter(|&head| head <= pc)
  }

  // Propagate each local capture from its CLOSURE until CLOSE or return.
  // A capture created later can already be open here on a loop back edge.
  pub(super) fn captured_at(&self, pc: usize) -> Registers {
    if self.all_captures == Registers::EMPTY {
      return Registers::EMPTY;
    }
    let open = self.open_at.get_or_init(|| {
      let mut open = vec![Registers::EMPTY; self.f.code.len()];
      let mut work = Vec::new();
      for (pc, instruction) in self.graph.iter() {
        if self.f.code[pc] & 63 == 36 {
          work.push((instruction.end, instruction.flow.reads));
        }
      }
      while let Some((pc, bits)) = work.pop() {
        let Some(seen) = open.get_mut(pc) else {
          continue;
        };
        let bits = bits & !*seen;
        if bits == Registers::EMPTY {
          continue;
        }
        *seen |= bits;
        let Some(instruction) = self.graph.at(pc) else {
          continue;
        };
        let (op, a, ..) = fields(self.f.code[pc]);
        let bits = if op == 35 {
          bits & Registers::below(a)
        } else {
          bits
        };
        work.extend(
          instruction
            .flow
            .successors
            .into_iter()
            .flatten()
            .map(|(next, _)| (next, bits)),
        );
      }
      open
    });
    open[pc]
  }

  // Prove each scratch slot is overwritten or the function returns before a
  // read. Open captures can observe changes outside the instruction stream.
  pub(super) fn dead_on_edges(&self, test: usize, slots: Registers) -> bool {
    if slots == Registers::EMPTY {
      return true;
    }
    if slots & self.captured_at(test) != Registers::EMPTY {
      return false;
    }
    let Some(dest) = self.target(test + 1) else {
      return false;
    };
    self.dead_from(vec![(test + 2, slots), (dest, slots)])
  }

  pub(super) fn dead_from(&self, edges: Vec<(usize, Registers)>) -> bool {
    edges
      .into_iter()
      .all(|(pc, slots)| self.live_subset(pc, slots) == Registers::EMPTY)
  }

  pub(super) fn live_at(&self, pc: usize) -> Registers {
    self.register_liveness().at(pc)
  }

  pub(super) fn live_subset(&self, pc: usize, slots: Registers) -> Registers {
    if slots == Registers::EMPTY {
      return Registers::EMPTY;
    }
    self.live_at(pc) & slots
  }

  // Lua can prepare operands above an active local, then patch the
  // expression's destination to that local when it emits the assignment.
  pub(super) fn write_inputs_above(&self, pc: usize, dest: usize) -> Registers {
    if !matches!(self.ins(pc), Some((0 | 6 | 12..=21, slot, ..)) if slot == dest) {
      return Registers::EMPTY;
    }
    self.instruction_flow(pc).map_or(Registers::EMPTY, |flow| {
      flow.reads & !Registers::below(dest + 1)
    })
  }

  pub(super) fn private_frame_start(
    &self,
    start: usize,
    exit: usize,
    base: usize,
    first_reference: Option<usize>,
  ) -> Option<usize> {
    let frame = !Registers::below(base);
    if (self.live_at(exit) | self.captured_at(exit)) & frame != Registers::EMPTY {
      return None;
    }
    let mut first = start;
    let mut before_reference = start;
    let mut pc = start;
    while pc < exit {
      let flow = self.instruction_flow(pc)?;
      let instruction = self.ins(pc)?;
      if first_reference.is_some_and(|at| pc <= at) && self.live_at(pc) & frame == Registers::EMPTY
      {
        before_reference = pc;
      }
      let next = pc
        + match instruction {
          (34, _, _, 0, _) => 2,
          (36, _, _, _, child) => 1 + usize::from(self.f.children[child].signature[0]),
          _ => 1,
        };
      // A lower write finishes work in the enclosing frame. A void call
      // uses its temporaries too. A copy out of the temporary frame
      // assigns to an existing lower local, so it can stay in the arm.
      let assigns_existing = matches!(instruction, (0, dst, src, ..) if dst < base && src >= base);
      if !assigns_existing
        && (flow
          .successors
          .into_iter()
          .flatten()
          .any(|(_, writes)| writes & !frame != Registers::EMPTY)
          || matches!(instruction, (28 | 35, slot, ..) if slot < base))
      {
        first = next;
      }
      pc = next;
    }
    // Keep one-time work before the enclosing loop's entry outside the arm.
    if let Some((&head, _)) = self
      .loop_headers()
      .range(start..exit)
      .rev()
      .find(|(_, latch)| **latch >= exit)
    {
      first = first.max(head);
    }
    let fits = |first| {
      first < exit
        && self.live_at(first) & frame == Registers::EMPTY
        && !self.has_external_entry(first, exit + 1)
        && !self.cuts_loop(first, exit)
        && (first == start || !self.cuts_loop(start, first))
    };
    if before_reference > first && fits(before_reference) {
      first = before_reference;
    }
    (pc == exit && fits(first)).then_some(first)
  }

  // A discarded local can occupy the slot immediately before a new
  // expression needs it as scratch space. Lua allocates these operands
  // above the active locals, so keeping the old declaration in scope
  // would move the expression's registers.
  pub(super) fn releases_literal_slot(&self, pc: usize, end: usize, register: usize) -> bool {
    let incoming = usize::from(self.f.signature[1]) + usize::from(self.f.signature[2] & 4 != 0);
    let first_at_entry = pc == 0 && register == incoming;
    let follows_call = pc
      .checked_sub(1)
      .and_then(|prior| self.ins(prior))
      .is_some_and(|(op, base, _, results, _)| op == 28 && results == 1 && base <= register);
    let needs_iterator = !first_at_entry && !follows_call;
    if needs_iterator
      && !pc.checked_sub(1).is_some_and(
        |prior| matches!(self.ins(prior), Some((1, local, ..)) if local + 1 == register),
      )
    {
      return false;
    }
    let start = pc + 1;
    let Some((first, base, ..)) = self.ins(start) else {
      return false;
    };
    if start >= end || base != register || !matches!(first, 0 | 4..=6 | 10 | 11) {
      return false;
    }
    let slot = slot(register);
    if self.captured_at(pc) & slot != Registers::EMPTY
      || self.live_at(start) & slot != Registers::EMPTY
    {
      return false;
    }
    if first == 10 {
      return !needs_iterator && !self.has_external_entry(pc, start + 1);
    }
    for at in start + 1..end.min(start + 32) {
      let Some(flow) = self.instruction_flow(at) else {
        return false;
      };
      let (op, dest, ..) = fields(self.f.code[at]);
      let [Some((next, writes)), other] = flow.successors else {
        return false;
      };
      if flow.reads & slot != Registers::EMPTY
        && (writes & slot != Registers::EMPTY
          || op == 28 && dest == register
          || matches!(op, 23..=27))
      {
        // A call followed by its generic loop step reserves the three
        // iterator slots. The discarded literal occupied the first one.
        let iterator = matches!(self.ins(at), Some((28, base, _, 4, _)) if base == register)
          && self
            .plain_jump_target(at + 1)
            .is_some_and(|step| matches!(self.ins(step), Some((33, base, ..)) if base == register));
        return (!needs_iterator || iterator) && !self.has_external_entry(pc, at + 1);
      }
      if writes & slot != Registers::EMPTY || next != at + 1 || other.is_some() {
        return false;
      }
    }
    false
  }

  pub(super) fn guard_reserves_literal_slot(&self, pc: usize, end: usize, register: usize) -> bool {
    let start = pc + 1;
    let temporary = register + 1;
    if !matches!(self.ins(start), Some((0 | 4..=6 | 11, base, ..)) if base == temporary) {
      return false;
    }
    let Some(test) = self.next_guard_test(start, end) else {
      return false;
    };
    let Some(join) = self
      .target(test + 1)
      .filter(|&target| target >= test + 2 && target < end)
    else {
      return false;
    };
    if !matches!(self.ins(join), Some((0 | 4..=6 | 11, base, ..)) if base == temporary) {
      return false;
    }
    let reassigns_local = (join..end.min(join + 32))
      .take_while(|&at| self.graph.value_destination(at).is_some())
      .any(|at| {
        self.instruction_flow(at).is_some_and(|flow| {
          matches!(flow.successors, [Some((_, written)), None] if written.contains(register))
        })
      });
    reassigns_local
      && self
        .instruction_flow(test)
        .is_some_and(|flow| flow.reads.contains(temporary))
      && !self.live_at(start).contains(register)
      && !self.has_external_entry(pc, test + 1)
  }

  pub(super) fn lower_guard_reserves_slot(&self, pc: usize, end: usize, register: usize) -> bool {
    let test = pc + 1;
    let fall = test + 2;
    if !matches!(self.ins(test), Some((23..=26, ..)))
      || !matches!(self.ins(test + 1), Some((22, ..)))
      || (self.captured_at(pc) | self.live_at(test)).contains(register)
    {
      return false;
    }
    let Some(join) = self
      .target(test + 1)
      .filter(|&join| (fall + 1..end).contains(&join))
    else {
      return false;
    };
    // A direct test and its assignments can use only pre-existing locals.
    // The first allocation at the join then shows the reserved slot.
    let lower = Registers::below(register);
    self.graph.value_destination(join) == Some(register + 1)
      && self
        .instruction_flow(test)
        .is_some_and(|flow| flow.reads & !lower == Registers::EMPTY)
      && (fall..join).all(|at| {
        self.instruction_flow(at).is_some_and(|flow| {
          flow.reads & !lower == Registers::EMPTY
            && matches!(flow.successors, [Some((next, writes)), None]
              if next == at + 1 && writes & !lower == Registers::EMPTY)
        })
      })
      && !self.has_external_entry(pc, join)
  }

  pub(super) fn iteration_reserves_nil(
    &self,
    start: usize,
    latch: usize,
    bindings: Registers,
  ) -> Option<Registers> {
    let (3, first, last, ..) = self.ins(start)? else {
      return None;
    };
    let first_local = (0..256).rfind(|&register| bindings.contains(register))? + 1;
    let reserved = range(first, last + 1);
    // The next temporary starts immediately above these explicit nil
    // slots. Nothing else in the iteration reads or reuses the slots.
    (first == first_local
      && reserved != Registers::EMPTY
      && matches!(self.ins(start + 1), Some((0..=2 | 4..=6 | 10..=11, base, ..)) if base == last + 1)
      && self.captured_at(start) & reserved == Registers::EMPTY
      && self.live_at(latch) & reserved == Registers::EMPTY
      && (start + 1..latch).all(|pc| {
        self.instruction_flow(pc).is_some_and(|flow| {
          flow.reads & reserved == Registers::EMPTY
            && flow.successors.iter().flatten().all(|(_, writes)| *writes & reserved == Registers::EMPTY)
        })
      })
      && !self.has_external_entry(start, latch))
    .then_some(reserved)
  }

  pub(super) fn call_reassigns_nil_group(
    &self,
    pc: usize,
    end: usize,
    first: usize,
    last: usize,
  ) -> bool {
    let base = last + 1;
    let start = pc + 1;
    if !matches!(self.ins(start), Some((0 | 4..=6 | 11, dst, ..)) if dst == base) {
      return false;
    }
    for call in start..end {
      if let Some((28, dest, _, result_count, _)) = self.ins(call) {
        let count = result_count.saturating_sub(1);
        if dest == base && count > 0 && call + 1 + count <= end {
          // An assignment can also update older locals and can leave some
          // of the newly declared locals nil for later statements.
          let mut group_written = false;
          let copies = (0..count).all(|index| match self.ins(call + 1 + index) {
            Some((0, dst, src, ..)) if dst < base && src == base + count - 1 - index => {
              group_written |= dst >= first;
              true
            }
            _ => false,
          });
          // A repeat loop can re-enter at the call setup with these locals
          // still in scope. Entries into the middle of the assignment do
          // not provide the same evidence for a complete result copy.
          if copies && group_written && !self.has_external_entry(start, call + 1 + count) {
            return true;
          }
        }
      }
      if self
        .graph
        .value_destination(call)
        .is_none_or(|slot| slot < base)
      {
        break;
      }
    }
    false
  }

  pub(super) fn closures_reserve_nil_group(
    &self,
    pc: usize,
    end: usize,
    first: usize,
    last: usize,
  ) -> bool {
    let base = last + 1;
    let next_closure = |pc, expected| match self.ins(pc)? {
      (36, dst, _, _, child) if dst == expected => {
        Some(pc + 1 + usize::from(self.f.children.get(child)?.signature[0]))
      }
      _ => None,
    };
    // Consecutive closure allocations reserve the frame above these
    // declarations. A short-circuit local initializer can occupy the
    // first slot in that frame before the closures.
    let guarded = pc + 5;
    let guarded_initializer = guarded < end
      && matches!(self.ins(pc + 1), Some((4 | 5, dst, ..)) if dst == base)
      && matches!(self.ins(pc + 2), Some((26, dst, _, 1, _)) if dst == base)
      && matches!(self.ins(pc + 3), Some((22, ..)))
      && self.target(pc + 3) == Some(guarded)
      && matches!(self.ins(pc + 4), Some((4 | 5, dst, ..)) if dst == base);
    let (start, first_closure) = if guarded_initializer {
      (guarded, base + 1)
    } else {
      (pc + 1, base)
    };
    let after =
      next_closure(start, first_closure).and_then(|next| next_closure(next, first_closure + 1));
    let slots = range(first, base);
    after.is_some_and(|after| {
      after <= end
        && self.captured_at(pc) & slots == Registers::EMPTY
        && (guarded_initializer
          || self.nil_captures_precede_value_reads(start, end, self.live_at(pc + 1) & slots))
        && !self.has_external_entry(pc, after)
    })
  }

  fn nil_captures_precede_value_reads(
    &self,
    start: usize,
    end: usize,
    mut pending: Registers,
  ) -> bool {
    if pending == Registers::EMPTY {
      return true;
    }
    // A closure binds a local slot, while an ordinary read could consume
    // a nil operand. Track the initial values until their first captures.
    for step in self.graph.lift_block(start..end) {
      let Ok(step) = step else {
        return false;
      };
      if step.exit != Exit::Next || matches!(step.operation, Operation::Close(_)) {
        return false;
      }
      let Some(flow) = self.instruction_flow(step.pc) else {
        return false;
      };
      let reads = flow.reads & pending;
      if matches!(step.operation, Operation::Closure { .. }) {
        pending &= !reads;
        if pending == Registers::EMPTY {
          return true;
        }
      } else if reads != Registers::EMPTY {
        return false;
      }
      if flow
        .successors
        .iter()
        .flatten()
        .any(|(_, writes)| *writes & pending != Registers::EMPTY)
      {
        return false;
      }
    }
    false
  }

  pub(super) fn calls_reserve_literal_slot(&self, pc: usize, end: usize, register: usize) -> bool {
    let start = pc + 1;
    let base = register + 1;
    if !matches!(self.ins(start), Some((0 | 4..=6 | 11, dst, ..)) if dst == base)
      || self.captured_at(pc).contains(register)
      || self.live_at(start).contains(register)
    {
      return false;
    }
    // Two statements allocate their operand frames above the unread local.
    // The first call can discard its results or copy one to an older local.
    let following = (start..end)
      .take_while(|&at| {
        self.graph.value_destination(at).is_some_and(|slot| slot >= base)
          || matches!(self.ins(at), Some((28, dst, _, 1, _)) if dst == base)
      })
      .find(|&at| matches!(self.ins(at), Some((28, dst, _, 1 | 2, _)) if dst == base))
      .and_then(|call| match self.ins(call)? {
        (28, _, _, 1, _) => Some(call + 1),
        (28, _, _, 2, _)
          if matches!(self.ins(call + 1), Some((0, dst, src, ..)) if dst < register && src == base) =>
        {
          Some(call + 2)
        }
        _ => None,
      });
    following.is_some_and(|following| {
      following < end
        && (self.assignment_reuse_base(following, end, false) == Some(base)
          || self.prepared_assignment_base(following, end) == Some(base))
        && !self.has_external_entry(pc, following)
    })
  }

  pub(super) fn literal_after_call_copy(&self, pc: usize, register: usize) -> bool {
    let Some(call) = pc.checked_sub(2) else {
      return false;
    };
    // The call's result is copied back below the literal's register. The
    // literal is a separate local write, even if its value is never read.
    let base = register + 1;
    matches!(self.ins(call), Some((28, callee, _, 2, _)) if callee == base)
      && matches!(self.ins(call + 1), Some((0, dst, src, ..)) if src == base && dst < register)
      && !self.live_at(pc + 1).contains(register)
      && !self.captured_at(pc).contains(register)
      && !self.has_external_entry(call, pc + 1)
  }

  pub(super) fn literal_before_result_copy(&self, pc: usize, end: usize, register: usize) -> bool {
    let Some(producer) = pc.checked_sub(1) else {
      return false;
    };
    // A parallel assignment can write its final value directly before
    // copying an earlier result from its temporary into another local.
    let base = register + 1;
    pc + 1 < end
      && matches!(self.ins(producer), Some((12..=21, target, ..) | (28, target, _, 2, _))
        if target == base)
      && matches!(self.ins(pc + 1), Some((0, dst, src, ..)) if src == base && dst < register)
      && !self.has_external_entry(producer, pc + 2)
  }

  pub(super) fn literal_before_copy_and_guard(
    &self,
    pc: usize,
    end: usize,
    register: usize,
  ) -> bool {
    let base = register + 2;
    let test = pc + 3;
    // The copy and scalar can reserve two slots below the field test
    // even when neither value is read on the test's outgoing edges.
    test + 1 < end
      && matches!(self.ins(pc + 1), Some((0, dst, source, ..))
        if dst == register + 1 && source < register)
      && matches!(self.ins(pc + 2), Some((6, dst, receiver, key, _))
        if dst == base && receiver < register && key >= 256)
      && matches!(self.ins(test), Some((23..=25, _, left, right, _))
        if left == base && right >= 256 || right == base && left >= 256)
      && self.plain_jump_target(test + 1).is_some()
      && self.dead_on_edges(test, range(register, base))
      && !self.has_external_entry(pc, test + 2)
  }

  pub(super) fn arithmetic_reassigns_below_literal(
    &self,
    pc: usize,
    end: usize,
    register: usize,
  ) -> bool {
    let start = pc + 1;
    let base = register + 1;
    // Each expression prepares operands above the literal and writes
    // back into an older binding. The second write can replace the
    // literal before anything reads its initial value.
    let update = |start: usize, limit: usize| {
      if !matches!(self.ins(start), Some((0 | 4..=6, dst, ..)) if dst == base) {
        return None;
      }
      let store = (start..end).find(|&at| {
        self
          .graph
          .value_destination(at)
          .is_none_or(|slot| slot < base)
      })?;
      let (op, dst, _, _, _) = self.ins(store)?;
      (matches!(op, 12..=17) && dst < limit && self.write_inputs_above(store, dst).contains(base))
        .then_some(store + 1)
    };
    update(start, register)
      .and_then(|next| update(next, base))
      .is_some_and(|after| {
        !self.live_at(start).contains(register)
          && !self.captured_at(pc).contains(register)
          && !self.has_external_entry(start, after)
      })
  }

  pub(super) fn guarded_arithmetic_reads_initializer(
    &self,
    pc: usize,
    end: usize,
    register: usize,
  ) -> bool {
    let operand = register + 1;
    let start = pc + 1;
    if !matches!(self.ins(pc), Some((1, into, _, _, constant))
      if into == register && constant < 256)
      || !matches!(self.ins(start), Some((4..=6, into, ..)) if into == operand)
    {
      return false;
    }
    let Some(test) = self.next_guard_test(start, end) else {
      return false;
    };
    // The call and its fallback allocate above the initialized local.
    // The update then reads the old binding together with that result.
    let update = test + 3;
    update < end
      && matches!(self.ins(test - 1), Some((28, callee, _, 2, _)) if callee == operand)
      && matches!(self.ins(test), Some((26, tested, _, 1, _)) if tested == operand)
      && self.plain_jump_target(test + 1) == Some(update)
      && matches!(self.ins(test + 2), Some((1, into, ..)) if into == operand)
      && matches!(self.ins(update), Some((12..=17, into, left, right, _))
        if into == register
          && ((left == register && right == operand) || (right == register && left == operand)))
      && !self.has_external_entry(pc, update + 1)
  }

  pub(super) fn field_store_reuses_slot_above_nil_group(
    &self,
    pc: usize,
    end: usize,
    first: usize,
    last: usize,
  ) -> bool {
    let start = pc + 1;
    let base = last + 1;
    if !matches!(self.ins(start), Some((4..=6, dst, ..)) if dst == base) {
      return false;
    }
    // The receiver is borrowed, so SETTABLE ends a statement even if the
    // value is a constructor. The next expression can reuse its slot while
    // the nil locals remain below it.
    let locals = range(first, base);
    let mut at = start;
    while at < end {
      let Some(flow) = self.instruction_flow(at) else {
        return false;
      };
      let [Some((next, writes)), None] = flow.successors else {
        return false;
      };
      let (op, dst, source, ..) = fields(self.f.code[at]);
      // A closure can capture one of the existing nil locals while the
      // field assignment uses a separate frame above the declaration.
      if next <= at
        || op != 36 && flow.reads & locals != Registers::EMPTY
        || at == start && flow.reads.contains(base)
      {
        return false;
      }
      if op == 9 && dst == base {
        return next < end
          && self.f.initial_write_base(next) == Some(base)
          && self
            .instruction_flow(next)
            .is_some_and(|flow| !flow.reads.contains(base))
          && !self.has_external_entry(pc, next);
      }
      if dst < base
        || at != start && writes.contains(base) && !(op == 6 && source == base)
        || writes & Registers::below(base) != Registers::EMPTY
        || !(self.graph.value_destination(at).is_some() || matches!(op, 9 | 34 | 36))
      {
        return false;
      }
      at = next;
    }
    false
  }

  fn register_liveness(&self) -> &RegisterLiveness {
    self
      .register_liveness
      .get_or_init(|| AnalyzeRegisterLiveness.analyze(self))
  }

  fn instruction_flow(&self, pc: usize) -> Option<InstructionFlow> {
    let mut flow = self.graph.at(pc)?.flow;
    let (op, base, ..) = self.ins(pc)?;
    if op == 35 {
      flow.reads |= self.captured_at(pc) & range(base, 256);
    }
    Some(flow)
  }
}

impl Analyze<&Lift<'_>> for AnalyzeRegisterLiveness {
  type Facts = RegisterLiveness;

  // Solve liveness once per prototype. A later read can reach its producer
  // through arbitrarily many branches or loop visits. Only overwrites on the
  // traversed edge stop propagation.
  fn analyze(&self, lift: &Lift<'_>) -> Self::Facts {
    let n = lift.f.code.len();
    let mut live = vec![Registers::EMPTY; n];
    let mut predecessors = vec![Vec::new(); n];
    for (pc, here) in live.iter_mut().enumerate() {
      let Some(flow) = lift.instruction_flow(pc) else {
        *here = Registers::ALL;
        continue;
      };
      *here = flow.reads;
      for (next, writes) in flow.successors.into_iter().flatten() {
        if let Some(pred) = predecessors.get_mut(next) {
          pred.push((pc, writes));
        } else {
          *here |= !writes;
        }
      }
    }
    for (pc, incoming) in predecessors.iter().enumerate() {
      // An open consumer gets the upper part of its input from the
      // preceding call or vararg. Those inputs do not read older slot
      // values. At a shared entry, keep the conservative read set.
      let [(previous, _)] = incoming.as_slice() else {
        continue;
      };
      if *previous + 1 != pc {
        continue;
      }
      let Some(consumer) = lift.graph.open_input(pc) else {
        continue;
      };
      let Some(producer) = lift.graph.open_result(*previous) else {
        continue;
      };
      if producer >= consumer {
        live[pc] &= Registers::below(producer);
      }
    }
    let mut work: Vec<_> = (0..n).collect();
    let mut queued = vec![true; n];
    while let Some(pc) = work.pop() {
      queued[pc] = false;
      for &(pred, writes) in &predecessors[pc] {
        let arriving = live[pc] & !writes & !live[pred];
        if arriving != Registers::EMPTY {
          live[pred] |= arriving;
          if !queued[pred] {
            work.push(pred);
            queued[pred] = true;
          }
        }
      }
    }
    RegisterLiveness(live)
  }
}

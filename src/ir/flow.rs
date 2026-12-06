//! Register capture and liveness along Lua 5.1 control-flow edges.
use super::Lift;
use crate::registers::{range, slot, Registers};
use crate::source::fields;
use std::collections::{BTreeMap, BTreeSet};

/// Check that all executed instructions and their data words lie in the
/// identical prefix of two instruction streams.
pub(crate) fn code_stays_in_prefix(f: &crate::func::Function, length: usize) -> bool {
  let lift = Lift::new(f, super::OptimizationLevel::default());
  let mut seen = vec![false; length];
  let mut pending = vec![0];
  while let Some(pc) = pending.pop() {
    let Some(visited) = seen.get_mut(pc) else {
      return false;
    };
    if std::mem::replace(visited, true) {
      continue;
    }
    let (op, _, _, c, bx) = fields(f.code[pc]);
    let words = match op {
      34 if c == 0 => 2,
      36 => {
        let Some(child) = f.children.get(bx) else {
          return false;
        };
        1 + usize::from(child.signature[0])
      }
      _ => 1,
    };
    if pc + words > length {
      return false;
    }
    // A tail call to a C function can continue to the following RETURN.
    if op == 29 {
      pending.push(pc + 1);
      continue;
    }
    let Some(flow) = lift.instruction_flow(pc) else {
      return false;
    };
    pending.extend(flow.successors.into_iter().flatten().map(|(next, _)| next));
  }
  true
}
pub(super) fn captures(f: &crate::func::Function) -> Registers {
  captures_in(f, 0..f.code.len())
}
pub(super) fn captures_in(f: &crate::func::Function, pcs: std::ops::Range<usize>) -> Registers {
  let mut captures = Registers::EMPTY;
  for pc in pcs {
    let (op, _, _, _, child) = fields(f.code[pc]);
    if op == 36 {
      if let Some(child) = f.children.get(child) {
        for w in f.code.iter().skip(pc + 1).take(child.signature[0] as usize) {
          let (op, _, b, _, _) = fields(*w);
          if op == 0 {
            captures |= slot(b);
          }
        }
      }
    }
  }
  captures
}

struct InstructionFlow {
  reads: Registers,
  // Each successor carries the registers overwritten specifically on its edge.
  successors: [Option<(usize, Registers)>; 2],
}

impl Lift<'_> {
  pub(super) fn staged_store_operand(&self, pc: usize, start: usize, base: usize) -> bool {
    if self.optimization != super::OptimizationLevel::Roundtrip || base >= 256 {
      return false;
    }
    let (references, target) = match self.ins(pc) {
      Some((8, _, upvalue, ..)) => (&self.first_references().upvalues, upvalue),
      Some((9, receiver, key @ 256.., _, _))
        if receiver < base
          && pc > start
          && matches!(self.ins(pc - 1), Some((21, dst, ..)) if dst == base) =>
      {
        (&self.first_references().constants, key - 256)
      }
      _ => return false,
    };
    if references.get(target) != Some(&pc) {
      return false;
    }
    let mut needed = slot(base);
    for at in (start..pc).rev() {
      if !super::values::value_instruction(self.f.code[at]) {
        break;
      }
      let Some(InstructionFlow {
        reads,
        successors: [Some((next, writes)), None],
      }) = self.instruction_flow(at)
      else {
        break;
      };
      // A call or vararg with open results supplies the tail of the
      // immediately following open argument list. Its exact result
      // count is dynamic, but the producer owns that operand window.
      let writes = match (self.ins(at), self.ins(next)) {
        (Some((28, producer, _, 0, _) | (37, producer, 0, _, _)), Some((28, callee, 0, ..)))
          if producer > callee =>
        {
          range(producer, 256)
        }
        _ => writes,
      };
      if next != at + 1 || needed & writes == Registers::EMPTY {
        break;
      }
      // Inlining the operand would put its target ahead of the names
      // that Lua encountered first while parsing the separate value.
      if references[..target].contains(&at) {
        return !self.has_external_entry(at, pc + 1);
      }
      needed = ((needed & !writes) | reads) & !Registers::below(base);
    }
    false
  }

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
      let (op, _, _, c, bx) = self.ins(pc)?;
      let next = match op {
        2 if c != 0 => pc + 2,
        22 => {
          let target = self.target(pc)?;
          if target > pc && self.ins(target)?.0 == 33 && self.target(target + 1)? == pc + 1 {
            target + 2 // generic for; lifting the arm verifies its body and exits
          } else {
            local_target(target)
          }
        }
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
        32 => {
          let latch = self.target(pc)?;
          if latch <= pc || self.ins(latch)?.0 != 31 || self.target(latch)? != pc + 1 {
            return None;
          }
          latch + 1
        }
        31 | 33 => return None,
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
        .f
        .code
        .iter()
        .enumerate()
        .filter_map(|(pc, w)| {
          if !matches!(w & 63, 22 | 31 | 32) {
            return None;
          }
          self
            .target(pc)
            .filter(|&to| to <= pc)
            .map(|head| (head, pc))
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
      for (pc, word) in self.f.code.iter().enumerate() {
        let (op, _, _, _, child) = fields(*word);
        if op == 36 {
          if let Some(child) = self.f.children.get(child) {
            work.push((
              pc + 1 + usize::from(child.signature[0]),
              captures_in(self.f, pc..pc + 1),
            ));
          }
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
        let (op, a, _, c, bx) = fields(self.f.code[pc]);
        match op {
          29 | 30 => {}
          22 | 31 | 32 => {
            if let Some(target) = self.target(pc) {
              work.push((target, bits));
            }
            if op == 31 {
              work.push((pc + 1, bits));
            }
          }
          23..=27 | 33 => work.extend([(pc + 1, bits), (pc + 2, bits)]),
          2 if c != 0 => work.push((pc + 2, bits)),
          34 if c == 0 => work.push((pc + 2, bits)),
          35 => work.push((pc + 1, bits & Registers::below(a))),
          36 => {
            if let Some(child) = self.f.children.get(bx) {
              work.push((pc + 1 + usize::from(child.signature[0]), bits));
            }
          }
          _ => work.push((pc + 1, bits)),
        }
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
    edges.into_iter().all(|(pc, slots)| {
      slots == Registers::EMPTY
        || self
          .live_before()
          .get(pc)
          .is_some_and(|live| *live & slots == Registers::EMPTY)
    })
  }

  pub(super) fn live_at(&self, pc: usize) -> Registers {
    self
      .live_before()
      .get(pc)
      .copied()
      .unwrap_or(Registers::ALL)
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
    if !first_at_entry && !follows_call {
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
      return !self.has_external_entry(pc, start + 1);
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
        return !self.has_external_entry(pc, at + 1);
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
      .take_while(|&at| super::values::value_instruction(self.f.code[at]))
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

  // An unread initializer can still occupy a local below the complete
  // operand frame of an if or while condition.
  pub(super) fn condition_reserves_slot(&self, pc: usize, end: usize, register: usize) -> bool {
    let start = pc + 1;
    let base = register + 1;
    if !matches!(self.ins(start), Some((0..=2 | 4..=6 | 11, dst, ..)) if dst == base)
      || (self.captured_at(pc) | self.live_at(start)).contains(register)
    {
      return false;
    }
    let Some(test) = self.next_guard_test(start, end) else {
      return false;
    };
    self
      .instruction_flow(test)
      .is_some_and(|flow| flow.reads.contains(base))
      && self.dead_on_edges(test, slot(base))
      && !self.has_external_entry(start, test + 2)
      && (start..test).all(|at| {
        self.instruction_flow(at).is_some_and(|flow| {
          matches!(flow.successors, [Some((next, written)), None]
            if next == at + 1 && written & Registers::below(base) == Registers::EMPTY)
        })
      })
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
    self
      .ins(join)
      .is_some_and(|(_, dst, ..)| dst == register + 1)
      && super::values::value_instruction(self.f.code[join])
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
      if !super::values::value_instruction(self.f.code[call]) || fields(self.f.code[call]).1 < base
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
        && (guarded_initializer || self.live_at(pc + 1) & slots == Registers::EMPTY)
        && !self.has_external_entry(pc, after)
    })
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
        super::values::value_instruction(self.f.code[at]) && fields(self.f.code[at]).1 >= base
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
        !super::values::value_instruction(self.f.code[at]) || fields(self.f.code[at]).1 < base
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
      if next <= at
        || flow.reads & locals != Registers::EMPTY
        || at == start && flow.reads.contains(base)
      {
        return false;
      }
      let (op, dst, source, ..) = fields(self.f.code[at]);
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
        || !(super::values::value_instruction(self.f.code[at]) || matches!(op, 9 | 34 | 36))
      {
        return false;
      }
      at = next;
    }
    false
  }

  // Solve liveness once per prototype. A later read can reach its producer
  // through arbitrarily many branches or loop visits. Only overwrites on the
  // traversed edge stop propagation.
  fn live_before(&self) -> &[Registers] {
    self.live_before.get_or_init(|| {
      let n = self.f.code.len();
      let mut live = vec![Registers::EMPTY; n];
      let mut predecessors = vec![Vec::new(); n];
      for (pc, here) in live.iter_mut().enumerate() {
        let Some(flow) = self.instruction_flow(pc) else {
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
        let Some((28 | 29 | 30 | 34, consumer, 0, _, _)) = self.ins(pc) else {
          continue;
        };
        let Some((28, producer, _, 0, _) | (37, producer, 0, _, _)) = self.ins(*previous) else {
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
      live
    })
  }

  fn instruction_flow(&self, pc: usize) -> Option<InstructionFlow> {
    let (op, a, b, c, bx) = self.ins(pc)?;
    let mut next = pc + 1;
    let mut other = None;
    let (reads, writes) = match op {
      0 | 18..=20 => (slot(b), slot(a)),
      1 | 4 | 5 | 10 => (Registers::EMPTY, slot(a)),
      2 => {
        if c != 0 {
          next += 1;
        }
        (Registers::EMPTY, slot(a))
      }
      3 => (Registers::EMPTY, range(a, b + 1)),
      6 => (slot(b) | slot(c), slot(a)),
      7 | 8 => (slot(a), Registers::EMPTY),
      9 => (slot(a) | slot(b) | slot(c), Registers::EMPTY),
      11 => (slot(b) | slot(c), slot(a) | slot(a + 1)),
      12..=17 => (slot(b) | slot(c), slot(a)),
      21 => (range(b, c + 1), slot(a)),
      22 => {
        let target = self.target(pc)?;
        next = target;
        (Registers::EMPTY, Registers::EMPTY)
      }
      23..=27 => {
        // TESTSET only copies its operand on the edge that takes the JMP.
        other = Some((pc + 2, Registers::EMPTY));
        (
          match op {
            26 => slot(a),
            27 => slot(b),
            _ => slot(b) | slot(c),
          },
          if op == 27 { slot(a) } else { Registers::EMPTY },
        )
      }
      28 => (
        range(a, if b == 0 { 256 } else { a + b }),
        range(a, a + c.saturating_sub(1)),
      ),
      29 | 30 => {
        let end = if b == 0 {
          256
        } else if op == 29 {
          a + b
        } else {
          a + b - 1
        };
        return Some(InstructionFlow {
          reads: range(a, end),
          successors: [None, None],
        });
      }
      31 | 32 => {
        let target = self.target(pc)?;
        if op == 31 {
          other = Some((pc + 1, Registers::EMPTY));
        }
        next = target;
        (
          range(a, a + 3),
          if op == 31 {
            slot(a) | slot(a + 3)
          } else {
            range(a, a + 3)
          },
        )
      }
      33 => {
        let results = range(a + 3, a + 3 + c);
        other = Some((pc + 2, results));
        (range(a, a + 3), results | slot(a + 2))
      }
      34 => {
        next += usize::from(c == 0);
        (
          range(a, if b == 0 { 256 } else { a + b + 1 }),
          Registers::EMPTY,
        )
      }
      35 => (self.captured_at(pc) & range(a, 256), Registers::EMPTY),
      36 => {
        let child = self.f.children.get(bx)?;
        next += child.signature[0] as usize;
        (captures_in(self.f, pc..pc + 1), slot(a))
      }
      37 => (Registers::EMPTY, range(a, a + b.saturating_sub(1))),
      _ => return None,
    };
    Some(InstructionFlow {
      reads,
      successors: [Some((next, writes)), other],
    })
  }
}

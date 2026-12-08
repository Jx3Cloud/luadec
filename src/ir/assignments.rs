//! Recover assignment windows from their operand origins and register uses.
mod order;
mod window;

pub(super) use order::{ordered_store_source, AnalyzeStoredValueOrder};
pub(crate) use window::AssignmentWindowRecovery;

use super::origins::{OperandGroup, StatementOrigins};
use super::{regs, Expr, Lift, LocalScopeEnd, OptimizationLevel, Stmt};
use crate::bytecode::{Operation, RegisterValue};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{range, slot, Registers};
use std::ops::RangeInclusive;

use super::frames::{AnalyzeFrameFrontier, AnalyzeNumericIteratorFrame, AnalyzeStoreRun};
use order::AnalyzeParallelNameOrder;
use window::{AnalyzeAssignmentOperandWindow, PlanAssignmentOperandWindow};

pub(super) struct LiftNilAssignment<'lift, 'code> {
  pub lift: &'lift Lift<'code>,
  pub pc: usize,
  pub end: usize,
}

pub(super) enum NilAssignment {
  Assignment(Stmt),
  Split {
    prefix: Stmt,
    operand: Stmt,
  },
  Scoped {
    statements: [Stmt; 2],
    continuation: usize,
  },
}

impl Transform<(usize, usize)> for LiftNilAssignment<'_, '_> {
  type Output = Option<NilAssignment>;

  fn apply(&self, (first, last): (usize, usize)) -> Self::Output {
    let count = last.checked_sub(first)? + 1;
    if count > 1 && self.lift.optimization == OptimizationLevel::Roundtrip {
      if (AnalyzeNilCopyBeforeIterator {
        clear: self.pc,
        end: self.end,
      })
      .analyze((self.lift, first..=last))
      {
        return Some(NilAssignment::Assignment(Stmt::Set(
          regs(first, count),
          vec![Expr::RetainedInitializer(Box::new(Expr::Nil))],
        )));
      }
      if let Some((continuation, statements)) = self
        .lift
        .scoped_field_assignment(self.pc, self.end, first, last)
      {
        return Some(NilAssignment::Scoped {
          statements,
          continuation,
        });
      }
      if self.lift.nil_store_reuses_top_slot(self.pc, self.end, last) {
        // The last slot supplies the next store's nil.
        return Some(NilAssignment::Split {
          prefix: Stmt::Set(
            regs(first, count - 1),
            vec![Expr::RetainedInitializer(Box::new(Expr::Nil))],
          ),
          operand: Stmt::Set(vec![Expr::Reg(last)], vec![Expr::Nil]),
        });
      }
    }
    Some(NilAssignment::Assignment(Stmt::Set(
      regs(first, count),
      vec![Expr::Nil],
    )))
  }
}

struct AnalyzeNilCopyBeforeIterator {
  clear: usize,
  end: usize,
}

impl Analyze<(&Lift<'_>, RangeInclusive<usize>)> for AnalyzeNilCopyBeforeIterator {
  type Facts = bool;

  fn analyze(&self, (lift, slots): (&Lift<'_>, RangeInclusive<usize>)) -> bool {
    let Ok(copy) = lift.graph.lift(self.clear + 1) else {
      return false;
    };
    if !matches!(copy.operation, Operation::Load {
      destination, value: RegisterValue::Copy(source),
    } if slots.contains(&destination) && source < *slots.start())
    {
      return false;
    }
    // The iterator allocates above the whole group. Keep the declaration
    // before the copy so it still reserves the lower and higher slots.
    (AnalyzeNumericIteratorFrame { end: self.end }).analyze((lift, copy.end))
      == Some(*slots.end() + 1)
      && !lift.has_external_entry(self.clear, copy.end + 4)
  }
}

struct AssignmentFrame {
  base: usize,
  reused: bool,
}

struct AssignmentRewrite {
  group: OperandGroup,
  base: usize,
  statement: Stmt,
}

impl Lift<'_> {
  pub(super) fn recover_parallel_assignment(
    &mut self,
    pc: usize,
    next: usize,
    end: usize,
    body: &mut Vec<Stmt>,
    origins: &mut StatementOrigins,
  ) {
    if !matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Expr::Reg(_)]))
    {
      return;
    }
    let analysis = AnalyzeAssignmentFrame {
      lift: self,
      pc,
      end,
    };
    let frame = (self.optimization == OptimizationLevel::Roundtrip)
      .then(|| analysis.analyze(next))
      .flatten();
    if let Some(AssignmentFrame { base, reused: true }) = frame.as_ref() {
      self.retain_ordered_store_operands(body, origins, *base, next);
    }
    let plan = |frame| {
      PlanParallelAssignment {
        lift: self,
        frame,
        pc,
        next,
      }
      .plan((body, origins))
    };
    let rewrite = frame
      .and_then(&plan)
      .or_else(|| self.staged_length_copy(pc, end, body, origins))
      .or_else(|| {
        if self.assignment_windows == AssignmentWindowRecovery::Disabled {
          return None;
        }
        let window = AnalyzeAssignmentOperandWindow.analyze((&*self, pc, next))?;
        PlanAssignmentOperandWindow { lift: self, end }.plan((body, origins, window))
      });
    if let Some(rewrite) = rewrite {
      ApplyParallelAssignment.apply((self, rewrite, body, origins));
    }
  }
}

struct AnalyzeAssignmentFrame<'lift, 'code> {
  lift: &'lift Lift<'code>,
  pc: usize,
  end: usize,
}

impl Analyze<usize> for AnalyzeAssignmentFrame<'_, '_> {
  type Facts = Option<AssignmentFrame>;

  fn analyze(&self, next: usize) -> Self::Facts {
    let Self { lift, pc, end } = *self;
    let stores = AnalyzeStoreRun { end }.analyze((lift, next));
    let following = stores.next;
    let eligible = |base: &usize| stores.reads & !Registers::below(*base) == Registers::EMPTY;
    let reused = (following < end)
      .then(|| {
        // A following assignment can prepare a field operand at the same
        // base even when no statements separate the two operand windows.
        lift
          .assignment_reuse_base(following, end, false)
          .or_else(|| lift.prepared_assignment_base(following, end))
          .or_else(|| lift.field_initializer_after_assignment(following, end))
          .or_else(|| lift.guarded_assignment_reuse_base(following, end))
          .or_else(|| lift.closure_frame_base(following, end))
      })
      .flatten()
      .filter(eligible);
    if let Some(base) = reused {
      return Some(AssignmentFrame { base, reused: true });
    }
    // A constant field written before a staged nil can be part of the
    // same assignment even when later stores finish the arm.
    let staged_nil = following == end
      && pc >= 2
      && matches!(lift.ins(pc), Some((9, table, key, source, _))
        if key >= 256 && source < 256
          && matches!(lift.ins(pc - 1), Some((9, receiver, key, value, _))
            if receiver == table && key >= 256 && value >= 256)
          && matches!(lift.ins(pc - 2), Some((3, first, last, ..))
            if first == source && last == source));
    let base = (stores.constant_values || staged_nil)
      .then(|| lift.terminal_assignment_base(pc, following, end))
      .flatten()
      .or_else(|| {
        if following >= end {
          return None;
        }
        lift
          .assignment_reuse_base(following, end, true)
          .or_else(|| lift.prepared_assignment_base(following, end))
          .or_else(|| match lift.ins(following)? {
            (36, base, ..) => Some(base),
            _ => None,
          })
      })
      .filter(eligible)?;
    Some(AssignmentFrame {
      base,
      reused: false,
    })
  }
}

impl Lift<'_> {
  fn field_initializer_after_assignment(&self, start: usize, end: usize) -> Option<usize> {
    let (op, base, table, key, _) = self.ins(start)?;
    let next = match op {
      6 if table < base && (key < base || key >= 256) => start + 1,
      4 | 5 => {
        let indexed_upvalue = op == 4
          && matches!(self.ins(start + 1), Some((4, into, ..)) if into == base + 1)
          && matches!(self.ins(start + 2), Some((6, into, receiver, key, _))
            if into == base + 1 && receiver == into && key >= 256);
        let indexed_global = op == 5
          && matches!(self.ins(start + 1), Some((6, into, receiver, key, _))
            if into == base && receiver == base && key >= 256)
          && matches!(self.ins(start + 2), Some((6, into, receiver, key, _))
            if into == base + 1 && receiver < base && key >= 256);
        // The receiver and its computed key occupy adjacent slots.
        // The lookup initializes the local in the first slot.
        if !(indexed_upvalue || indexed_global)
          || !matches!(self.ins(start + 3), Some((6, into, receiver, key, _))
            if into == base && receiver == base && key == base + 1)
          || self.has_external_entry(start, start + 4)
        {
          return None;
        }
        start + 4
      }
      _ => return None,
    };
    if next >= end {
      return None;
    }
    // When the next operand frames start above this field value, the
    // lookup can open a local in the slot previously used by the assignment.
    let frontier = AnalyzeFrameFrontier {
      reserved: base,
      end,
    };
    (frontier.analyze((self, &[next])) == Some(base + 1)).then_some(base)
  }

  fn staged_length_copy(
    &self,
    pc: usize,
    end: usize,
    body: &[Stmt],
    origins: &StatementOrigins,
  ) -> Option<AssignmentRewrite> {
    if self.optimization != OptimizationLevel::Roundtrip || pc + 2 >= end {
      return None;
    }
    let (0, dst, base, ..) = self.ins(pc)? else {
      return None;
    };
    let start = pc.checked_sub(1)?;
    let following = pc + 3;
    // The lower literal updates leave the slot free for the next frame.
    // Its allocation can be just beyond the current region.
    let limit = self.f.code.len().min(following + 32);
    if dst + 2 >= base
      || !matches!(self.ins(start), Some((20, result, input, ..)) if result == base && input < base)
      || !matches!(self.ins(pc + 1), Some((1, local, ..)) if local == dst + 1)
      || !matches!(self.ins(pc + 2), Some((1, local, ..)) if local == dst + 2)
      || self.assignment_reuse_base(following, limit, false) != Some(base)
      || (self.live_at(pc + 1) | self.captured_at(pc)).contains(base)
      || self.has_external_entry(start, pc + 1)
    {
      return None;
    }
    let index = body.len().checked_sub(2)?;
    let origin = origins.operand_at(index)?;
    if origin.instruction != start {
      return None;
    }
    let [Stmt::Set(from, value), Stmt::Set(to, copy)] = &body[index..] else {
      return None;
    };
    Some(AssignmentRewrite {
      group: OperandGroup {
        origin,
        continuation: pc + 1,
      },
      base,
      statement: Stmt::Locals(
        slot(base),
        vec![
          Stmt::Set(from.clone(), value.clone()),
          Stmt::Set(to.clone(), copy.clone()),
        ],
        LocalScopeEnd::BeforeReuse,
      ),
    })
  }

  fn retain_ordered_store_operands(
    &self,
    body: &mut [Stmt],
    origins: &StatementOrigins,
    base: usize,
    next: usize,
  ) {
    let Some((start, stores)) = crate::simplify::retained_staged_stores(body, base) else {
      return;
    };
    let Some(origin) = origins.operand_at(start) else {
      return;
    };
    if self.has_external_entry(origin.instruction, next) {
      return;
    }
    for stmt in &mut body[stores..] {
      let Stmt::Set(_, values) = stmt else {
        unreachable!();
      };
      if let [Expr::Reg(source)] = values.as_mut_slice() {
        values[0] = Expr::RetainedLocal(*source);
      }
    }
  }
}

struct PlanParallelAssignment<'lift, 'code> {
  lift: &'lift Lift<'code>,
  frame: AssignmentFrame,
  pc: usize,
  next: usize,
}

impl Plan<(&[Stmt], &StatementOrigins)> for PlanParallelAssignment<'_, '_> {
  type Output = Option<AssignmentRewrite>;

  fn plan(&self, (body, origins): (&[Stmt], &StatementOrigins)) -> Self::Output {
    let Self {
      lift,
      ref frame,
      pc,
      next,
    } = *self;
    let incoming = usize::from(lift.f.signature[1]) + usize::from(lift.f.signature[2] & 4 != 0);
    let entry_parameters = (origins.starts_at_function_entry() && frame.base >= incoming)
      .then_some(usize::from(lift.f.signature[1]));
    let (start, statement) = crate::simplify::parallel_assignment(
      body,
      frame.base,
      entry_parameters,
      || (lift.live_at(next), lift.captured_at(pc)),
      &lift.f.constants,
    )?;
    let origin = origins.operand_at(start)?;
    let first = origin.instruction;
    if lift.has_external_entry(first, next) {
      return None;
    }
    // A key may already be interned by an enclosing branch, outside these
    // statements. Check the reconstructed assignment in that name order.
    let preserves_layout = match &statement {
      Stmt::Set(targets, values) => {
        let references = lift.first_constant_references();
        (frame.reused || AnalyzeParallelNameOrder.analyze((lift, first..next)))
          && crate::simplify::assignment_constants_in_order(
            &body[..start],
            targets,
            values,
            &lift.f.constants,
            |index| references.get(index).is_some_and(|&pc| pc < first),
          )
      }
      Stmt::Locals(..) => frame.reused,
      _ => false,
    };
    preserves_layout.then_some(AssignmentRewrite {
      group: OperandGroup {
        origin,
        continuation: next,
      },
      base: frame.base,
      statement,
    })
  }
}

struct ApplyParallelAssignment;

impl
  Transform<(
    &mut Lift<'_>,
    AssignmentRewrite,
    &mut Vec<Stmt>,
    &mut StatementOrigins,
  )> for ApplyParallelAssignment
{
  type Output = ();

  fn apply(
    &self,
    (lift, rewrite, body, origins): (
      &mut Lift<'_>,
      AssignmentRewrite,
      &mut Vec<Stmt>,
      &mut StatementOrigins,
    ),
  ) {
    // LOADNIL writes absorbed into assignment operands no longer reserve
    // locals for sibling regions or later iterations.
    let origin = rewrite.group.origin;
    lift.assignment_nils.extend(
      (origin.instruction..rewrite.group.continuation).filter(|&pc| {
        lift
          .graph
          .lift(pc)
          .is_ok_and(|ins| matches!(ins.operation, Operation::Clear { .. }))
      }),
    );
    body.truncate(origin.statement);
    body.push(rewrite.statement);
    origins.complete_assignment(origin.statement);
    if origin.instruction == 0 {
      lift.entry_assignment_base = Some(rewrite.base);
    }
  }
}

impl Lift<'_> {
  pub(super) fn assignment_reuse_base(
    &self,
    pc: usize,
    end: usize,
    include_field_receiver: bool,
  ) -> Option<usize> {
    let (op, base, _, skip, _) = self.ins(pc)?;
    match op {
      10 | 11 => Some(base),
      1..=3 if op != 2 || skip == 0 => {
        // A following return can consume a single literal from this slot.
        matches!(self.ins(pc + 1), Some((30, returned, 2, ..)) if returned == base).then_some(base)
      }
      0 | 4..=6 => {
        // A load can also assign to a local directly. Look for a consumer
        // that uses the loaded slot as the base of its operand frame.
        for at in pc + 1..end {
          match self.ins(at)? {
            (28 | 29, callee, ..) if callee == base => return Some(base),
            (30, returned, count, ..) if returned == base && count > 2 => return Some(base),
            (9, receiver, ..) if receiver == base => {
              // The receiver's slot is temporary if the expression after
              // this store starts its own operand frame at the same base.
              return (include_field_receiver
                || self.prepared_value_base(at + 1, end) == Some(base))
              .then_some(base);
            }
            (6 | 11, dst, receiver, ..) if dst == base && receiver == base => {}
            (0 | 1 | 3..=6 | 10..=21 | 28, dst, ..) if dst > base => {}
            (2, dst, _, 0, _) if dst > base => {}
            (9, table, ..) | (34, table, _, 1.., _) if table > base => {}
            _ => break,
          }
        }
        None
      }
      _ => None,
    }
  }
  fn guarded_assignment_reuse_base(&self, pc: usize, end: usize) -> Option<usize> {
    if let Some(test) = self.test_set_for_lift(pc) {
      let base = test.copy.destination;
      let join = self.plain_jump_target(pc + 1)?;
      // A new short-circuit field value can reuse the preceding
      // assignment's slots while testing an older binding.
      return (join < end
        && join > pc + 2
        && test.copy.source < base
        && matches!(self.ins(join), Some((9, table, key, value, _))
          if table < base && (key < base || key >= 256) && value == base))
      .then_some(base);
    }
    let (op, tested, left, right, _) = self.ins(pc)?;
    if !matches!(op, 23..=26) || self.ins(pc + 1)?.0 != 22 {
      return None;
    }
    let start = pc + 2;
    let stop = end.min(self.target(pc + 1)?);
    if start >= stop {
      return None;
    }
    // A guard over existing operands leaves the assignment's frame free
    // for the first assignment or call in its fallthrough block.
    let base = self
      .assignment_reuse_base(start, stop, false)
      .or_else(|| self.prepared_assignment_base(start, stop))
      .or_else(|| self.boolean_choice_base(pc, start, stop))?;
    let existing = |operand| operand < base || operand >= 256;
    (if op == 26 {
      tested < base
    } else {
      existing(left) && existing(right)
    })
    .then_some(base)
  }
  pub(super) fn nil_store_reuses_top_slot(&self, pc: usize, end: usize, last: usize) -> bool {
    let following = pc + 2;
    if following >= end
      || !matches!(self.ins(pc + 1), Some((7 | 8, source, ..)) if source == last)
      || self.captured_at(pc).contains(last)
      || self.live_at(following).contains(last)
      || self.has_external_entry(pc, following + 1)
    {
      return false;
    }
    if self.assignment_reuse_base(following, end, false) == Some(last) {
      return true;
    }
    // Consecutive scalar stores can keep using the same scratch slot
    // before an independent expression starts there.
    let mut next = following;
    while next + 1 < end && next < following + 64 {
      let Some((op, slot, rhs, skip, _)) = self.ins(next) else {
        break;
      };
      let scalar = slot == last && (op == 1 || op == 2 && skip == 0 || op == 3 && rhs == last);
      if !scalar || !matches!(self.ins(next + 1), Some((7 | 8, source, ..)) if source == last) {
        break;
      }
      next += 2;
    }
    next > following
      && next < end
      && self.assignment_reuse_base(next, end, false) == Some(last)
      && !self.has_external_entry(pc, next + 1)
  }
  fn terminal_assignment_base(&self, pc: usize, next: usize, end: usize) -> Option<usize> {
    let base = match self.ins(pc)? {
      (0, dst, source, ..) if dst < source => source,
      (9, _, _, source, _) if source < 256 => source,
      (7 | 8, source, ..) => source,
      _ => return None,
    };
    let existing = |operand| operand < base || operand >= 256;
    if next == end {
      return Some(base);
    }
    match self.ins(next)? {
      (30, _, 1, ..) => Some(base),
      (30, returned, 2, ..) if returned < base => Some(base),
      // An edge leaving a block may consume no temporary registers. The
      // staged source of the final store supplies a candidate in this case.
      (22, ..) if self.target(next)? >= end => Some(base),
      (23..=25, _, left, right, _) if existing(left) && existing(right) => Some(base),
      (26, tested, ..) if tested < base => Some(base),
      // A final field read can assign to an older local after two
      // staged arithmetic results are stored in reverse order.
      (6, dst, receiver, key, _)
        if dst < base
          && receiver < base
          && existing(key)
          && next + 1 == end
          && pc >= 2
          && matches!(self.ins(pc - 1), Some((9, _, _, high, _)) if high == base + 1)
          && matches!(self.ins(pc - 2), Some((12..=17, into, ..)) if into == base + 1) =>
      {
        Some(base)
      }
      (31 | 33 | 35, ..) => Some(base),
      (1 | 3, dst, ..) if dst == base => Some(base),
      _ => None,
    }
  }
  // With more values than targets Lua evaluates the entire expression
  // list in consecutive slots, then stores only the assigned prefix.
  pub(super) fn retain_discarded_assignment_values(
    &self,
    pc: usize,
    end: usize,
    body: &mut Vec<Stmt>,
    stmt: &mut Stmt,
  ) -> Option<()> {
    let Stmt::Set(to, from) = stmt else {
      return None;
    };
    let ([target @ (Expr::Global(_) | Expr::Up(_) | Expr::Field(..))], [Expr::Reg(base)]) =
      (to.as_slice(), from.as_slice())
    else {
      return None;
    };
    if let Some((start, target, values)) =
      self.discarded_call_after_constructor(pc, end, body, target, *base)
    {
      body.truncate(start);
      *to = vec![target];
      *from = values;
      return Some(());
    }
    let (_, last, ..) = self.ins(pc.checked_sub(1)?)?;
    if last <= *base || target.reads() & !Registers::below(*base) != Registers::EMPTY {
      return None;
    }
    let count = last - *base + 1;
    let first = pc.checked_sub(count)?;
    let previous = body.len().checked_sub(count)?;
    let next = pc + 1;
    if next >= end
      || !matches!(self.ins(next),
        Some((4..=6 | 10 | 11, allocation, ..)) if allocation <= *base
      )
      || (self.live_at(next) | self.captured_at(pc)) & range(*base, last + 1) != Registers::EMPTY
    {
      return None;
    }
    let mut values = Vec::with_capacity(count);
    for (offset, producer) in body[previous..].iter().enumerate() {
      let register = *base + offset;
      let (op, a, b, c, _) = self.ins(first + offset)?;
      if a != register || !(matches!(op, 0 | 1 | 4..=6) || op == 2 && c == 0 || op == 3 && a == b) {
        return None;
      }
      let Stmt::Set(lhs, rhs) = producer else {
        return None;
      };
      let ([Expr::Reg(dst)], [value]) = (lhs.as_slice(), rhs.as_slice()) else {
        return None;
      };
      if *dst != register || value.reads() & !Registers::below(*base) != Registers::EMPTY {
        return None;
      }
      values.push(value.clone());
    }
    if self.has_external_entry(first, pc + 1) {
      return None;
    }
    body.truncate(previous);
    *from = values;
    Some(())
  }

  fn discarded_call_after_constructor(
    &self,
    pc: usize,
    end: usize,
    body: &[Stmt],
    target: &Expr,
    base: usize,
  ) -> Option<(usize, Expr, Vec<Expr>)> {
    let Expr::Field(receiver, key) = target else {
      return None;
    };
    let (Expr::Reg(receiver), Expr::K(_)) = (receiver.as_ref(), key.as_ref()) else {
      return None;
    };
    let captured = self.captured_at(pc);
    let frame = !Registers::below(*receiver);
    if *receiver + 1 != base
      || pc + 1 >= end
      || !matches!(self.ins(pc.checked_sub(1)?), Some((28, call, _, 1, _)) if call == base + 1)
      || self.assignment_reuse_base(pc + 1, end, false) != Some(*receiver)
      || (self.live_at(pc + 1) | captured) & frame != Registers::EMPTY
    {
      return None;
    }
    let table = body
      .iter()
      .rposition(|stmt| stmt.table_destination() == Some(base))?;
    let start = table.checked_sub(1)?;
    let first = (pc.saturating_sub(32)..pc)
      .rev()
      .find(|&at| matches!(self.ins(at), Some((10, dst, ..)) if dst == base))?
      .checked_sub(1)?;
    let [Stmt::Set(to, from), setup @ .., Stmt::Call {
      base: call,
      expression,
    }] = &body[start..]
    else {
      return None;
    };
    let ([Expr::Reg(dst)], [global @ Expr::Global(name)]) = (to.as_slice(), from.as_slice()) else {
      return None;
    };
    if dst != receiver
      || *call != base + 1
      || !matches!(self.ins(first), Some((5, dst, _, _, bx)) if dst == *receiver && bx == *name)
      || self.has_external_entry(first, pc + 1)
    {
      return None;
    }
    // Fold the table and call together to preserve the evaluation of both
    // RHS expressions before the target field is written.
    let mut setup = setup
      .iter()
      .map(|stmt| match stmt {
        Stmt::Set(to, from) => Some(Stmt::Set(to.clone(), from.clone())),
        Stmt::List(slot, offset, values) => Some(Stmt::List(*slot, *offset, values.clone())),
        _ => None,
      })
      .collect::<Option<Vec<_>>>()?;
    setup.push(Stmt::Return {
      base: None,
      values: vec![Expr::Reg(base), expression.clone()],
    });
    crate::simplify::block(
      &mut setup,
      &self.f.constants,
      captured,
      Registers::below(base),
      self.optimization,
      false,
      false,
    );
    let [Stmt::Return { values, .. }] = setup.as_mut_slice() else {
      return None;
    };
    if !matches!(values.as_slice(), [Expr::Table { base: table, remaining_records: 0, .. }, Expr::Call(..) | Expr::Method(..)] if *table == base)
      || values
        .iter()
        .any(|value| value.reads() & frame != Registers::EMPTY)
    {
      return None;
    }
    let target = Expr::Field(Box::new(global.clone()), key.clone());
    let references = self.first_constant_references();
    crate::simplify::assignment_constants_in_order(
      &body[..start],
      std::slice::from_ref(&target),
      values,
      &self.f.constants,
      |index| references.get(index).is_some_and(|&pc| pc < first),
    )
    .then(|| (start, target, std::mem::take(values)))
  }
}

//! Recover assignment windows from their operand origins and register uses.
mod order;

pub(super) use order::AnalyzeStoredValueOrder;

use super::origins::{OperandGroup, StatementOrigins};
use super::{regs, Expr, Lift, OptimizationLevel, Stmt};
use crate::bytecode::{Capture, Operation};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{range, slot, Registers};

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
    let Some(frame) = (AnalyzeAssignmentFrame {
      lift: self,
      pc,
      end,
    })
    .analyze(next) else {
      return;
    };
    if frame.reused {
      self.retain_ordered_store_operands(body, origins, frame.base, next);
    }
    if let Some(rewrite) = (PlanParallelAssignment {
      lift: self,
      frame,
      pc,
      next,
    })
    .plan((body, origins))
    {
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
    let (following, reads, constant_stores) = lift.assignment_successor(next, end);
    let eligible = |base: &usize| reads & !Registers::below(*base) == Registers::EMPTY;
    let reused = (following < end)
      .then(|| {
        // A following assignment can prepare a field operand at the same
        // base even when no statements separate the two operand windows.
        lift
          .assignment_reuse_base(following, end, false)
          .or_else(|| lift.prepared_assignment_base(following, end))
          .or_else(|| lift.guarded_assignment_reuse_base(following, end))
          .or_else(|| lift.closure_reuse_base(following, end))
      })
      .flatten()
      .filter(eligible);
    if let Some(base) = reused {
      return Some(AssignmentFrame { base, reused: true });
    }
    // Even without another allocation, the last store can consume a
    // staged register. Check its base and the intervening reads.
    let base = constant_stores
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
  fn closure_reuse_base(&self, pc: usize, end: usize) -> Option<usize> {
    let instruction = self.graph.lift(pc).ok()?;
    let Operation::Closure {
      target, bindings, ..
    } = instruction.operation
    else {
      return None;
    };
    // The closure can start a new frame when it only captures bindings
    // below that frame. Liveness at the stores checks for surviving results.
    (instruction.end <= end
      && bindings.iter().all(|binding| match binding {
        Ok(Capture::Local(register)) => register < target,
        Ok(Capture::Up(_)) => true,
        Err(_) => false,
      }))
    .then_some(target)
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
    let at_entry = origins.starts_at_function_entry() && frame.base >= incoming;
    let (start, statement) = crate::simplify::parallel_assignment(
      body,
      frame.base,
      at_entry,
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
        (frame.reused || lift.reversed_assignment_names(first, next))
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
      .or_else(|| self.prepared_assignment_base(start, stop))?;
    let existing = |operand| operand < base || operand >= 256;
    (if op == 26 {
      tested < base
    } else {
      existing(left) && existing(right)
    })
    .then_some(base)
  }
  pub(super) fn assignment_successor(
    &self,
    mut next: usize,
    end: usize,
  ) -> (usize, Registers, bool) {
    let mut reads = Registers::EMPTY;
    let mut constant_stores = true;
    let limit = end.min(next + 32);
    // These stores can run between two operand frames without allocating.
    // Remember their operands to rule out reuse across a live temporary.
    while next < limit {
      match self.ins(next) {
        Some((7 | 8, value, ..)) => {
          reads |= slot(value);
          constant_stores = false;
        }
        Some((9, table, key, value, _)) => {
          reads |= slot(table) | slot(key) | slot(value);
          constant_stores &= value >= 256;
        }
        _ => break,
      }
      next += 1;
    }
    (next, reads, constant_stores)
  }
  pub(super) fn nil_store_reuses_top_slot(&self, pc: usize, end: usize, last: usize) -> bool {
    let following = pc + 2;
    (following < end)
      && matches!(self.ins(pc + 1), Some((7 | 8, source, ..)) if source == last)
      && self.assignment_reuse_base(following, end, false) == Some(last)
      && !self.captured_at(pc).contains(last)
      && !self.live_at(following).contains(last)
      && !self.has_external_entry(pc, following + 1)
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
      (31 | 33 | 35, ..) => Some(base),
      (1 | 3, dst, ..) if dst == base => Some(base),
      _ => None,
    }
  }
  fn reversed_assignment_names(&self, start: usize, end: usize) -> bool {
    // The parser visits the targets from left to right, interning names
    // and numbering upvalues before the compiler emits the reversed stores.
    let references = self.first_references();
    let mut constant = None;
    let mut upvalue = None;
    for pc in start..end {
      let (index, first, previous) = match self.ins(pc) {
        Some((7, _, _, _, name)) => (name, &references.constants, &mut constant),
        Some((9, _, key @ 256.., _, _)) => (key - 256, &references.constants, &mut constant),
        Some((8, _, index, _, _)) => (index, &references.upvalues, &mut upvalue),
        _ => continue,
      };
      if first.get(index) == Some(&pc) {
        if previous.is_some_and(|higher| higher > index) {
          return true;
        }
        *previous = Some(index);
      }
    }
    false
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
}

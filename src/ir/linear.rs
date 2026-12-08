//! Lift instructions that compute values or write to a destination.
use super::assignments::AnalyzeStoredValueOrder;
use super::local_layout::{
  AnalyzeArithmeticOperandBinding, AnalyzeFieldReceiver, AnalyzeStoredBinding,
  AnalyzeStoredFieldKey,
};
use super::lowering::RegionBounds;
use super::{binary, retain_local_operand, Expr, Lift, Stmt, UnaryOp};
use crate::bytecode::{Arithmetic, Operand, RegisterValue, Store, Unary};
use crate::func::Constant;
use crate::pass::Analyze;
use crate::registers::{range, Registers};
use crate::source::OptimizationLevel;
use Expr::{Reg, K};

pub(super) fn field(t: Expr, k: Expr) -> Expr {
  Expr::Field(Box::new(t), Box::new(k))
}

enum FieldArithmetic {
  Temporaries,
  ResultLocal,
}

impl Lift<'_> {
  pub(super) fn lift_register_load(
    &self,
    destination: usize,
    value: RegisterValue,
    pc: usize,
    bounds: &RegionBounds,
  ) -> Option<Stmt> {
    let value = match value {
      RegisterValue::Copy(source) => {
        // The constructor allocates its table before evaluating list
        // fields. A copy from below that slot reads an enclosing local.
        let list_temporary = source < destination
          && self
            .list_batch_for_copy(pc, destination)
            .is_some_and(|batch| {
              self.optimization != OptimizationLevel::Roundtrip || source >= batch.table
            });
        // A field fallback can finish in a temporary before the arm
        // copies it out. Keep that slot so the test stays in place.
        let staged_choice = self.optimization == OptimizationLevel::Roundtrip
          && destination < source
          && pc + 1 == bounds.end
          && pc >= bounds.start + 4
          && matches!(self.ins(pc - 4), Some((6, into, ..)) if into == source)
          && matches!(self.ins(pc - 3), Some((26, tested, _, 1, _)) if tested == source)
          && self.plain_jump_target(pc - 2) == Some(pc)
          && matches!(self.ins(pc - 1), Some((1, into, ..)) if into == source)
          && !self.has_external_entry(pc - 4, pc + 1);
        let staged_negation = self.optimization == OptimizationLevel::Roundtrip
          && destination < source
          && matches!(pc.checked_sub(1).and_then(|at| self.ins(at)),
            Some((19, into, from, ..)) if into == source && from == destination)
          && matches!(self.ins(pc + 1), Some((31, controls, ..)) if controls > source)
          && !self.has_external_entry(pc.saturating_sub(1), pc + 1);
        if staged_choice || staged_negation {
          Expr::RetainedLocal(source)
        } else if list_temporary {
          Reg(source)
        } else {
          retain_local_operand(source, destination)
        }
      }
      RegisterValue::Constant(index) => K(index),
      RegisterValue::Boolean(value) => Expr::Bool(value),
      RegisterValue::Upvalue(index) => Expr::Up(index),
      RegisterValue::Global(index) => Expr::Global(index),
      RegisterValue::Field { table, key } => self.load_field(pc, bounds, destination, table, key),
      RegisterValue::Arithmetic {
        operator,
        left,
        right,
      } => self.arithmetic_operand(pc, bounds, destination, operator, left, right),
      RegisterValue::Unary { operator, register } => {
        let operator = match operator {
          Unary::Minus => UnaryOp::Minus,
          Unary::Not if self.optimization == OptimizationLevel::Roundtrip => {
            UnaryOp::MaterializedNot
          }
          Unary::Not => UnaryOp::Not,
          Unary::Length => UnaryOp::Length,
        };
        Expr::Unary(
          operator,
          Box::new(retain_local_operand(register, destination)),
        )
      }
      RegisterValue::Concat { first, last } if first < last => {
        (first..last).rev().fold(Reg(last), |right, register| {
          binary("..", Reg(register), right)
        })
      }
      RegisterValue::Concat { .. } => return None,
    };
    Some(Stmt::Set(vec![Reg(destination)], vec![value]))
  }

  fn load_field(&self, pc: usize, bounds: &RegionBounds, a: usize, b: usize, key: Operand) -> Expr {
    let receiver = AnalyzeFieldReceiver {
      start: bounds.start,
      pc,
      end: bounds.end,
    };
    let table = if receiver.analyze((self, a, b)) {
      Expr::RetainedLocal(b)
    } else {
      retain_local_operand(b, a)
    };
    let key = match key {
      Operand::Register(slot)
        if a < slot && b < slot && self.call_key_reserves_slot(pc, bounds.end, slot) =>
      {
        Expr::RetainedLocal(slot)
      }
      _ => retain_local_operand(key.encoded(), a),
    };
    field(table, key)
  }

  pub(super) fn lift_store(
    &self,
    store: Store,
    pc: usize,
    bounds: &RegionBounds,
    body: &[Stmt],
    value_start: Option<usize>,
  ) -> Stmt {
    let RegionBounds { start, end, .. } = *bounds;
    let binding = AnalyzeStoredBinding { pc, end };
    let stored_binding = binding.analyze((self, body));
    let assigned_call = self.assigned_call_result_before_store(pc, store);
    let ordered_value = AnalyzeStoredValueOrder {
      start,
      store_pc: pc,
      value_start,
    }
    .analyze((self, store, body));
    match store {
      Store::Global {
        name: bx,
        source: a,
      } => {
        let value =
          if stored_binding == Some(a) || assigned_call == Some(a) || ordered_value == Some(a) {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
        Stmt::Set(vec![Expr::Global(bx)], vec![value])
      }
      Store::Upvalue {
        index: b,
        source: a,
      } => {
        let value =
          if stored_binding == Some(a) || assigned_call == Some(a) || ordered_value == Some(a) {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
        Stmt::Set(vec![Expr::Up(b)], vec![value])
      }
      Store::Field {
        table: a,
        key,
        value,
      } => {
        let (b, c) = (key.encoded(), value.encoded());
        let before_method = self.optimization == OptimizationLevel::Roundtrip
          && pc
            .checked_sub(1)
            .and_then(|prev| self.ins(prev))
            .is_some_and(|(op, dest, _, _, _)| op == 6 && dest == a)
          && matches!(self.ins(pc + 1), Some((11, base, receiver, _, _)) if base == a + 1 && receiver < a);
        // The guard's branch still allocates above the field receiver.
        let before_guard = self.optimization == OptimizationLevel::Roundtrip
          && b >= 256
          && c == a + 1
          && pc >= 3
          && matches!(self.ins(pc - 3), Some((28, base, _, 2, _)) if base == a)
          && matches!(self.ins(pc - 2), Some((4 | 5, base, ..)) if base == c)
          && matches!(self.ins(pc - 1), Some((28, base, 1, 2, _)) if base == c)
          && matches!(self.ins(pc + 1), Some((23..=26, ..)))
          && matches!(self.ins(pc + 2), Some((22, ..)))
          && self.branch_value_base(pc + 1) == Some(a + 1);
        let receiver = if before_method
          || before_guard
          || stored_binding == Some(a)
          || assigned_call == Some(a)
          || self.retains_assigned_field_receiver(pc, a, c)
          || self.retains_constructor_receiver(body, a, pc, end)
          || binding.retains_receiver(self, body, a)
        {
          Expr::RetainedLocal(a)
        } else {
          Reg(a)
        };
        let key = if stored_binding == Some(b)
          || assigned_call == Some(b)
          || self.retains_key_before_next_store(pc, a, b, c)
          || (AnalyzeStoredFieldKey { pc, end }).analyze((self, body, store))
        {
          Expr::RetainedLocal(b)
        } else {
          retain_local_operand(b, a)
        };
        // The first declaration after a close can reuse that slot. Keep
        // the declaration if the following guard still allocates above it.
        let table_after_close = self.optimization == OptimizationLevel::Roundtrip
          && a < c
          && c < 256
          && b >= 256
          && pc >= 2
          && matches!(self.ins(pc - 2), Some((35, closed, ..)) if closed == c)
          && matches!(self.ins(pc - 1), Some((10, dst, 0, 0, _)) if dst == c)
          && matches!(self.ins(pc + 1), Some((23..=26, ..)))
          && matches!(self.ins(pc + 2), Some((22, ..)))
          && self.branch_value_base(pc + 1) == Some(c + 1);
        // A constructor can move into a local before the field store.
        // The next expression still allocates above that binding.
        let assigned_record = self.optimization == OptimizationLevel::Roundtrip
          && a < c
          && matches!(pc.checked_sub(1).and_then(|at| self.ins(at)),
            Some((0, into, from, ..)) if into == c && from == c + 1)
          && body.split_last().is_some_and(|(_, prefix)| {
            super::constructors::remaining_record_fields(prefix, c + 1).is_some()
          })
          && self.prepared_value_base(pc + 1, end) == Some(c + 1);
        let value = if table_after_close
          || assigned_record
          || stored_binding == Some(c)
          || assigned_call == Some(c)
          || ordered_value == Some(c)
          || self.retain_field_read_before_next_store(pc, a, c)
          || pc.checked_sub(1).is_some_and(|arithmetic| {
            matches!(
              self.field_arithmetic(arithmetic, start, end),
              Some(FieldArithmetic::ResultLocal)
            )
          }) {
          Expr::RetainedLocal(c)
        } else {
          retain_local_operand(c, a)
        };
        Stmt::Set(vec![field(receiver, key)], vec![value])
      }
    }
  }

  pub(super) fn fold_field_before_reused_call(
    &self,
    pc: usize,
    next: usize,
    body: &mut Vec<Stmt>,
    statement: &mut Stmt,
  ) -> Option<()> {
    if self
      .fold_negated_field_update(pc, next, body, statement)
      .is_some()
    {
      return Some(());
    }
    let (9, table, key, value, _) = self.ins(pc)? else {
      return None;
    };
    let start = pc.checked_sub(3)?;
    if self.optimization != OptimizationLevel::Roundtrip
      || value != table + 1
      || key < 256
      || !matches!(self.ins(start), Some((4, into, ..)) if into == table)
      || !matches!(self.ins(start + 1), Some((5, into, ..)) if into == value)
      || !matches!(self.ins(start + 2), Some((6, into, receiver, key, _))
        if into == value && receiver == value && key >= 256)
      || !matches!(self.ins(next), Some((4 | 5, into, ..)) if into == table)
      || !matches!(self.ins(next + 1), Some((28, callee, 1, 1, _)) if callee == table)
      || (self.live_at(next) | self.captured_at(start)) & range(table, value + 1)
        != Registers::EMPTY
      || self.has_external_entry(start, next)
    {
      return None;
    }
    let before = body.len().checked_sub(3)?;
    let [Stmt::Set(up, upvalue), Stmt::Set(global, global_value), Stmt::Set(out, field_value)] =
      &body[before..]
    else {
      return None;
    };
    let ([Reg(table_slot)], [upvalue @ Expr::Up(_)]) = (up.as_slice(), upvalue.as_slice()) else {
      return None;
    };
    let ([Reg(global_slot)], [global_value @ Expr::Global(_)]) =
      (global.as_slice(), global_value.as_slice())
    else {
      return None;
    };
    let ([Reg(field_slot)], [Expr::Field(receiver, member)]) =
      (out.as_slice(), field_value.as_slice())
    else {
      return None;
    };
    if *table_slot != table
      || *global_slot != value
      || *field_slot != value
      || !matches!(receiver.as_ref(), Reg(slot) if *slot == value)
    {
      return None;
    }
    let target = field(upvalue.clone(), K(key - 256));
    let operand = field(global_value.clone(), member.as_ref().clone());
    let references = self.first_constant_references();
    if !crate::simplify::assignment_constants_in_order(
      &body[..before],
      std::slice::from_ref(&target),
      std::slice::from_ref(&operand),
      &self.f.constants,
      |index| references.get(index).is_some_and(|&pc| pc < start),
    ) {
      return None;
    }
    body.truncate(before);
    *statement = Stmt::Set(vec![target], vec![operand]);
    Some(())
  }

  fn fold_negated_field_update(
    &self,
    pc: usize,
    next: usize,
    body: &mut Vec<Stmt>,
    statement: &mut Stmt,
  ) -> Option<()> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (9, table, key, value, _) = self.ins(pc)? else {
      return None;
    };
    let start = pc.checked_sub(4)?;
    let (5, target, _, _, global) = self.ins(start)? else {
      return None;
    };
    if target != table
      || key < 256
      || value != table + 1
      || !matches!(self.ins(start+1),Some((5,dst,_,_,same)) if dst==value && same==global)
      || !matches!(self.ins(start+2),Some((6,dst,receiver,member,_)) if dst==value && receiver==value && member==key)
      || !matches!(self.ins(start+3),Some((19,dst,from,..)) if dst==value && from==value)
      || !matches!(self.ins(next),Some((5,dst,..)) if dst==table)
      || (self.live_at(next) | self.captured_at(start)) & range(table, value + 1)
        != Registers::EMPTY
      || self.has_external_entry(start, next)
    {
      return None;
    }
    let at = body.len().checked_sub(4)?;
    let [Stmt::Set(lhs, v1), Stmt::Set(rhs, v2), Stmt::Set(load, read), Stmt::Set(to, inverse)] =
      &body[at..]
    else {
      return None;
    };
    if lhs.as_slice() != [Reg(table)]
      || rhs.as_slice() != [Reg(value)]
      || load.as_slice() != [Reg(value)]
      || to.as_slice() != [Reg(value)]
      || v1.as_slice() != [Expr::Global(global)]
      || v2.as_slice() != [Expr::Global(global)]
      || read.as_slice() != [field(Reg(value), K(key - 256))]
      || !matches!(inverse.as_slice(),[Expr::Unary(UnaryOp::MaterializedNot,operand)] if operand.as_ref()==&Reg(value))
    {
      return None;
    }
    let member = field(Expr::Global(global), K(key - 256));
    *statement = Stmt::Set(
      vec![member.clone()],
      vec![Expr::Unary(UnaryOp::MaterializedNot, Box::new(member))],
    );
    body.truncate(at);
    Some(())
  }

  fn arithmetic_operand(
    &self,
    pc: usize,
    bounds: &RegionBounds,
    a: usize,
    operator: Arithmetic,
    left: Operand,
    right: Operand,
  ) -> Expr {
    let RegionBounds { start, end, .. } = *bounds;
    let (b, c) = (left.encoded(), right.encoded());
    let layout = self.field_arithmetic(pc, start, end);
    // A numeric literal that fits in RK would be encoded directly as
    // an arithmetic operand. LOADK into the result slot followed by
    // a self-read preserves a separate initializer and assignment.
    let initializes_result = self.optimization == OptimizationLevel::Roundtrip
      && pc > start
      && ((b == a && c >= 256) || (c == a && b >= 256))
      && matches!(self.ins(pc - 1), Some((1, dst, _, _, constant))
        if dst == a && constant < 256
          && matches!(self.f.constants.get(constant), Some(Constant::Number(_))))
      && !self.enters_span_after_start(pc - 1, pc);
    let guard_result = a + 1;
    let initialized_before_guard = self.optimization == OptimizationLevel::Roundtrip
      && ((b == a && c == guard_result) || (c == a && b == guard_result))
      && matches!(pc.checked_sub(3).and_then(|at| self.ins(at)),
        Some((26, tested, _, 1, _)) if tested == guard_result)
      && (pc.saturating_sub(super::guards::MAX_GUARD_SETUP)..pc)
        .rev()
        .find(|&at| matches!(self.ins(at), Some((1, into, ..)) if into == a))
        .is_some_and(|at| self.guarded_arithmetic_reads_initializer(at, pc + 1, a));
    // The next literal is live and its guard allocates above it.
    // The preceding result therefore still occupies its own slot.
    let held_guard_result = initialized_before_guard
      && matches!(self.ins(pc + 1), Some((1, into, ..)) if into == guard_result + 1)
      && matches!(self.ins(pc + 2), Some((4..=6, into, ..)) if into == guard_result + 2)
      && self.live_at(pc + 2).contains(guard_result + 1)
      && !self.has_external_entry(pc, pc + 3);
    // A computation in a higher temporary can assign back to a local
    // before a second expression reads it into a lower destination.
    let reassigned = if self.optimization == OptimizationLevel::Roundtrip && pc >= start + 2 {
      self
        .local_arithmetic_reassignment(pc - 1)
        .filter(|&local| local > a)
    } else {
      None
    };
    let binding = AnalyzeArithmeticOperandBinding { start, pc, end };
    let operand = |slot| {
      if ((initializes_result
        || initialized_before_guard
        || matches!(layout, Some(FieldArithmetic::ResultLocal)))
        && slot == a)
        || held_guard_result && slot == guard_result
        || reassigned == Some(slot)
        || binding.analyze((self, a, slot))
      {
        Expr::RetainedLocal(slot)
      } else {
        retain_local_operand(slot, a)
      }
    };
    Expr::Binary(
      operator.symbol(),
      Box::new(operand(b)),
      Box::new(operand(c)),
      matches!(layout, Some(FieldArithmetic::Temporaries)).then_some(a),
    )
  }

  fn field_arithmetic(&self, pc: usize, start: usize, end: usize) -> Option<FieldArithmetic> {
    let (12..=17, base, left, right, _) = self.ins(pc)? else {
      return None;
    };
    let setup = pc.checked_sub(3)?;
    if setup < start || pc + 1 >= end || left != base || right <= base || right >= 256 {
      return None;
    }
    let (6, loaded, receiver, key, _) = self.ins(setup)? else {
      return None;
    };
    if loaded != base
      || receiver >= base
      || key < 256
      || !matches!(self.ins(setup + 1), Some((4 | 5, dst, ..)) if dst == right)
      || !matches!(self.ins(setup + 2), Some((6, dst, table, member, _))
        if dst == right && table == right && member >= 256)
      || !matches!(self.ins(pc + 1), Some((9, table, member, value, _))
        if table == receiver && member == key && value == base)
    {
      return None;
    }
    // Both arithmetic operands occupy the slots just used by the field
    // results. Otherwise a call may have reserved both as result locals.
    if right == base + 1 {
      return Some(FieldArithmetic::Temporaries);
    }
    let count = right - base;
    let call = setup.checked_sub(count + 1)?;
    (call >= start
      && matches!(self.ins(call), Some((28, result, _, results, _))
        if result == base && results == count + 1)
      && (call + 1..setup).rev().zip(base..right).all(|(pc, slot)| {
        matches!(self.ins(pc), Some((9, table, member, value, _))
          if table < base && member >= 256 && value == slot)
      }))
    .then_some(FieldArithmetic::ResultLocal)
  }
}

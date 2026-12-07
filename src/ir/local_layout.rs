//! Preserve local allocation evidence carried by literal initializers.
use super::{CloseKind, Expr, Lift, LocalScopeEnd, Stmt};
use crate::bytecode::{BlockInstruction, Exit, Operation, RegisterValue};
use crate::registers::{slot, Registers};
use crate::source::OptimizationLevel;

enum InitializerLayout {
  Ordinary,
  RetainValue,
  EndBeforeReuse(usize),
}

impl Lift<'_> {
  pub(super) fn preserve_initializer_layout(
    &self,
    instruction: &BlockInstruction<'_>,
    end: usize,
    statement: Stmt,
  ) -> Stmt {
    if self.optimization != OptimizationLevel::Roundtrip {
      return statement;
    }
    match self.initializer_layout(instruction, end) {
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

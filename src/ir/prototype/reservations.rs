//! Recover register reservations left by initializers and parallel copies.

use super::super::frames::{
  AnalyzeEntryBranchFrame, AnalyzeEntryGuardFrame, AnalyzeInitializerFrame,
};
use crate::bytecode::{Arity, Exit, Operand, Operation, RegisterValue, Store, Test};
use crate::ir::{Expr, Lift, LocalScopeEnd, Stmt};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{range, slot, Registers};
use crate::simplify::{
  captures_reusing_branch_slots, count_scoped_nil, scope_initializers, RecoverLiteralFrameScopes,
  RecoverTableFrameScopes, ScopeReservations,
};
use crate::source::OptimizationLevel;

mod nil_operands;

use nil_operands::AnalyzeNilOperands;

pub(super) struct NilReservations {
  implicit: Registers,
  explicit: Registers,
  writes: [usize; 256],
}

pub(super) struct AnalyzeEntryNilAfterPrefix;

impl Analyze<&Lift<'_>> for AnalyzeEntryNilAfterPrefix {
  type Facts = Option<usize>;

  fn analyze(&self, lift: &Lift<'_>) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip || lift.f.signature[2] != 0 {
      return None;
    }
    let parameters = usize::from(lift.f.signature[1]);
    let prefix = comparison_prefix(lift);
    if prefix == 0 {
      return entry_nil_after_parameter_copies(lift, parameters)
        .or_else(|| entry_nil_after_parameter_setup(lift, parameters));
    }
    entry_nil_before_clear(lift, parameters, prefix)
      .or_else(|| AnalyzeEntryBranchFrame.analyze((lift, 0)))
      .or_else(|| AnalyzeEntryGuardFrame.analyze((lift, 0)))
  }
}

fn entry_nil_after_parameter_copies(lift: &Lift<'_>, parameters: usize) -> Option<usize> {
  let mut next_local = parameters;
  let mut pc = 0;
  while let Ok(instruction) = lift.graph.lift(pc) {
    if instruction.exit != Exit::Next
      || !matches!(instruction.operation,
        Operation::Load { destination, value: RegisterValue::Copy(source) }
          if destination == next_local && source < parameters)
    {
      break;
    }
    pc = instruction.end;
    next_local += 1;
  }
  if pc == 0 || lift.f.initial_write_base(pc)? <= next_local {
    return None;
  }
  // An entry declaration can reserve an entire nil group before the
  // parameter copies. A later initializer above the copies exposes the gap.
  let end = lift.f.code.len();
  (AnalyzeInitializerFrame { end })
    .analyze((lift, pc))
    .filter(|_| !lift.has_external_entry(0, pc + 1))
}

fn entry_nil_before_clear(lift: &Lift<'_>, parameters: usize, prefix: usize) -> Option<usize> {
  let input = |operand| match operand {
    Operand::Register(register) => register < parameters,
    Operand::Constant(index) => index < lift.f.constants.len(),
  };
  let stack = usize::from(lift.f.signature[3]);
  let clear = lift.graph.lift(prefix).ok()?;
  let Operation::Clear { first, last } = clear.operation else {
    return None;
  };
  if first <= parameters || first > last || last >= stack {
    return None;
  }
  for pc in (0..prefix).step_by(2) {
    let test = lift.graph.lift(pc).ok()?;
    let reads_inputs = match test.operation {
      Operation::Test(Test::Compare { left, right, .. }) => input(left) && input(right),
      Operation::Test(Test::Truth { register, .. }) => register < parameters,
      _ => false,
    };
    let jump = lift.graph.lift(pc + 1).ok()?;
    if !reads_inputs
      || !matches!(jump.exit, Exit::Jump(target)
          if target > jump.pc && lift.graph.at(target).is_some())
    {
      return None;
    }
  }
  // The guard emitted only tests of incoming values. Any locals below
  // this first clear had to reserve their slots before the guard.
  Some(first)
}

fn entry_nil_after_parameter_setup(lift: &Lift<'_>, parameters: usize) -> Option<usize> {
  let non_parameters = !Registers::below(parameters);
  let mut pc = 0;
  loop {
    let instruction = lift.graph.lift(pc).ok()?;
    if matches!(instruction.operation, Operation::Test(_)) {
      return AnalyzeEntryBranchFrame
        .analyze((lift, pc))
        .or_else(|| AnalyzeEntryGuardFrame.analyze((lift, pc)));
    }
    let flow = lift.graph.at(pc)?.flow;
    let [Some((next, writes)), None] = flow.successors else {
      return None;
    };
    if instruction.exit != Exit::Next {
      return None;
    }
    if !matches!(
      instruction.operation,
      Operation::Load { .. } | Operation::Clear { .. } | Operation::Store(_)
    ) || (flow.reads | writes) & non_parameters != Registers::EMPTY
    {
      // In-place operations on the parameters leave the initial nil
      // slots untouched until the first write above the input frame.
      let base = lift.f.initial_write_base(pc)?;
      let stack = usize::from(lift.f.signature[3]);
      return (pc != 0 && (parameters + 1..stack).contains(&base)).then_some(base);
    }
    pc = next;
  }
}

pub(super) struct ReleaseEntryLocals;

struct PlanEntryScopeExits;

struct EntryScopeExit {
  end: usize,
  locals: Registers,
}

impl Plan<(&[Stmt], Registers)> for PlanEntryScopeExits {
  type Output = Vec<EntryScopeExit>;

  fn plan(&self, (body, mut entry): (&[Stmt], Registers)) -> Self::Output {
    if entry == Registers::EMPTY {
      return Vec::new();
    }
    let future = body.iter().rev().scan(Registers::EMPTY, |used, statement| {
      *used |= statement.free_registers();
      Some(*used)
    });
    let future: Vec<_> = future.collect();
    let mut exits = Vec::new();
    for (index, (statement, used)) in body
      .iter()
      .zip(future.into_iter().rev())
      .enumerate()
      .skip(1)
    {
      let Some(base) = leading_operand_frame(statement) else {
        continue;
      };
      let reused = !Registers::below(base);
      let released = entry & reused;
      // A call or iterator allocates above the active locals. An earlier
      // binding in that frame can end here if the remaining code only
      // uses slots below it or introduces a new lexical scope for them.
      if released != Registers::EMPTY && used & reused == Registers::EMPTY {
        exits.push(EntryScopeExit {
          end: index,
          locals: released,
        });
        entry &= !released;
      }
    }
    exits
  }
}

impl Transform<(&mut Vec<Stmt>, &mut Registers)> for ReleaseEntryLocals {
  type Output = ();

  fn apply(&self, (body, entry): (&mut Vec<Stmt>, &mut Registers)) {
    let exits = PlanEntryScopeExits.plan((body.as_slice(), *entry));
    if exits.is_empty() {
      return;
    }
    let mut statements = std::mem::take(body).into_iter();
    let mut previous = 0;
    for EntryScopeExit { end, locals } in exits {
      body.extend(statements.by_ref().take(end - previous));
      let scope = Stmt::Locals(locals, std::mem::take(body), LocalScopeEnd::BeforeReuse);
      body.push(scope);
      previous = end;
      *entry &= !locals;
    }
    body.extend(statements);
  }
}

fn leading_operand_frame(statement: &Stmt) -> Option<usize> {
  match statement {
    Stmt::Call { base, .. } => Some(*base),
    Stmt::For(first, ..) | Stmt::Each(first, ..) => first.checked_sub(3),
    Stmt::If(Expr::Reg(_) | Expr::RetainedLocal(_), yes, no) => {
      // The test uses an existing local. Inspect the first allocation
      // only when every nonempty arm agrees on its base.
      let mut arms = [yes.first(), no.first()].into_iter().flatten();
      let base = leading_operand_frame(arms.next()?)?;
      arms
        .all(|statement| leading_operand_frame(statement) == Some(base))
        .then_some(base)
    }
    _ => None,
  }
}

pub(super) struct AnalyzeNilReservations<'lift, 'code> {
  pub lift: &'lift Lift<'code>,
  pub incoming: usize,
  pub entry_after_prefix: Option<usize>,
}

impl Analyze<&[Stmt]> for AnalyzeNilReservations<'_, '_> {
  type Facts = NilReservations;

  fn analyze(&self, body: &[Stmt]) -> Self::Facts {
    let Self {
      lift,
      incoming,
      entry_after_prefix,
    } = *self;
    let prefix = comparison_prefix(lift);
    let entry_base = if prefix == 0 {
      lift.entry_assignment_base
    } else {
      None
    };
    let entry = range(
      incoming,
      entry_base
        .or(entry_after_prefix)
        .or_else(|| lift.f.initial_write_base(prefix))
        .unwrap_or(incoming),
    );
    let missing_entry = if prefix == 0 {
      Registers::EMPTY
    } else {
      body
        .iter()
        .fold(entry, |missing, stmt| missing & !stmt.free_registers())
    };
    let mut result = NilReservations {
      implicit: entry,
      explicit: Registers::EMPTY,
      writes: [0; 256],
    };
    for (pc, _) in lift.graph.iter() {
      let Ok(instruction) = lift.graph.lift(pc) else {
        continue;
      };
      match instruction.operation {
        Operation::Clear { first, last } => {
          if lift.assignment_nils.contains(&pc)
            || AnalyzeNilOperands.analyze((lift, pc, first..=last))
            || nil_passed_to_consumer(lift, instruction.end, first, last)
          {
            continue;
          }
          if let Some(writes) = result.writes.get_mut(first..=last.min(255)) {
            writes.iter_mut().for_each(|count| *count += 1);
          }
          result.explicit |= range(first, last + 1);
        }
        // Propagation can leave the move's source as the only remaining read.
        Operation::Load {
          destination,
          value: RegisterValue::Copy(source),
        } if missing_entry.contains(destination) => result.implicit |= slot(source),
        _ => {}
      }
    }
    result
  }
}

impl NilReservations {
  fn reusable_slots(&self, body: &[Stmt]) -> Registers {
    if self.explicit & !self.implicit == Registers::EMPTY {
      return Registers::EMPTY;
    }
    let mut scoped = [0; 256];
    count_scoped_nil(body, &mut scoped);
    self.writes.iter().zip(scoped).enumerate().fold(
      Registers::EMPTY,
      |slots, (register, (writes, scoped))| {
        if *writes > 0 && *writes == scoped && !self.implicit.contains(register) {
          slots | slot(register)
        } else {
          slots
        }
      },
    )
  }
}

pub(super) struct RecoverDeclarations<'lift, 'code> {
  pub lift: &'lift Lift<'code>,
  pub outer: Registers,
  pub incoming: Registers,
}

impl Transform<(&mut Vec<Stmt>, NilReservations)> for RecoverDeclarations<'_, '_> {
  type Output = ();

  fn apply(&self, (body, nil): (&mut Vec<Stmt>, NilReservations)) {
    let Self {
      lift,
      outer,
      incoming,
    } = *self;
    let reserved = nil.implicit | nil.explicit;
    let reservations = ScopeReservations {
      entry: nil.implicit,
      nil: reserved,
      copied_results: copied_result_windows(lift, reserved),
      captured: lift.all_captures,
      keep_nil_declarations: lift.optimization == OptimizationLevel::Roundtrip,
    };
    if reservations.keep_nil_declarations {
      RecoverLiteralFrameScopes {
        incoming: incoming | nil.implicit,
      }
      .apply(body);
      RecoverTableFrameScopes {
        incoming: incoming | nil.implicit,
        captured: outer & lift.all_captures,
      }
      .apply(body);
    }
    let reused = if reservations.keep_nil_declarations {
      captures_reusing_branch_slots(body, incoming | nil.implicit, outer & lift.all_captures)
    } else {
      Registers::EMPTY
    };
    let outer = outer & !reused;
    scope_initializers(body, outer, reservations);
    // Slots whose writes all became lexical can be reused after those scopes.
    let reusable = nil.reusable_slots(body);
    let released_captures =
      outer & !incoming & lift.all_captures & !crate::simplify::captures(body);
    if reusable != Registers::EMPTY || released_captures != Registers::EMPTY {
      scope_initializers(
        body,
        outer & !released_captures,
        ScopeReservations {
          nil: reserved & !reusable,
          ..reservations
        },
      );
    }
  }
}

fn comparison_prefix(lift: &Lift<'_>) -> usize {
  let mut prefix = 0;
  while lift.graph.lift(prefix).is_ok_and(|instruction| {
    matches!(
      instruction.operation,
      Operation::Test(Test::Compare { .. } | Test::Truth { .. })
    )
  }) && lift
    .graph
    .lift(prefix + 1)
    .is_ok_and(|instruction| matches!(instruction.operation, Operation::Jump))
  {
    prefix += 2;
  }
  prefix
}

fn nil_passed_to_consumer(lift: &Lift<'_>, pc: usize, first: usize, last: usize) -> bool {
  let Ok(next) = lift.graph.lift(pc) else {
    return false;
  };
  match next.operation {
    Operation::Store(Store::Global { source, .. } | Store::Upvalue { source, .. }) => {
      first == last && first == source
    }
    Operation::Return(values) => last.checked_sub(first).is_some_and(|range_len| {
      values.first == first
        && values.count == Arity::Fixed(range_len + 1)
        && (range_len == 0 || lift.optimization == OptimizationLevel::Roundtrip)
    }),
    _ => false,
  }
}

fn copied_result_windows(lift: &Lift<'_>, reserved: Registers) -> Registers {
  let mut slots = Registers::EMPTY;
  for (pc, _) in lift.graph.iter() {
    let Ok(instruction) = lift.graph.lift(pc) else {
      continue;
    };
    let (base, results) = match instruction.operation {
      Operation::Call {
        callee,
        results: Arity::Fixed(count),
        ..
      } => (callee, count),
      Operation::Vararg(values) => match values.count {
        Arity::Fixed(count) => (values.first, count),
        Arity::Open => continue,
      },
      _ => continue,
    };
    if results < 2 {
      continue;
    }
    let copied = (0..results).all(|index| {
      lift.graph.lift(instruction.end + index).is_ok_and(|next| matches!(
        next.operation,
        Operation::Load { destination, value: RegisterValue::Copy(source) }
          if destination < base && reserved.contains(destination) && source == base + results - 1 - index
      ))
    });
    if copied {
      slots |= range(base, base + results);
    }
  }
  slots
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::func::Chunk;
  use anyhow::Result;
  use mlua::Lua;

  #[test]
  fn extended_list_block_is_not_a_nil_reservation() -> Result<()> {
    let lua = Lua::new();
    let bytes = lua.load("return {1, 2}").into_function()?.dump(true);
    let mut chunk = Chunk::decode(&bytes)?;
    let list = chunk
      .main
      .code
      .iter()
      .position(|word| word & 63 == 34)
      .unwrap();
    chunk.main.code[list] &= !(511 << 14);
    // The block number has the same bits as LOADNIL for registers 1 and 2.
    chunk.main.code.insert(list + 1, 3 | (1 << 6) | (2 << 23));
    let lift = Lift::new(&chunk.main, OptimizationLevel::Roundtrip);
    let nil = AnalyzeNilReservations {
      lift: &lift,
      incoming: 0,
      entry_after_prefix: None,
    }
    .analyze(&[][..]);
    assert_eq!(nil.explicit, Registers::EMPTY);
    assert_eq!(nil.writes, [0; 256]);
    Ok(())
  }
}

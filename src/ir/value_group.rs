//! Plan short-circuit value groups in instruction order and preserve live outputs.
mod guard;

use super::assignments::ordered_store_source;
use super::frames::{AnalyzeAdjacentValueFrames, AnalyzeStoreRun};
use super::{
  binary, invert_guard, negate, retain_local_operand, Expr, Lift, OptimizationLevel, Stmt,
};
use crate::bytecode::{Arity, Operand, Operation, RegisterValue, Store, Values};
use crate::pass::{Analyze, Plan, Transform};
use crate::registers::{slot, Registers};
use crate::structure::{AnalyzeValueRegion, ValueRegion, ValueTerm, ValueTest};
use guard::PlanGuardedFallback;
use std::ops::Range;

pub(super) struct PlanValueGroup;

pub(super) struct AnalyzeTestSetBinding;

impl Analyze<(&Lift<'_>, usize, usize)> for AnalyzeTestSetBinding {
  type Facts = Option<usize>;

  fn analyze(&self, (lift, test, join): (&Lift<'_>, usize, usize)) -> Self::Facts {
    if lift.optimization != OptimizationLevel::Roundtrip || join <= test + 2 {
      return None;
    }
    let copy = lift.test_set_for_lift(test)?.copy;
    let (dst, source) = (copy.destination, copy.source);
    if source >= dst {
      return None;
    }
    // The compiler uses TEST when the tested value is already in the
    // result slot. A copy into a separate consumer frame can require the
    // source to remain a binding during source simplification.
    let reads_choice = match lift.graph.lift(join).ok()?.operation {
      Operation::Return(Values {
        first,
        count: Arity::Fixed(1),
      }) => first == dst,
      Operation::Store(
        Store::Global { source: input, .. } | Store::Upvalue { source: input, .. },
      ) => input == dst,
      Operation::Store(Store::Field {
        table,
        value: Operand::Register(input),
        ..
      }) => table < source && input == dst,
      Operation::List(batch) => source < batch.table && batch.reads_fixed_operand(dst),
      Operation::Load {
        value: RegisterValue::Concat { first, last },
        ..
      } => source < first && first < dst && dst <= last,
      _ => false,
    };
    reads_choice.then_some(source)
  }
}

pub(super) struct ValueGroupInput<'lift, 'code> {
  pub lift: &'lift mut Lift<'code>,
  pub region: ValueRegion,
  pub end: usize,
  pub depth: usize,
  pub operand_results: Registers,
}

pub(super) struct ValueGroupPlan {
  result: usize,
  group: ValueGroup,
}

pub(super) struct LiftValueGroup;

pub(super) struct LiftedValueGroup {
  pub instructions: Range<usize>,
  pub statement: Stmt,
}

impl Transform<ValueGroupPlan> for LiftValueGroup {
  type Output = LiftedValueGroup;

  fn apply(&self, plan: ValueGroupPlan) -> Self::Output {
    LiftedValueGroup {
      instructions: plan.group.instructions,
      statement: Stmt::Set(vec![Expr::Reg(plan.result)], vec![plan.group.value]),
    }
  }
}

impl Plan<ValueGroupInput<'_, '_>> for PlanValueGroup {
  type Output = Option<ValueGroupPlan>;

  fn plan(&self, input: ValueGroupInput<'_, '_>) -> Self::Output {
    let ValueGroupInput {
      lift,
      region,
      end,
      depth,
      operand_results,
    } = input;
    let first = region.terms.first()?.setup.start;
    let dst = region.result;
    let join = region.continuation;
    let stored_test = matches!(lift.ins(join), Some((26, test, ..)) if test == dst);
    let operand = join == end && operand_results.contains(dst)
      || AnalyzeValueRegion::new(&lift.graph, lift.blocks.as_ref())
        .is_fixed_argument(join, end, dst)
      || join < end
        && lift.optimization == OptimizationLevel::Roundtrip
        && matches!(lift.ins(join), Some((6, into, table, key, _))
          if into < dst && table < dst && key == dst)
        && !(lift.live_at(join + 1) | lift.captured_at(join)).contains(dst);
    let single_test_in_place = matches!(
      region.terms.as_slice(),
      [ValueTerm {
        test: ValueTest::Register {
          on_jump_copy: None,
          ..
        },
        ..
      }]
    );
    // A short-circuit assignment patches its jump to the end of the
    // arm. An if statement would thread that jump past the sibling arm.
    let direct_arm_join = single_test_in_place
      && !region.has_boolean_tail
      && lift.optimization == OptimizationLevel::Roundtrip
      && join == end
      && lift
        .plain_jump_target(join)
        .is_some_and(|after| after > join + 1);
    // The last RHS can be a short-circuit value prepared in place.
    // Keep its producer available to the descending stores that consume
    // the assignment's staged operands.
    let staged_store = single_test_in_place
      && (AnalyzeStoreRun { end })
        .analyze((&*lift, join))
        .staged_sources
        .is_some_and(|range| *range.end() == dst && *range.start() < dst);
    let ordered_store = single_test_in_place
      && lift.optimization == OptimizationLevel::Roundtrip
      && ordered_store_source(lift, first..join) == Some(dst);
    // The next operand frame can show that an unread fallback result
    // still reserves a local.
    let reserved_result = single_test_in_place
      && !stored_test
      && lift.optimization == OptimizationLevel::Roundtrip
      && join < end
      && (!lift.live_at(join).contains(dst) && lift.fallback_reserves_slot(join, end, dst)
        || lift.all_captures.contains(dst)
          && matches!(lift.ins(join), Some((36, base, ..)) if base == dst + 1));
    if dst >= lift.f.signature[3] as usize
      || lift.crosses_loop_header(first, join)
      || lift.materialized_fallback_binding(first, end).is_some()
      || single_test_in_place && lift.guard_updates_initialized_local(first) == Some(dst)
      || (!operand && lift.discarded_guard_result(&region, end))
      || (!region.has_boolean_tail
        && single_test_in_place
        && !stored_test
        && !reserved_result
        && !direct_arm_join
        && !operand
        && !staged_store
        && !ordered_store)
      || ((region.has_boolean_tail || single_test_in_place) && lift.has_external_entry(first, join))
    {
      return None;
    }
    let retained = direct_arm_join
      .then_some(dst)
      .or_else(|| AnalyzeTestSetBinding.analyze((&*lift, first, join)))
      .or_else(|| tested_store_binding(lift, &region))
      .or_else(|| tested_choice_reassignment(lift, &region));
    // A test of an in-place concatenation selects the value its operand
    // just produced. The fallback can reuse that frame for another value.
    let keeps_old_value = region.terms.iter().any(|term| {
      term.taken == join
        && matches!(term.test,
          ValueTest::Register { source, on_jump_copy: None, .. } if source == dst)
        && !term.setup.clone().last().is_some_and(|producer| {
          matches!(lift.graph.lift(producer).map(|instruction| instruction.operation),
            Ok(Operation::Load { destination, value: RegisterValue::Concat { first, .. } })
            if destination == dst && first == dst)
        })
    });
    let context = ValueGroupContext {
      dst,
      join,
      captured: lift.captured_at(first),
      depth,
      fallback: &region.fallback,
      literal_true: region.literal_true.as_ref().map(|operand| operand.start),
    };
    let operands = region
      .terms
      .iter()
      .map(|term| context.plan_operand(lift, term, retained.filter(|_| term.setup.end == first)))
      .collect::<Option<Vec<_>>>()?;
    let fallback = context.plan_fallback(lift, keeps_old_value && !direct_arm_join)?;
    let regrouped = (PlanGuardedFallback { region: &region }).plan((&operands, &fallback));
    let group =
      ValueGroup::assemble(operands, region.literal_true, fallback, join).or(regrouped)?;
    Some(ValueGroupPlan { result: dst, group })
  }
}

fn tested_store_binding(lift: &Lift<'_>, region: &ValueRegion) -> Option<usize> {
  if lift.optimization != OptimizationLevel::Roundtrip {
    return None;
  }
  let term = region.terms.first()?;
  let ValueTest::Register {
    source,
    on_jump_copy: None,
    ..
  } = term.test
  else {
    return None;
  };
  let store = lift.graph.lift(region.continuation).ok()?;
  // A truth test can read a local while both values of a later choice
  // use the temporary that the store consumes above that local.
  (term.setup.is_empty()
    && term.taken != region.continuation
    && source < region.result
    && matches!(store.operation,
      Operation::Store(Store::Global { source, .. } | Store::Upvalue { source, .. })
      | Operation::Store(Store::Field { value: Operand::Register(source), .. })
        if source == region.result))
  .then_some(source)
}

fn tested_choice_reassignment(lift: &Lift<'_>, region: &ValueRegion) -> Option<usize> {
  let [term] = region.terms.as_slice() else {
    return None;
  };
  let ValueTest::Register {
    source,
    on_jump_copy: None,
    ..
  } = term.test
  else {
    return None;
  };
  (source == region.result
    && term.taken == region.continuation
    && term.setup.is_empty()
    && region.fallback.len() == 1
    && lift.test_reads_stored_choice(term.setup.end, source))
  .then_some(source)
}

struct ValueGroupContext<'a> {
  dst: usize,
  join: usize,
  captured: Registers,
  depth: usize,
  fallback: &'a Range<usize>,
  literal_true: Option<usize>,
}

impl ValueGroupContext<'_> {
  fn plan_operand(
    &self,
    lift: &mut Lift<'_>,
    term: &ValueTerm,
    retained: Option<usize>,
  ) -> Option<ValueGroup> {
    let Self {
      dst,
      join,
      captured,
      depth,
      fallback,
      ..
    } = *self;
    let (mut operand, mut jump_on_true) =
      lift.value_test_operand(term, dst, fallback, join, retained)?;
    if let Some(truth) = self.literal_guard_truth(term) {
      if jump_on_true != truth {
        operand = negate(operand);
        jump_on_true = truth;
      }
    }
    let (value, writes) = lift.inline_operand(term.setup.start, term.setup.end, operand, depth)?;
    let copied = match term.test {
      ValueTest::Register {
        on_jump_copy: Some(copy),
        ..
      } => slot(copy.destination),
      _ => Registers::EMPTY,
    };
    let on_jump = writes | copied;
    if on_jump & captured != Registers::EMPTY {
      return None;
    }
    let hidden_on_jump = if term.taken == join {
      on_jump & !slot(dst)
    } else {
      on_jump
    };
    let live_hidden_writes =
      lift.live_subset(term.skipped, writes) | lift.live_subset(term.taken, hidden_on_jump);
    let target = if term.literal_on_jump.is_some() {
      join
    } else {
      term.taken
    };
    let (yes, no) = if jump_on_true {
      (target, term.skipped)
    } else {
      (term.skipped, target)
    };
    Some(ValueGroup {
      instructions: term.setup.start..term.skipped,
      yes,
      no,
      value,
      live_hidden_writes,
    })
  }

  fn literal_guard_truth(&self, term: &ValueTerm) -> Option<bool> {
    let literal = self.literal_true?;
    // These edges select the literal or its fallback. A TESTSET edge can
    // instead return the tested value, so preserve its original polarity.
    if matches!(
      term.test,
      ValueTest::Register {
        on_jump_copy: Some(_),
        ..
      }
    ) {
      return None;
    }
    if term.taken == literal {
      Some(true)
    } else if term.taken == self.fallback.start {
      Some(false)
    } else {
      None
    }
  }

  fn plan_fallback(&self, lift: &mut Lift<'_>, keeps_old_value: bool) -> Option<ValueGroup> {
    let dst = self.dst;
    let join = self.join;
    let result = slot(dst);
    let (start, fallback_end) = (self.fallback.start, self.fallback.end);
    let (value, writes) = lift.inline_operand(start, fallback_end, Expr::Reg(dst), self.depth)?;
    if writes & result == Registers::EMPTY || writes & self.captured != Registers::EMPTY {
      return None;
    }
    if keeps_old_value
      && lift.write_inputs_above(fallback_end - 1, dst) & writes != Registers::EMPTY
      && !matches!(value, Expr::Call(..) | Expr::Method(..)
        if matches!(lift.ins(start), Some((0 | 4..=6 | 11, callee, ..)) if callee == dst)
          && matches!(lift.ins(fallback_end - 1), Some((28, callee, _, 2, _)) if callee == dst))
    {
      // Keep updates distinct when the fallback uses temporaries above
      // the slot holding the selected value.
      return None;
    }
    Some(ValueGroup {
      instructions: start..join,
      yes: join,
      no: join,
      value,
      live_hidden_writes: lift.live_subset(join, writes & !result),
    })
  }
}

impl Lift<'_> {
  pub(super) fn materialized_fallback_binding(&self, test: usize, end: usize) -> Option<usize> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let (26, local, _, 1, _) = self.ins(test)? else {
      return None;
    };
    let join = self.plain_jump_target(test + 1)?;
    if join > end || join < test + 6 {
      return None;
    }
    let copy = self.test_set_for_lift(join - 3)?;
    if copy.copy.destination != local
      || copy.copy.source != local + 1
      || copy.jump_on_truthy() != Some(true)
      || self.plain_jump_target(join - 2) != Some(join)
      || !matches!(self.ins(join - 1), Some((1, into, ..)) if into == local)
      || self.graph.value_destination(test.checked_sub(1)?) != Some(local)
    {
      return None;
    }
    // Earlier terms branch to this test, while the fallback copies its
    // result down into the slot that the test already reads.
    (test.saturating_sub(16)..test - 1)
      .any(|earlier| {
        matches!(self.ins(earlier), Some((26, tested, _, 0, _)) if tested == local)
          && self.plain_jump_target(earlier + 1) == Some(test)
      })
      .then_some(local)
  }

  pub(super) fn test_reads_stored_choice(&self, test: usize, source: usize) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip {
      return false;
    }
    let Some(earlier) = test.checked_sub(3) else {
      return false;
    };
    // Both paths of the preceding choice write the tested slot before
    // the next guard. Inlining would lose the copy on the taken edge.
    self
      .test_set_for_lift(earlier)
      .is_some_and(|test| test.copy.destination == source)
      && self.target(earlier + 1) == Some(test)
      && self
        .graph
        .at(earlier + 2)
        .is_some_and(|fallback| fallback.flow.successors == [Some((test, slot(source))), None])
      && !self.has_external_entry(earlier, test + 1)
  }

  fn discarded_guard_result(&self, region: &ValueRegion, end: usize) -> bool {
    let dst = region.result;
    let join = region.continuation;
    // A sequence of tests can use the same scratch slot without
    // producing a local. Keep these paths as a guard when the next
    // operand frame starts at that slot and the result is dead.
    !region.has_boolean_tail
      && region.terms.len() > 1
      && join < end
      && region.terms.iter().all(|term| {
        matches!(term.test, ValueTest::Register {
          source, on_jump_copy: None, ..
        } if source == dst)
      })
      && !self.live_at(join).contains(dst)
      && !self.captured_at(join).contains(dst)
      && (self.prepared_value_base(join, end) == Some(dst)
        || self.assignment_reuse_base(join, end, false) == Some(dst))
  }

  fn value_test_operand(
    &self,
    term: &ValueTerm,
    dst: usize,
    fallback: &std::ops::Range<usize>,
    join: usize,
    retained: Option<usize>,
  ) -> Option<(Expr, bool)> {
    let test = term.setup.end;
    let literal = term.literal_on_jump;
    match term.test {
      ValueTest::Register {
        source,
        on_jump_copy,
        jump_on_truthy,
      } => {
        let assigned = on_jump_copy.map_or(source, |copy| copy.destination);
        let slots = usize::from(self.f.signature[3]);
        if literal.is_some_and(|value| on_jump_copy.is_some() || value == jump_on_truthy)
          || term.taken == join && assigned != dst
          || source >= slots
          || assigned >= slots
        {
          return None;
        }
        if let Some(value) = literal {
          // A negated operand uses TEST with the opposite sense and
          // reaches a boolean load to supply its value.
          return Some((negate(retain_local_operand(source, dst)), value));
        }
        let operand = if retained == Some(source) {
          Expr::RetainedLocal(source)
        } else {
          Expr::Reg(source)
        };
        Some((operand, jump_on_truthy))
      }
      ValueTest::Comparison => {
        // The result is prepared above the comparison's existing locals.
        // A term with its own setup can also use temporary test operands.
        let base = if self.optimization == OptimizationLevel::Roundtrip
          && (fallback.end != join || term.setup.is_empty())
        {
          dst
        } else {
          0
        };
        let predicate = self.predicate_with_base(test, base)?;
        match literal {
          Some(true) => Some((invert_guard(predicate), true)),
          Some(false) => Some((predicate, false)),
          None if term.taken < fallback.end => Some((predicate, false)),
          None => None,
        }
      }
    }
  }

  fn fallback_reserves_slot(&self, join: usize, end: usize, dst: usize) -> bool {
    let base = dst + 1;
    let start = AnalyzeStoreRun { end }.analyze((self, join)).next;
    if start >= end {
      return false;
    }
    if self.assignment_reuse_base(start, end, false) == Some(base)
      || self.prepared_value_base(start, end) == Some(base)
      || (AnalyzeAdjacentValueFrames { end }).analyze((self, start)) == Some(base)
    {
      return true;
    }
    // A numeric for also reserves its three hidden registers immediately
    // above the locals. Its control values can require operand setup.
    matches!(self.ins(start), Some((0..=2 | 4..=6 | 11..=21, first, ..)) if first == base)
      && (start + 1..end.min(start + 32))
        .find(|&pc| {
          self
            .graph
            .value_destination(pc)
            .is_none_or(|slot| slot < base)
        })
        .is_some_and(|prep| {
          matches!(self.ins(prep), Some((32, first, ..)) if first == base)
            && self.target(prep).is_some_and(|latch| {
              (prep + 1..end).contains(&latch)
                && matches!(self.ins(latch), Some((31, first, ..)) if first == base)
                && self.target(latch) == Some(prep + 1)
            })
        })
  }
}

struct ValueGroup {
  instructions: Range<usize>,
  yes: usize,
  no: usize,
  value: Expr,
  // Keep reads of hidden writes even when merging turns an operand's exit
  // into an internal edge of the larger group.
  live_hidden_writes: Registers,
}
impl ValueGroup {
  fn assemble(
    operands: Vec<Self>,
    literal_true: Option<Range<usize>>,
    fallback: Self,
    join: usize,
  ) -> Option<Self> {
    let mut groups = Vec::new();
    for operand in operands {
      operand.merge(&mut groups);
    }
    if let Some(instructions) = literal_true {
      // The jump contributes a true value to its preceding test. The other
      // edge is where that test can still select the fallback.
      Self {
        no: instructions.end,
        instructions,
        yes: join,
        value: Expr::Bool(true),
        live_hidden_writes: Registers::EMPTY,
      }
      .merge(&mut groups);
    }
    fallback.merge(&mut groups);
    let group = groups.pop()?;
    (groups.is_empty()
      && group.yes == join
      && group.no == join
      && group.live_hidden_writes == Registers::EMPTY)
      .then_some(group)
  }

  fn merge(mut self, groups: &mut Vec<Self>) {
    while let Some(left) = groups.last() {
      let op = if left.yes == self.instructions.start && left.no == self.no {
        "and"
      } else if left.no == self.instructions.start && left.yes == self.yes {
        "or"
      } else {
        break;
      };
      let left = groups.pop().unwrap();
      self.instructions.start = left.instructions.start;
      self.live_hidden_writes |= left.live_hidden_writes;
      self.value = binary(op, left.value, self.value);
    }
    groups.push(self);
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::bytecode::{Arity, Operation};
  use crate::func::Chunk;
  use crate::pass::Analyze;
  use crate::structure::{AnalyzeValueRegion, ControlFlowGraph};
  use anyhow::{Context, Result};
  use mlua::Lua;

  #[test]
  fn larger_group_keeps_liveness_at_an_earlier_operand_exit() -> Result<()> {
    let lua = Lua::new();
    let bytes = lua
      .load("return function(enabled, primary, fallback) return enabled and primary('arg') or fallback() end")
      .into_function()?
      .dump(true);
    let mut chunk = Chunk::decode(&bytes)?;
    let function = &mut chunk.main.children[0];
    let group = lift_test_group(function)?.context("expected the original short-circuit group")?;
    assert_eq!(group.instructions.start, 0);
    let join = group.instructions.end;
    let lift = Lift::new(function, OptimizationLevel::Roundtrip);
    let Operation::Return(returned) = lift.graph.lift(join).map_err(anyhow::Error::msg)?.operation
    else {
      anyhow::bail!("the group should end at its return");
    };
    assert_eq!(returned.count, Arity::Fixed(1));
    let argument = returned.first + 1;
    assert!(argument < usize::from(function.signature[3]));
    assert!(!lift.live_at(join).contains(argument));

    // Also return the earlier call's argument slot, making an otherwise
    // hidden write observable on the path from primary() to the join.
    function.code[join] += 1 << 23;
    let lift = Lift::new(function, OptimizationLevel::Roundtrip);
    assert!(lift.live_at(join).contains(argument));
    assert!(lift_test_group(function)?.is_none());
    Ok(())
  }

  fn lift_test_group(function: &crate::func::Function) -> Result<Option<LiftedValueGroup>> {
    let mut lift = Lift::new(function, OptimizationLevel::Roundtrip);
    lift.blocks = ControlFlowGraph::for_regions(&lift.graph);
    let end = function.code.len();
    let region = AnalyzeValueRegion::new(&lift.graph, lift.blocks.as_ref())
      .analyze(0..end)
      .context("expected a graph region with a common result")?;
    Ok(
      PlanValueGroup
        .plan(ValueGroupInput {
          lift: &mut lift,
          region,
          end,
          depth: 0,
          operand_results: Registers::EMPTY,
        })
        .map(|plan| LiftValueGroup.apply(plan)),
    )
  }
}

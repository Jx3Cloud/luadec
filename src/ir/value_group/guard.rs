//! Group tests that either supply false or reach a final value producer.

use super::super::guards::join_predicates;
use super::{binary, invert_guard, ValueGroup};
use crate::pass::Plan;
use crate::registers::Registers;
use crate::structure::{short_circuit::GuardReducer, ValueRegion, ValueTest};

pub(super) struct PlanGuardedFallback<'a> {
  pub region: &'a ValueRegion,
}

impl Plan<(&[ValueGroup], &ValueGroup)> for PlanGuardedFallback<'_> {
  type Output = Option<ValueGroup>;

  fn plan(&self, (operands, fallback): (&[ValueGroup], &ValueGroup)) -> Self::Output {
    let region = self.region;
    let join = region.continuation;
    if !region.has_boolean_tail
      || region.literal_true.is_some()
      || operands.len() < 2
      || fallback.live_hidden_writes != Registers::EMPTY
    {
      return None;
    }

    let mut guard = GuardReducer::new();
    for (term, operand) in region.terms.iter().zip(operands) {
      // This prefix can only choose the fallback or the false literal.
      // A shortcut that supplies a copied value needs the value planner.
      if term.literal_on_jump == Some(true)
        || matches!(
          term.test,
          ValueTest::Register {
            on_jump_copy: Some(_),
            ..
          }
        )
        || term.taken == join && term.literal_on_jump != Some(false)
        || operand.live_hidden_writes != Registers::EMPTY
      {
        return None;
      }
      let (jump, condition) = if operand.yes == term.skipped {
        (operand.no, operand.value.clone())
      } else {
        (operand.yes, invert_guard(operand.value.clone()))
      };
      guard.push(term.skipped, jump, condition, join_predicates);
    }
    let (jump, condition) = guard.reduced()?;
    (jump == join).then(|| ValueGroup {
      instructions: operands[0].instructions.start..join,
      yes: join,
      no: join,
      value: binary("and", condition.clone(), fallback.value.clone()),
      live_hidden_writes: Registers::EMPTY,
    })
  }
}

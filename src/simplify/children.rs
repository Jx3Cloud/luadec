//! Simplify nested control flow using the liveness of its enclosing block.
use super::allocation::{locals_below_test_call, loop_branch_reserves_guard};
use super::choices::PlanAssignedChoice;
use super::{
  before, captures, live_in, simplify, simplify_capture_scope, simplify_expr, through,
  Simplification,
};
use crate::ir::{Expr, LocalScopeEnd, Stmt, UnaryOp};
use crate::pass::Plan;
use crate::registers::{range, slot as bit, Registers as Live};
use crate::source::OptimizationLevel;
use Expr::*;

pub(super) fn simplify_children(
  body: &mut [Stmt],
  exit: Live,
  on_break: Live,
  pins: Live,
  settings: &Simplification<'_>,
  suffix: usize,
) {
  let Simplification {
    cells,
    constants,
    parameters,
    loop_outer_slots,
    iterator_values,
    optimization,
    ..
  } = *settings;
  let keep_unused_initializers = optimization == OptimizationLevel::Roundtrip;
  let mut live = exit;
  for index in (0..body.len()).rev() {
    let (preceding, remaining) = body.split_at_mut(index);
    let s = &mut remaining[0];
    // These children already saw the same live-out values and captures.
    // A guard at the splice can now see its preceding operand setup.
    if index >= suffix && (index != suffix || !matches!(s, Stmt::If(..))) {
      live = live_in(s, live, on_break) | pins;
      continue;
    }
    let across = through(s, live, on_break);
    let preceding = match s {
      Stmt::If(..) => preceding.last(),
      _ => None,
    };
    let visible_iterators = match s {
      Stmt::For(index, ..) => bit(*index),
      Stmt::Each(index, count, ..) => range(*index, *index + *count),
      _ => Live::EMPTY,
    };
    let simplify_arm = |arm: &mut Vec<Stmt>, test: Option<&Expr>| {
      // Keep an unused scalar write on a simple branch. A flag update
      // can share the arm with a write to a live outer local.
      if keep_unused_initializers {
        let needed = live | pins | parameters;
        match arm.as_slice() {
          [Stmt::Set(to, from)]
            if matches!((to.as_slice(), from.as_slice()), ([Reg(slot)], [K(_) | Bool(_)])
              if !needed.contains(*slot)) =>
          {
            return;
          }
          [Stmt::Set(flag, state), Stmt::Set(to, from)]
            if matches!((flag.as_slice(), state.as_slice(), to.as_slice(), from.as_slice()),
              ([Reg(slot)], [Bool(_)], [Reg(outer)], [K(_) | Bool(_) | Nil])
              if *outer < *slot && needed.contains(*outer) && !needed.contains(*slot)) =>
          {
            return;
          }
          _ => {}
        }
      }
      let tested = match test {
        Some(Unary(UnaryOp::Not | UnaryOp::MaterializedNot, operand)) => Some(operand.as_ref()),
        test => test,
      };
      let branch_inputs = if keep_unused_initializers {
        across | tested.map_or(Live::EMPTY, |test| locals_below_test_call(test, preceding))
      } else {
        across
      };
      let inner = Simplification {
        branch_inputs,
        predicate_reads: tested.map_or(Live::EMPTY, Expr::reads),
        guard_slot: match tested {
          Some(Reg(slot) | RetainedLocal(slot)) => Some(*slot),
          _ => None,
        },
        ..*settings
      };
      simplify(arm, live, on_break, pins, &inner);
    };
    match s {
      Stmt::If(test, a, b) => {
        if keep_unused_initializers {
          retain_matching_arm_literals(a, b, live | pins | parameters);
        }
        if keep_unused_initializers && loop_outer_slots != Live::EMPTY {
          if let Binary("==" | "~=" | "<" | "<=" | ">" | ">=", left, right, _) = test {
            for operand in [left, right] {
              if let Reg(slot) = operand.as_ref() {
                if [&*a, &*b]
                  .iter()
                  .any(|arm| loop_branch_reserves_guard(arm, *slot, loop_outer_slots, cells))
                {
                  **operand = RetainedLocal(*slot);
                }
              }
            }
          }
        }
        simplify_arm(a, Some(test));
        simplify_arm(b, Some(test));
      }
      Stmt::ElseIf(arms, tail) => {
        for (test, b) in arms {
          simplify_expr(test, pins, constants);
          simplify_arm(b, Some(test));
        }
        simplify_arm(tail, None);
      }
      Stmt::Locals(_, _, LocalScopeEnd::BeforeReuse) => {}
      Stmt::Locals(slots, b, ..) => {
        let captured = captures(b);
        simplify_capture_scope(
          b,
          live & !*slots,
          on_break,
          pins | captured,
          captured & *slots & !pins,
          *slots,
          settings,
        );
      }
      Stmt::For(index, _, b, local) | Stmt::Each(index, _, _, b, local) => {
        // The three loop controls sit above the enclosing locals and
        // immediately below the first visible loop variable.
        let inner = Simplification {
          loop_outer_slots: loop_outer_slots | Live::below(index.saturating_sub(3)),
          iterator_values: iterator_values | visible_iterators,
          ..*settings
        };
        // Captures created by the body can already be open on a back edge.
        let body_pins = pins | captures(b) | local.lexical;
        simplify_capture_scope(
          b,
          across,
          live,
          body_pins,
          local.lexical & !pins,
          Live::EMPTY,
          &inner,
        );
      }
      Stmt::Repeat(b, c, _, base) => {
        // A terminal body cannot reach the test at runtime, but its
        // local initializers still determine the test's register frame.
        let bindings = c.reads() & base.map_or(Live::EMPTY, Live::below);
        for stmt in b.iter_mut() {
          if let Stmt::Set(targets, values) = stmt {
            if let [value @ (K(_) | Bool(_) | Nil)] = values.as_mut_slice() {
              if !targets.is_empty()
                && targets
                  .iter()
                  .all(|target| matches!(target, Reg(r) if bindings.contains(*r)))
              {
                *value = RetainedInitializer(Box::new(std::mem::replace(value, Nil)));
              }
            }
          }
        }
        b.push(Stmt::If(std::mem::replace(c, Nil), vec![], vec![]));
        simplify(b, across | live, live, pins, settings);
        let Some(Stmt::If(value, _, _)) = b.pop() else {
          unreachable!()
        };
        if keep_unused_initializers && base.is_none() {
          let mut operand = &value;
          while let Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) = operand {
            operand = inner;
          }
          if let Call(_, _, call_base) | Method(_, _, _, call_base) = operand {
            // The until call is prepared while the iteration's local
            // declarations are still in scope.
            *base = Some(*call_base);
          }
        }
        *c = value;
      }
      Stmt::While(setup, c, b, ..) => {
        simplify(b, across, live, pins, settings);
        // Optimize the operand and its setup together. The temporary return
        // represents one condition evaluation each time around the loop.
        let tail = before(b, across, live) | live;
        setup.push(Stmt::If(std::mem::replace(c, Nil), vec![], vec![]));
        simplify(setup, tail, live, pins, settings);
        if let Some(Stmt::If(value, _, _)) = setup.pop() {
          *c = value
        } else {
          unreachable!()
        }
      }
      _ => {}
    }
    if let Stmt::If(test, yes, no) = s {
      if let Some(choice) = (PlanAssignedChoice {
        pins,
        parameters,
        optimization,
      })
      .plan((test, yes.as_slice(), no.as_slice()))
      {
        *s = choice;
      }
    }
    live = live_in(s, live, on_break) | pins;
  }
}

fn retain_matching_arm_literals(yes: &mut [Stmt], no: &mut [Stmt], needed: Live) {
  let [.., Stmt::If(..), Stmt::Set(yes_to, yes_values)] = yes else {
    return;
  };
  let [.., Stmt::If(..), Stmt::Set(no_to, no_values)] = no else {
    return;
  };
  let ([Reg(slot)], [left @ (K(_) | Bool(_))], [right]) = (
    yes_to.as_slice(),
    yes_values.as_mut_slice(),
    no_values.as_mut_slice(),
  ) else {
    return;
  };
  if needed.contains(*slot) || yes_to != no_to || left != right {
    return;
  }
  // Each nested guard joins at its own literal initializer. Keep both
  // writes so the compiler reconstructs those jumps and local slots.
  for value in [left, right] {
    *value = RetainedInitializer(Box::new(std::mem::replace(value, Nil)));
  }
}

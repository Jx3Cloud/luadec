//! Plan an iterator's local bindings before looking for a following scope exit.

use super::{iteration_body, prototype_steps, scoped_initializers, DeclarationPlan, Step};
use crate::ir::Stmt;
use crate::pass::Plan;
use crate::registers::Registers;
use crate::render::LayoutChoice;
use crate::simplify::captures;

pub(super) struct PlanIterationScopes {
  pub entry: Registers,
  pub outer: Registers,
}

impl<'a, Choose: FnMut(&Stmt, LayoutChoice) -> bool> Plan<(&'a [Stmt], Choose)>
  for PlanIterationScopes
{
  type Output = Option<Vec<Step<'a>>>;

  fn plan(&self, (body, mut choose): (&'a [Stmt], Choose)) -> Self::Output {
    let mut selected = false;
    let steps = prototype_steps(body, self.entry, self.outer, |index, needed| {
      let statement = &body[index];
      let mut plan = DeclarationPlan::new(needed);
      if let Some((slots, initializers)) = rebindings(statement, &body[index + 1..], needed) {
        if choose(statement, LayoutChoice::ReuseIterationLocals) {
          plan.place(slots, initializers);
          selected = true;
        }
      }
      plan
    });
    selected.then_some(steps)
  }
}

fn rebindings(
  statement: &Stmt,
  following: &[Stmt],
  needed: Registers,
) -> Option<(Registers, Vec<*const Stmt>)> {
  let (body, occupied) = iteration_body(statement)?;
  // Header operands and bindings captured within the loop cannot move.
  let mut unseen = needed & !(occupied | captures(std::slice::from_ref(statement)));
  let mut rebound = Registers::EMPTY;
  for statement in following {
    if unseen == Registers::EMPTY {
      break;
    }
    if let Some(initialized) = statement.local_initializer() {
      // A later parallel declaration can introduce a new binding in this
      // slot alongside other locals that the iterator never used.
      rebound |= initialized & unseen;
    }
    unseen &= !statement.free_registers();
  }
  scoped_initializers([body], rebound)
}

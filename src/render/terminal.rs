//! Choose layouts for terminal returns and loops before emitting Lua text.

use super::{assignment, conditional, loop_scopes, LayoutChoice, RegisterFrame};
use crate::ir::{has_free_break, Expr, Node, Stmt};
use crate::pass::Plan as PlanPass;
use crate::registers::Registers;

pub(super) enum Plan<'a> {
  ReturnFromSlot {
    slot: usize,
    branch: assignment::ValueBranch,
  },
  ReturnValue(Expr),
  SharedElse {
    condition: Expr,
    returned: &'a [Stmt],
    otherwise: &'a Stmt,
  },
  Loop(ReturningLoop<'a>),
}

impl Plan<'_> {
  pub fn consumes_tail(&self) -> bool {
    !matches!(self, Self::ReturnFromSlot { .. })
  }
}

pub(super) struct ReturningLoop<'a> {
  pub groups: Vec<IterationGroup<'a>>,
  pub test: &'a Expr,
  pub exit: &'a Stmt,
}

pub(super) struct IterationGroup<'a> {
  pub bindings: Registers,
  pub body: &'a [Stmt],
  pub initializers: Vec<Registers>,
}

pub(super) struct PlanTerminal<'stmt, 'context, 'code> {
  pub tail: &'stmt [Stmt],
  pub node: &'context Node<'code>,
  pub frame: &'context RegisterFrame,
}

impl<'stmt, Choose: FnMut(LayoutChoice) -> Option<usize>> PlanPass<Choose>
  for PlanTerminal<'stmt, '_, '_>
{
  type Output = Option<Plan<'stmt>>;

  fn plan(&self, mut choose: Choose) -> Self::Output {
    let Self { tail, node, frame } = *self;
    let first = tail.first()?;
    let declared = frame.locals | node.cells;
    if let Stmt::Return {
      base: Some(slot),
      values,
    } = first
    {
      if let [value @ Expr::Binary("and" | "or", ..)] = values.as_slice() {
        if declared.contains(*slot)
          && !node.captured.contains(*slot)
          && first.free_registers() & !declared == Registers::EMPTY
        {
          if let Some(branch) =
            assignment::logical_branch(*slot, value, node.f, frame.cells, &mut choose)
          {
            return Some(Plan::ReturnFromSlot {
              slot: *slot,
              branch,
            });
          }
        }
      }
    }
    if let [Stmt::Repeat(_, _, None, _), exit @ Stmt::Return { .. }] = tail {
      let locals = (first.free_registers() | exit.free_registers()) & !declared;
      if let Some(plan) = (PlanReturningLoop {
        tail,
        locals,
        captured: node.captured,
      })
      .plan(|choice| choose(choice).is_some())
      {
        return Some(Plan::Loop(plan));
      }
    }
    let [branch @ Stmt::If(..), otherwise @ Stmt::Return { values, .. }] = tail else {
      return None;
    };
    if let [Expr::Reg(slot) | Expr::RetainedLocal(slot)] = values.as_slice() {
      if !(declared | node.captured).contains(*slot) {
        if let Some((dst, value)) = conditional::shared_branch_value(branch) {
          if dst == *slot && choose(LayoutChoice::ShortcutReturn).is_some() {
            return Some(Plan::ReturnValue(value));
          }
        }
      }
    }
    if (branch.free_registers() | otherwise.free_registers()) & !declared != Registers::EMPTY {
      return None;
    }
    let (condition, returned @ [Stmt::Return { .. }], []) = conditional::shared_guard(branch)?
    else {
      return None;
    };
    choose(LayoutChoice::SharedTerminalElse).map(|_| Plan::SharedElse {
      condition,
      returned,
      otherwise,
    })
  }
}

pub(super) struct PlanReturningLoop<'a> {
  pub tail: &'a [Stmt],
  pub locals: Registers,
  pub captured: Registers,
}

impl<'a, Choose: FnOnce(LayoutChoice) -> bool> PlanPass<Choose> for PlanReturningLoop<'a> {
  type Output = Option<ReturningLoop<'a>>;

  fn plan(&self, choose: Choose) -> Self::Output {
    let Self {
      tail,
      locals,
      captured,
    } = *self;
    let [Stmt::Repeat(body, test, None, _), exit @ Stmt::Return { .. }] = tail else {
      return None;
    };
    if locals & captured != Registers::EMPTY || has_free_break(body) {
      return None;
    }
    let scopes = loop_scopes(
      body,
      locals | captured | test.reads() | exit.free_registers(),
    );
    let mut pending = locals;
    let mut groups = Vec::with_capacity(scopes.len());
    for (bindings, body) in scopes {
      let mut initializers = Vec::with_capacity(body.len());
      for stmt in body {
        // Each moved binding starts with an initializer on every visit.
        let slots = stmt.free_registers() & pending;
        if slots != Registers::EMPTY && stmt.local_initializer() != Some(slots) {
          return None;
        }
        pending &= !slots;
        initializers.push(slots);
      }
      groups.push(IterationGroup {
        bindings,
        body,
        initializers,
      });
    }
    if pending != Registers::EMPTY || !choose(LayoutChoice::ReturningLoop) {
      return None;
    }
    Some(ReturningLoop { groups, test, exit })
  }
}

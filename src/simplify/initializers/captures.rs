//! Place captured closure declarations after the lower bindings they share a close with.

use super::super::{live_in, new_captures};
use crate::ir::{Expr, LocalScopeEnd, Stmt};
use crate::pass::{Plan, Transform};
use crate::registers::{range, slot, Registers};

pub(crate) fn captures_reusing_branch_slots(
  body: &[Stmt],
  mut occupied: Registers,
  captured: Registers,
) -> Registers {
  let mut nested_uses = Registers::EMPTY;
  let mut reused = Registers::EMPTY;
  for statement in body {
    if captured & !occupied == Registers::EMPTY {
      break;
    }
    occupied |= new_captures(statement);
    let used = statement.free_registers();
    match statement {
      Stmt::If(..)
      | Stmt::ElseIf(..)
      | Stmt::For(..)
      | Stmt::Each(..)
      | Stmt::While(..)
      | Stmt::Repeat(..) => {
        occupied |= live_in(statement, Registers::EMPTY, Registers::EMPTY);
        nested_uses |= used;
      }
      Stmt::Set(targets, values) => {
        if let [Expr::Call(_, _, base) | Expr::Method(_, _, _, base)] = values.as_slice() {
          let slots = range(*base, *base + targets.len());
          // A call that writes its results directly declares new locals.
          // Earlier control flow can reuse those slots before the capture.
          if slots & occupied == Registers::EMPTY && statement.local_initializer() == Some(slots) {
            reused |= slots & nested_uses & captured;
          }
        }
        occupied |= used;
      }
      Stmt::Call { base, .. } => {
        let frame = !Registers::below(*base);
        // A call can reuse the branch's slots as temporaries before
        // later declarations make them visible to a closure.
        if used & frame == Registers::EMPTY {
          reused |= frame & nested_uses & captured & !occupied;
        }
        occupied |= used;
      }
      _ => occupied |= used,
    }
  }
  reused
}

pub(super) struct PlanDeferredCapture {
  pub captured: Registers,
}

pub(super) struct DeferredCapture {
  binding: Registers,
  path: Vec<usize>,
}

impl Plan<&Stmt> for PlanDeferredCapture {
  type Output = Option<DeferredCapture>;

  fn plan(&self, statement: &Stmt) -> Self::Output {
    let Stmt::Locals(binding, body, end) = statement else {
      return None;
    };
    if binding.count() != 1
      || *binding & self.captured == Registers::EMPTY
      || *end == LocalScopeEnd::BeforeReuse
      || !matches!(body.as_slice(), [Stmt::Locals(..)])
    {
      return None;
    }
    let register = binding.iter().next()?;
    let path = self.initializer_path(body, register)?;
    Some(DeferredCapture {
      binding: *binding,
      path,
    })
  }
}

impl PlanDeferredCapture {
  fn initializer_path(&self, mut body: &[Stmt], register: usize) -> Option<Vec<usize>> {
    let mut path = Vec::new();
    loop {
      let (index, statement) = body
        .iter()
        .enumerate()
        .find(|(_, statement)| statement.free_registers().contains(register))?;
      path.push(index);
      if let Stmt::Locals(lower, nested, end) = statement {
        // Only cross lower, uncaptured bindings whose scopes reach this
        // same end. Earlier statements must leave the closure slot alone.
        if index + 1 != body.len()
          || *lower & (self.captured | !Registers::below(register)) != Registers::EMPTY
          || *end == LocalScopeEnd::BeforeReuse
        {
          return None;
        }
        body = nested;
        continue;
      }
      let Stmt::Set(_, values) = statement else {
        return None;
      };
      return (statement.local_initializer() == Some(slot(register))
        && matches!(values.as_slice(), [Expr::Closure { base, .. }] if *base == register))
      .then_some(path);
    }
  }
}

impl Transform<&mut Stmt> for DeferredCapture {
  type Output = ();

  fn apply(&self, statement: &mut Stmt) {
    let Stmt::Locals(_, body, _) = statement else {
      unreachable!("a deferred capture belongs to a local scope")
    };
    let (&initializer, scopes) = self.path.split_last().unwrap();
    let mut current = &mut *body;
    for &index in scopes {
      let Stmt::Locals(_, nested, _) = &mut current[index] else {
        unreachable!("the initializer path follows nested local scopes")
      };
      current = nested;
    }
    let suffix = current.split_off(initializer);
    current.push(Stmt::Locals(self.binding, suffix, LocalScopeEnd::Shared));
    *statement = body.pop().unwrap();
  }
}

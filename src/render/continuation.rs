//! Find the shared continuation of a conditional with branch-local setup.

use super::branch_arms;
use crate::ir::{has_free_break, Expr, Stmt};
use crate::registers::Registers;

pub(super) struct SharedContinuation<'a> {
  pub arms: Vec<(&'a Expr, &'a [Stmt])>,
  pub otherwise: &'a [Stmt],
  pub setup_arm: usize,
  pub local_guards: usize,
  pub local_tail: &'a [Stmt],
}

pub(super) fn empty(body: &[Stmt]) -> bool {
  body.iter().all(|stmt| matches!(stmt, Stmt::Empty))
}

pub(super) fn terminal_return(mut body: &[Stmt]) -> bool {
  while let Some(Stmt::Locals(_, inner, _)) = body.last() {
    body = inner;
  }
  matches!(body.last(), Some(Stmt::Return { .. }))
}

fn trailing_branch(mut body: &[Stmt]) -> Option<(&Stmt, Registers)> {
  let mut locals = Registers::EMPTY;
  loop {
    match body.last()? {
      Stmt::Locals(slots, inner, _) => {
        locals |= *slots;
        body = inner;
      }
      stmt @ (Stmt::If(..) | Stmt::ElseIf(..)) => return Some((stmt, locals)),
      _ => return None,
    }
  }
}

pub(super) fn find(stmt: &Stmt, captured: Registers) -> Option<SharedContinuation<'_>> {
  let (arms, otherwise) = branch_arms(stmt);
  for (setup_arm, (_, arm)) in arms.iter().enumerate() {
    let shared = &arms[setup_arm + 1..];
    if shared.is_empty() && empty(otherwise) {
      break;
    }
    let Some((nested, shadowed)) = trailing_branch(arm) else {
      continue;
    };
    let (inside, nested_tail) = branch_arms(nested);
    let Some(local) = inside.strip_suffix(shared) else {
      continue;
    };
    let local_tail = if nested_tail == otherwise || empty(nested_tail) && empty(otherwise) {
      &[][..]
    } else if shared.is_empty() {
      // The nested arm can do its own work before falling through to
      // the shared tail, provided there are no intervening shared tests.
      let Some(prefix) = nested_tail.strip_suffix(otherwise) else {
        continue;
      };
      prefix
    } else {
      continue;
    };
    if local.is_empty()
      || shadowed & captured != Registers::EMPTY
      || has_free_break(std::slice::from_ref(stmt))
    {
      continue;
    }
    // The outer copy runs after the inner arm's bindings have gone out of
    // scope. A shared test or statement must not use any of those bindings.
    let reads = shared
      .iter()
      .fold(Registers::EMPTY, |slots, (test, _)| slots | test.reads());
    let used = shared
      .iter()
      .flat_map(|(_, body)| body.iter())
      .chain(otherwise)
      .fold(reads, |slots, stmt| slots | stmt.free_registers());
    if used & shadowed == Registers::EMPTY {
      return Some(SharedContinuation {
        arms,
        otherwise,
        setup_arm,
        local_guards: local.len(),
        local_tail,
      });
    }
  }
  None
}

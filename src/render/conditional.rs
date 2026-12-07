//! Preserve test order and shared continuations while selecting a source layout.

use super::{branch_arms, continuation, guard, logical_terms, LayoutChoice};
use crate::ir::{binary, invert_guard, negate, Expr, Node, Stmt};
use crate::pass::Plan as PlanPass;
use crate::registers::Registers;
use std::borrow::Cow;

type Arm<'a> = (Cow<'a, Expr>, &'a [Stmt]);

pub(super) enum Plan<'a> {
  Arms {
    arms: Vec<Arm<'a>>,
    otherwise: &'a [Stmt],
  },
  LocalGuard(guard::LocalGuard<'a>),
  SharedContinuation {
    shared: continuation::SharedContinuation<'a>,
    explicit_exit: bool,
  },
  Value {
    target: usize,
    value: Expr,
  },
}

pub(super) struct PlanConditional<'stmt, 'context, 'code> {
  pub statement: &'stmt Stmt,
  pub node: &'context Node<'code>,
  pub locals: Registers,
  pub register_count: usize,
}

impl<'stmt, Choose: FnMut(LayoutChoice) -> bool> PlanPass<Choose>
  for PlanConditional<'stmt, '_, '_>
{
  type Output = Option<Plan<'stmt>>;

  fn plan(&self, mut choose: Choose) -> Self::Output {
    let Self {
      statement: stmt,
      node: n,
      locals,
      register_count,
    } = *self;
    if let Some(plan) = guard::local_guard(stmt, n, locals, register_count, &mut choose) {
      return Some(Plan::LocalGuard(plan));
    }
    if let Some(plan) = continuation_plan(stmt, n.captured, &mut choose) {
      return Some(plan);
    }
    if let Some((target, value)) = shared_branch_value(stmt) {
      if choose(LayoutChoice::ShortcutAssignment) {
        return Some(Plan::Value { target, value });
      }
    }
    let shared = shared_guard(stmt).and_then(|(test, yes, no)| {
      let forward = choose(LayoutChoice::SharedGuard);
      if !no.is_empty() && choose(LayoutChoice::SharedGuardSwapped) {
        Some((invert_guard(test), no, yes))
      } else {
        forward.then_some((test, yes, no))
      }
    });
    let returned = guard::shared_return(stmt).filter(|_| choose(LayoutChoice::SharedReturn));
    if let Some((test, yes, no)) = returned.map(|(test, yes)| (test, yes, &[][..])).or(shared) {
      return Some(Plan::Arms {
        arms: vec![(Cow::Owned(test), yes)],
        otherwise: no,
      });
    }
    let (arms, tail) = branch_arms(stmt);
    let (test, body, exit) = guard::terminal_break_arm(tail, &n.f.code)?;
    choose(LayoutChoice::TerminalBreakElse).then(|| Plan::Arms {
      arms: arms
        .into_iter()
        .map(|(test, body)| (Cow::Borrowed(test), body))
        .chain([(Cow::Owned(test), body)])
        .collect(),
      otherwise: exit,
    })
  }
}

fn continuation_plan<'a>(
  stmt: &'a Stmt,
  captured: Registers,
  choose: &mut impl FnMut(LayoutChoice) -> bool,
) -> Option<Plan<'a>> {
  let shared = continuation::find(stmt, captured)?;
  if shared.local_guards == 1 && shared.local_tail.is_empty() {
    let (guard, setup) = shared.arms[shared.setup_arm];
    if let [nested] = setup {
      if let Some(&(test, branch)) = branch_arms(nested).0.first() {
        if choose(LayoutChoice::SharedContinuationGuard) {
          let condition = binary("and", guard.clone(), test.clone());
          let mut arms: Vec<_> = shared
            .arms
            .into_iter()
            .map(|(test, body)| (Cow::Borrowed(test), body))
            .collect();
          arms[shared.setup_arm] = (Cow::Owned(condition), branch);
          return Some(Plan::Arms {
            arms,
            otherwise: shared.otherwise,
          });
        }
      }
    }
  }
  let explicit_exit = choose(LayoutChoice::SharedContinuation(true));
  let implicit_exit =
    continuation::empty(shared.otherwise) && choose(LayoutChoice::SharedContinuation(false));
  (explicit_exit || implicit_exit).then_some(Plan::SharedContinuation {
    shared,
    explicit_exit,
  })
}

pub(super) fn shared_guard(stmt: &Stmt) -> Option<(Expr, &[Stmt], &[Stmt])> {
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  // Follow the path that bypasses the repeated block. Combining the
  // tests preserves their order and evaluates each test at most once.
  for (positive, mut next, shared) in [
    (true, yes.as_slice(), no.as_slice()),
    (false, no.as_slice(), yes.as_slice()),
  ] {
    if !matches!(next, [Stmt::If(..)]) {
      continue;
    }
    let mut merged = false;
    let mut condition = if positive {
      test.clone()
    } else {
      invert_guard(test.clone())
    };
    while let [Stmt::If(test, yes, no)] = next {
      let test = if no == shared {
        next = yes;
        test.clone()
      } else if yes == shared {
        next = no;
        invert_guard(test.clone())
      } else {
        break;
      };
      condition = binary("and", condition, test);
      merged = true;
    }
    if merged {
      return Some(if next.is_empty() {
        (invert_guard(condition), shared, next)
      } else {
        (condition, next, shared)
      });
    }
  }
  None
}

pub(super) fn shared_branch_value(stmt: &Stmt) -> Option<(usize, Expr)> {
  fn assignment(arm: &[Stmt]) -> Option<(usize, &Expr)> {
    let [Stmt::Set(targets, values)] = arm else {
      return None;
    };
    let ([Expr::Reg(dst) | Expr::RetainedLocal(dst)], [value]) =
      (targets.as_slice(), values.as_slice())
    else {
      return None;
    };
    Some((*dst, value))
  }
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  let (dst, yes) = assignment(yes)?;
  let (other, no) = assignment(no)?;
  if dst != other {
    return None;
  }
  // A shared fallback can be reached directly or after evaluating a
  // prefix of the other arm. Keep that prefix short-circuited by the test.
  for (positive, extended, shared) in [(true, yes, no), (false, no, yes)] {
    let Expr::Binary(operator @ ("or" | "and"), ..) = extended else {
      continue;
    };
    let mut whole = Vec::new();
    let mut suffix = Vec::new();
    logical_terms(extended, operator, &mut whole);
    logical_terms(shared, operator, &mut suffix);
    if let Some((head, rest)) = whole
      .strip_suffix(suffix.as_slice())
      .and_then(<[_]>::split_first)
    {
      let prefix = rest.iter().fold((*head).clone(), |left, right| {
        binary(operator, left, (*right).clone())
      });
      let gate = if (*operator == "or") == positive {
        test.clone()
      } else {
        negate(test.clone())
      };
      let op = if *operator == "or" { "and" } else { "or" };
      return Some((
        dst,
        binary(operator, binary(op, gate, prefix), shared.clone()),
      ));
    }
  }
  None
}

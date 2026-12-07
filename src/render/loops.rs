//! Select loop headers and exit tests independently of Lua text generation.

use super::{fits_expression, guard, LayoutChoice};
use crate::ir::{binary, invert_guard, ConditionalScope, Expr, Stmt};
use crate::pass::Plan;
use crate::registers::Registers;
use std::borrow::Cow;

pub(super) enum While<'a> {
  CapturedRepeat(&'a [Stmt]),
  Header {
    condition: Cow<'a, Expr>,
    body: &'a [Stmt],
  },
  Setup {
    setup: &'a [Stmt],
    test: ExitTest<'a>,
    body: &'a [Stmt],
  },
}

pub(super) enum ExitTest<'a> {
  ContinueWhen(&'a Expr),
  BreakWhen(Expr),
}

pub(super) struct PlanWhile<'stmt, 'context> {
  pub setup: &'stmt [Stmt],
  pub condition: &'stmt Expr,
  pub body: &'stmt [Stmt],
  pub scope: Option<&'context ConditionalScope>,
  pub declared: Registers,
}

impl<'stmt, Choose: FnOnce(LayoutChoice) -> bool> Plan<Option<Choose>> for PlanWhile<'stmt, '_> {
  type Output = While<'stmt>;

  fn plan(&self, choose: Option<Choose>) -> Self::Output {
    let Self {
      setup,
      condition,
      body,
      scope,
      declared,
    } = *self;
    if setup.is_empty()
      && matches!(condition, Expr::Bool(true))
      && scope.is_some_and(|scope| {
        scope.closes_after_test && captured_until(body, scope.first_local, false)
      })
    {
      return While::CapturedRepeat(body);
    }
    let alternative = choose.and_then(|choose| {
      let (first, rest) = body.split_first()?;
      let test = guard::break_condition(first)?;
      let used = condition.reads() | test.reads();
      let (test, choice) = if setup.is_empty() {
        (
          binary("and", condition.clone(), invert_guard(test)),
          LayoutChoice::LoopHeaderGuard,
        )
      } else {
        (
          binary("or", invert_guard(condition.clone()), test),
          LayoutChoice::SharedLoopBreak,
        )
      };
      // The leading break guard has no intervening evaluation or binding.
      (used & !declared == Registers::EMPTY && fits_expression(&test) && choose(choice))
        .then_some((test, rest))
    });
    match (setup, alternative) {
      ([], Some((test, body))) => While::Header {
        condition: Cow::Owned(test),
        body,
      },
      ([], None) => While::Header {
        condition: Cow::Borrowed(condition),
        body,
      },
      (_, Some((test, body))) => While::Setup {
        setup,
        test: ExitTest::BreakWhen(test),
        body,
      },
      (_, None) => While::Setup {
        setup,
        test: ExitTest::ContinueWhen(condition),
        body,
      },
    }
  }
}

fn captured_until(body: &[Stmt], base: usize, has_locals: bool) -> bool {
  match body.last() {
    Some(Stmt::Locals(slots, body, ..)) => {
      captured_until(body, base, has_locals || slots.contains(base))
    }
    Some(Stmt::If(_, yes, no)) if has_locals && no.is_empty() => {
      matches!(yes.as_slice(), [prefix @ .., Stmt::Break] if prefix.iter().all(|stmt|
        matches!(stmt, Stmt::Close { slots, .. } if *slots == Registers::EMPTY)))
    }
    _ => false,
  }
}

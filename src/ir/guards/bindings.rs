//! Recover locals that remain allocated across a value-producing guard.
use crate::ir::{Expr, Lift, Stmt};
use crate::pass::{Analyze, Transform};
use crate::registers::{range, Registers};
use std::ops::Range;
use Expr::{Reg, K};

pub(in crate::ir) struct RetainGuardBindings<'state, 'code> {
  pub lift: &'state Lift<'code>,
  pub next: usize,
  pub end: usize,
}

struct AnalyzeGuardBindings<'state, 'code> {
  lift: &'state Lift<'code>,
  next: usize,
  end: usize,
}

struct GuardBindings {
  locals: Registers,
  initializers: Range<usize>,
}

impl Analyze<(&[Stmt], &Expr)> for AnalyzeGuardBindings<'_, '_> {
  type Facts = Option<GuardBindings>;

  fn analyze(&self, (prefix, test): (&[Stmt], &Expr)) -> Self::Facts {
    let allocation = self.join_frame()?;
    let tested = test.reads();
    // The test's own scratch writes can follow the enclosing initializers.
    let first_setup = prefix
      .iter()
      .rposition(|stmt| match stmt {
        Stmt::Set(to, _) => {
          !matches!(to.as_slice(), [Reg(slot)] if *slot >= allocation && tested.contains(*slot))
        }
        _ => true,
      })
      .map_or(0, |index| index + 1);
    let (start, first) = initializer_prefix(&prefix[..first_setup], allocation);
    // The ordinary value rewrites already handle locals read by the test
    // or live after the join. Preserve writes to the other reserved slots.
    let locals = range(first, allocation) & !(tested | self.lift.live_at(self.next));
    (locals != Registers::EMPTY).then_some(GuardBindings {
      locals,
      initializers: start..first_setup,
    })
  }
}

impl AnalyzeGuardBindings<'_, '_> {
  fn join_frame(&self) -> Option<usize> {
    let Self { lift, next, end } = *self;
    if next >= end {
      return None;
    }
    lift
      .assignment_reuse_base(next, end, false)
      .or_else(|| lift.prepared_value_base(next, end))
      .or_else(|| {
        // A following direct test can branch before any operand is loaded.
        let (op, ..) = lift.ins(next)?;
        (matches!(op, 23..=26) && next + 2 < end && lift.ins(next + 1)?.0 == 22)
          .then(|| lift.assignment_reuse_base(next + 2, end, false))
          .flatten()
      })
  }
}

fn initializer_prefix(prefix: &[Stmt], allocation: usize) -> (usize, usize) {
  let mut first = allocation;
  let mut start = prefix.len();
  for (index, stmt) in prefix.iter().enumerate().rev() {
    let Stmt::Set(targets, values) = stmt else {
      break;
    };
    let Some(base) = first
      .checked_sub(targets.len())
      .filter(|_| !targets.is_empty())
    else {
      break;
    };
    // A call can read its operands from the slots it initializes.
    let initialized_call = matches!(values.as_slice(),
      [Expr::Call(_, _, allocated) | Expr::Method(_, _, _, allocated)] if *allocated == base)
      && targets
        .iter()
        .zip(base..first)
        .all(|(target, reg)| matches!(target, Reg(r) if *r == reg));
    if stmt.local_initializer() != Some(range(base, first)) && !initialized_call {
      break;
    }
    first = base;
    start = index;
  }
  (start, first)
}

impl Transform<(&mut [Stmt], &mut Stmt)> for RetainGuardBindings<'_, '_> {
  type Output = ();

  fn apply(&self, (prefix, branch): (&mut [Stmt], &mut Stmt)) {
    let Stmt::If(test, yes, no) = branch else {
      return;
    };
    let Some(GuardBindings {
      locals,
      initializers,
    }) = (AnalyzeGuardBindings {
      lift: self.lift,
      next: self.next,
      end: self.end,
    })
    .analyze((prefix, test))
    else {
      return;
    };
    retain_writes(yes, locals);
    retain_writes(no, locals);
    for stmt in &mut prefix[initializers] {
      if stmt
        .local_initializer()
        .is_some_and(|slots| slots & !locals == Registers::EMPTY)
      {
        if let Stmt::Set(_, values) = stmt {
          if let [value @ (Expr::Nil | Expr::Bool(_) | K(_))] = values.as_mut_slice() {
            *value = Expr::RetainedInitializer(Box::new(std::mem::replace(value, Expr::Nil)));
          }
        }
      }
    }
  }
}

fn retain_writes(body: &mut [Stmt], locals: Registers) {
  for stmt in body {
    match stmt {
      Stmt::Set(targets, _) => {
        for target in targets {
          if let Reg(reg) = target {
            if locals.contains(*reg) {
              *target = Expr::RetainedLocal(*reg);
            }
          }
        }
      }
      Stmt::If(_, yes, no) => {
        retain_writes(yes, locals);
        retain_writes(no, locals);
      }
      _ => {}
    }
  }
}

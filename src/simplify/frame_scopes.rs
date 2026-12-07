//! Recover consecutive lexical bindings that use the same register frame.

use super::allocation::operand_frame_base;
use super::scopes::preserves_declaration_frame;
use super::{before, captures, live_in};
use crate::ir::{Expr, Stmt};
use crate::pass::{Plan, Transform};
use crate::registers::{range, Registers as Live};
use std::ops::Range;

pub(super) struct RecoverFrameScopes {
  pub occupied: Live,
  pub roundtrip: bool,
}

struct PlanFrameScopes {
  occupied: Live,
  roundtrip: bool,
}

#[derive(Clone, Copy)]
struct Declaration {
  at: usize,
  bindings: Live,
  occupied_before: Live,
}

struct FrameScopeExit {
  span: Range<usize>,
  bindings: Live,
  enclosing: Live,
}

impl Plan<&[Stmt]> for PlanFrameScopes {
  type Output = Vec<FrameScopeExit>;

  fn plan(&self, body: &[Stmt]) -> Self::Output {
    let live_at: Vec<_> = body
      .iter()
      .rev()
      .scan(Live::EMPTY, |live, statement| {
        *live = live_in(statement, *live, Live::ALL);
        Some(*live)
      })
      .collect();
    let mut occupied = self.occupied;
    let mut declarations = [None; 256];
    let mut exits = Vec::new();
    let mut finished: Vec<Range<usize>> = Vec::new();
    for (index, (statement, live)) in body.iter().zip(live_at.into_iter().rev()).enumerate() {
      if let Some(base) = operand_frame_base(statement).filter(|&base| base < declarations.len()) {
        if let Some(declaration) = declarations[base] {
          if let Some(exit) = self.exit(body, declaration, base, index, live) {
            let after = finished.partition_point(|span| span.end <= exit.span.start);
            if finished
              .get(after)
              .is_none_or(|span| span.start >= exit.span.start)
            {
              finished.truncate(after);
              finished.push(exit.span.clone());
              // Earlier accesses in the recovered scope no longer keep
              // its registers occupied in the continuation.
              let below = Live::below(base);
              occupied =
                (occupied & below) | (declaration.occupied_before & !below) | exit.enclosing;
              declarations[base..].fill(None);
              exits.push(exit);
            }
          }
        }
      }
      if let Some((base, bindings)) = declaration_slots(statement, occupied) {
        declarations[base] = Some(Declaration {
          at: index,
          bindings,
          occupied_before: occupied,
        });
      }
      occupied |= statement.free_registers();
    }
    exits
  }
}

impl PlanFrameScopes {
  fn exit(
    &self,
    body: &[Stmt],
    declaration: Declaration,
    base: usize,
    end: usize,
    live: Live,
  ) -> Option<FrameScopeExit> {
    let span = declaration.at..end;
    let reused = !Live::below(base);
    let enclosing = live & !declaration.occupied_before;
    if live & reused != Live::EMPTY || self.roundtrip && enclosing != Live::EMPTY {
      return None;
    }
    let [Stmt::Set(_, values), uses @ ..] = &body[span.clone()] else {
      return None;
    };
    let top = base + declaration.bindings.count();
    let owns_frame = match values.as_slice() {
      [Expr::Table {
        base: allocated, ..
      }] => *allocated == base,
      [Expr::Call(_, _, allocated) | Expr::Method(_, _, _, allocated)] => {
        *allocated == base && uses.iter().any(|stmt| uses_higher_frame(stmt, top))
      }
      [Expr::Nil | Expr::Bool(_) | Expr::K(_) | Expr::Unary(..) | Expr::Binary(..)] => {
        uses.iter().any(
          |stmt| matches!(stmt, Stmt::For(first, ..) | Stmt::Each(first, ..) if *first >= top + 3),
        )
      }
      _ => false,
    };
    (owns_frame
      && uses
        .iter()
        .all(|stmt| preserves_declaration_frame(stmt, declaration.bindings, top, false, false))
      && captures(uses) & reused == Live::EMPTY
      && before(&body[span.clone()], Live::EMPTY, Live::ALL) & reused == Live::EMPTY)
      .then_some(FrameScopeExit {
        span,
        bindings: declaration.bindings,
        enclosing,
      })
  }
}

fn uses_higher_frame(statement: &Stmt, top: usize) -> bool {
  let uses = |body: &[Stmt]| body.iter().any(|stmt| uses_higher_frame(stmt, top));
  operand_frame_base(statement).is_some_and(|frame| frame >= top)
    || match statement {
      Stmt::If(_, yes, no) => uses(yes) || uses(no),
      Stmt::ElseIf(arms, tail) => uses(tail) || arms.iter().any(|(_, arm)| uses(arm)),
      Stmt::Locals(_, body, _) => uses(body),
      _ => false,
    }
}

fn declaration_slots(statement: &Stmt, occupied: Live) -> Option<(usize, Live)> {
  let Stmt::Set(targets, _) = statement else {
    return None;
  };
  let [Expr::Reg(base), ..] = targets.as_slice() else {
    return None;
  };
  let bindings = statement.local_initializer()?;
  let end = base + targets.len();
  (end <= 256
    && bindings == range(*base, end)
    && bindings & occupied == Live::EMPTY
    && targets
      .iter()
      .zip(*base..end)
      .all(|(target, register)| matches!(target, Expr::Reg(slot) if *slot == register)))
  .then_some((*base, bindings))
}

impl Transform<&mut Vec<Stmt>> for RecoverFrameScopes {
  type Output = ();

  fn apply(&self, body: &mut Vec<Stmt>) {
    let exits = PlanFrameScopes {
      occupied: self.occupied,
      roundtrip: self.roundtrip,
    }
    .plan(body.as_slice());
    if exits.is_empty() {
      return;
    }
    let mut source = std::mem::take(body).into_iter().enumerate();
    let mut output: Vec<(usize, Stmt)> = Vec::new();
    let mut next = 0;
    for FrameScopeExit {
      span,
      bindings,
      enclosing,
    } in exits
    {
      output.extend(source.by_ref().take(span.end - next));
      next = span.end;
      let first = output.partition_point(|(index, _)| *index < span.start);
      let inner = output.drain(first..).map(|(_, stmt)| stmt).collect();
      if enclosing != Live::EMPTY {
        // Readable mode can discard a nil initializer for a lower slot.
        // Restore its declaration outside the scope that needs to end.
        let targets = (0..256)
          .filter(|&slot| enclosing.contains(slot))
          .map(Expr::Reg)
          .collect();
        output.push((span.start, Stmt::Set(targets, vec![Expr::Nil])));
      }
      output.push((span.start, Stmt::locals(bindings, inner)));
    }
    output.extend(source);
    body.extend(output.into_iter().map(|(_, statement)| statement));
  }
}

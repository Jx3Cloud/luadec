//! Recover consecutive lexical bindings that use the same register frame.

use super::allocation::operand_frame_base;
use super::scopes::preserves_declaration_frame;
use super::{before, captures, live_in};
use crate::ir::{Expr, LocalScopeEnd, Stmt};
use crate::pass::{Analyze, Plan, Transform};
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

pub(crate) struct RecoverLiteralFrameScopes {
  pub incoming: Live,
}

struct AnalyzeLiteralFrameExits {
  incoming: Live,
}

impl Analyze<&[Stmt]> for AnalyzeLiteralFrameExits {
  type Facts = Vec<FrameScopeExit>;

  fn analyze(&self, body: &[Stmt]) -> Self::Facts {
    let live_at = initial_liveness(body);
    let mut first_uses = [None; 256];
    let mut exits: Vec<FrameScopeExit> = Vec::new();
    for (end, (statement, live)) in body.iter().zip(live_at.into_iter().rev()).enumerate() {
      if let Some(exit) = self.exit(body, &first_uses, end, live).filter(|exit| {
        exits
          .last()
          .is_none_or(|earlier| earlier.span.end <= exit.span.start)
      }) {
        for register in exit.bindings.iter() {
          first_uses[register] = None;
        }
        exits.push(exit);
      }
      for register in statement.free_registers().iter() {
        first_uses[register].get_or_insert(end);
      }
    }
    exits
  }
}

impl AnalyzeLiteralFrameExits {
  fn exit(
    &self,
    body: &[Stmt],
    first_uses: &[Option<usize>; 256],
    end: usize,
    live: Live,
  ) -> Option<FrameScopeExit> {
    let Stmt::Set(targets, values) = &body[end] else {
      return None;
    };
    let ([Expr::Global(_) | Expr::Up(_)], [Expr::Closure { base, .. }]) =
      (targets.as_slice(), values.as_slice())
    else {
      return None;
    };
    // A store of a newly allocated closure can start below the preceding
    // operand frame. The slots it reuses must be free at this point.
    let base = *base;
    let top = operand_frame_base(body.get(end.checked_sub(1)?)?)?;
    if base >= top || top > first_uses.len() || live & !Live::below(base) != Live::EMPTY {
      return None;
    }
    let start = first_uses[base]?;
    let bindings = range(base, top);
    let (initializers, uses) = body.get(start..end)?.split_at_checked(top - base)?;
    if self.incoming & bindings != Live::EMPTY
      || uses.is_empty()
      || !initializers
        .iter()
        .zip(base..top)
        .enumerate()
        .all(|(offset, (stmt, slot))| {
          first_uses[slot] == Some(start + offset) && stmt.literal_initializer() == Some(slot)
        })
      || !uses
        .iter()
        .all(|stmt| preserves_declaration_frame(stmt, bindings, top, false, false))
      || captures(uses) & !Live::below(base) != Live::EMPTY
      || before(&body[start..end], Live::EMPTY, Live::ALL) & !Live::below(base) != Live::EMPTY
    {
      return None;
    }
    Some(FrameScopeExit {
      span: start..end,
      bindings,
      enclosing: Live::EMPTY,
    })
  }
}

impl Transform<&mut Vec<Stmt>> for RecoverLiteralFrameScopes {
  type Output = ();

  fn apply(&self, body: &mut Vec<Stmt>) {
    let exits = AnalyzeLiteralFrameExits {
      incoming: self.incoming,
    }
    .analyze(body);
    for exit in exits.into_iter().rev() {
      let start = exit.span.start;
      let scope = body.drain(exit.span).collect();
      body.insert(
        start,
        Stmt::Locals(exit.bindings, scope, LocalScopeEnd::BeforeReuse),
      );
    }
  }
}

fn initial_liveness(body: &[Stmt]) -> Vec<Live> {
  body
    .iter()
    .rev()
    .scan(Live::EMPTY, |live, statement| {
      *live = live_in(statement, *live, Live::ALL);
      Some(*live)
    })
    .collect()
}

impl Plan<&[Stmt]> for PlanFrameScopes {
  type Output = Vec<FrameScopeExit>;

  fn plan(&self, body: &[Stmt]) -> Self::Output {
    let live_at = initial_liveness(body);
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

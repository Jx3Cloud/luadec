//! Recover consecutive lexical bindings that use the same register frame.

use super::allocation::{guard_call_at, operand_frame_base};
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

pub(crate) struct RecoverTableFrameScopes {
  pub incoming: Live,
  pub captured: Live,
}

struct PlanFrameScopes {
  occupied: Live,
  roundtrip: bool,
  table_reuse: Option<Live>,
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
  later_bindings: Vec<(usize, Live)>,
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
    let base = stored_closure_frame_base(&body[end])?;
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
      later_bindings: Vec::new(),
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
    apply_exits(body, exits, LocalScopeEnd::BeforeReuse);
  }
}

fn stored_closure_frame_base(statement: &Stmt) -> Option<usize> {
  let Stmt::Set(targets, values) = statement else {
    return None;
  };
  let ([target], [Expr::Closure { base, .. }]) = (targets.as_slice(), values.as_slice()) else {
    return None;
  };
  match target {
    Expr::Global(_) | Expr::Up(_) => Some(*base),
    Expr::Field(receiver, key) if matches!(receiver.as_ref(), Expr::Global(_)) => {
      let Expr::K(index) = key.as_ref() else {
        return None;
      };
      // The receiver takes one slot before the closure. A key that
      // exceeds the RK range takes a second slot.
      base.checked_sub(1 + usize::from(*index >= 256))
    }
    _ => None,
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
      let reuse = operand_frame_base(statement)
        .or_else(|| {
          self
            .roundtrip
            .then(|| stored_closure_frame_base(statement))
            .flatten()
        })
        .or_else(|| {
          if self.roundtrip && self.table_reuse.is_none() {
            guarded_call_frame(statement)
          } else {
            None
          }
        });
      if let Some(base) = reuse.filter(|&base| base < declarations.len()) {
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

fn guarded_call_frame(statement: &Stmt) -> Option<usize> {
  let Stmt::If(
    test @ (Expr::Reg(_) | Expr::RetainedLocal(_) | Expr::Binary("and" | "or", ..)),
    yes,
    no,
  ) = statement
  else {
    return None;
  };
  let ([Stmt::Call { base, .. }], []) = (yes.as_slice(), no.as_slice()) else {
    return None;
  };
  // The guard can use temporary operands. If it reads only lower
  // locals, the guarded call still identifies the first free slot.
  (test.reads() & !Live::below(*base) == Live::EMPTY).then_some(*base)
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
    if let Some(captured) = self.table_reuse {
      // Reuse the table's slot for a later binding or a closure store.
      // This pass runs before global capture information fixes the frame.
      let initializes_table =
        captured.contains(base) && body[end].table_destination() == Some(base);
      let stores_closure = stored_closure_frame_base(&body[end]) == Some(base);
      if !matches!(values.as_slice(), [Expr::Table { .. }])
        || !(initializes_table || stores_closure)
      {
        return None;
      }
    }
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
    let computed_frame = self.roundtrip
      && !owns_frame
      && matches!(
        values.as_slice(),
        [Expr::Nil
          | Expr::Bool(_)
          | Expr::K(_)
          | Expr::Unary(..)
          | Expr::Binary(..)
          | Expr::Field(..)
          | Expr::RetainedInitializer(..)]
      );
    if (!owns_frame && !computed_frame)
      || captures(&body[span.clone()]) & reused != Live::EMPTY
      || before(&body[span.clone()], Live::EMPTY, Live::ALL) & reused != Live::EMPTY
    {
      return None;
    }
    let later_bindings = if computed_frame || self.table_reuse.is_some() {
      let declarations = frame_declarations(declaration, top, uses)?;
      // Computed initializers can occupy registers that look like
      // temporary writes. Require an allocation above all the inferred
      // locals before placing their scope around the earlier statements.
      let frame_top = top
        + declarations
          .iter()
          .map(|(_, slots)| slots.count())
          .sum::<usize>();
      if computed_frame && !uses.iter().any(|stmt| uses_higher_frame(stmt, frame_top)) {
        return None;
      }
      declarations
    } else {
      if !uses
        .iter()
        .all(|stmt| preserves_declaration_frame(stmt, declaration.bindings, top, false, false))
      {
        return None;
      }
      Vec::new()
    };
    Some(FrameScopeExit {
      span,
      bindings: declaration.bindings,
      enclosing,
      later_bindings,
    })
  }
}

fn frame_declarations(
  first: Declaration,
  mut top: usize,
  uses: &[Stmt],
) -> Option<Vec<(usize, Live)>> {
  let mut locals = first.bindings;
  let mut used = first.occupied_before | locals;
  let mut declarations = Vec::new();
  for (offset, statement) in uses.iter().enumerate() {
    if !preserves_declaration_frame(statement, locals, top, false, false) {
      return None;
    }
    // A first write to the next free slot can extend the frame. All
    // later allocations must still fit above that declaration.
    if let Some((_, bindings)) = declaration_slots(statement, used).filter(|(base, _)| *base == top)
    {
      top += bindings.count();
      locals |= bindings;
      declarations.push((first.at + 1 + offset, bindings));
    }
    used |= statement.free_registers();
  }
  Some(declarations)
}

fn uses_higher_frame(statement: &Stmt, top: usize) -> bool {
  let uses = |body: &[Stmt]| body.iter().any(|stmt| uses_higher_frame(stmt, top));
  operand_frame_base(statement).is_some_and(|frame| frame >= top)
    || match statement {
      Stmt::If(test, yes, no) => guard_call_at(test, top) || uses(yes) || uses(no),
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
      table_reuse: None,
    }
    .plan(body.as_slice());
    apply_exits(body, exits, LocalScopeEnd::Inferred);
  }
}

impl Transform<&mut Vec<Stmt>> for RecoverTableFrameScopes {
  type Output = ();

  fn apply(&self, body: &mut Vec<Stmt>) {
    if self.captured == Live::EMPTY {
      return;
    }
    let exits = PlanFrameScopes {
      occupied: self.incoming,
      roundtrip: true,
      table_reuse: Some(self.captured),
    }
    .plan(body.as_slice());
    apply_exits(body, exits, LocalScopeEnd::BeforeReuse);
  }
}

fn apply_exits(body: &mut Vec<Stmt>, exits: Vec<FrameScopeExit>, end: LocalScopeEnd) {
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
    later_bindings,
  } in exits
  {
    output.extend(source.by_ref().take(span.end - next));
    next = span.end;
    let first = output.partition_point(|(index, _)| *index < span.start);
    for (at, slots) in later_bindings.into_iter().rev() {
      let start = output.partition_point(|(index, _)| *index < at);
      let body = output
        .drain(start..)
        .map(|(_, statement)| statement)
        .collect();
      output.push((at, Stmt::Locals(slots, body, LocalScopeEnd::Shared)));
    }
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
    output.push((span.start, Stmt::Locals(bindings, inner, end)));
  }
  output.extend(source);
  body.extend(output.into_iter().map(|(_, statement)| statement));
}

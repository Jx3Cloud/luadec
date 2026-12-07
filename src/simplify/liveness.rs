//! Backwards transfer of register liveness through structured statements.
use crate::ir::{Capture, Expr, Stmt};
use crate::registers::{slot as bit, Registers as Live};
use Expr::*;

impl Expr {
  pub fn reads(&self) -> Live {
    match self {
      Reg(r) | RetainedLocal(r) => bit(*r),
      Field(a, b) | Binary(_, a, b, _) => a.reads() | b.reads(),
      Call(f, args, _) | Method(f, _, args, _) => f.reads() | reads(args),
      Unary(_, a) | Spread(a) | SingleResult(a) => a.reads(),
      Table { fields, .. } => fields.iter().fold(Live::EMPTY, |m, (k, v)| {
        m | k.as_ref().map_or(Live::EMPTY, Expr::reads) | v.reads()
      }),
      Closure { captures, .. } => captures.iter().fold(Live::EMPTY, |m, c| {
        if let Capture::Local(r) = c {
          m | bit(*r)
        } else {
          m
        }
      }),
      _ => Live::EMPTY,
    }
  }
}

pub(super) fn reads(values: &[Expr]) -> Live {
  values.iter().fold(Live::EMPTY, |m, x| m | x.reads())
}

pub(crate) fn before(body: &[Stmt], after: Live, on_break: Live) -> Live {
  body
    .iter()
    .rev()
    .fold(after, |live, s| live_in(s, live, on_break))
}
fn loop_live(body: &[Stmt], exit: Live, defs: Live) -> Live {
  let mut live = exit;
  loop {
    let next = live | (before(body, live, exit) & !defs);
    if next == live {
      return live;
    }
    live = next;
  }
}
// Values that must still exist after evaluating a statement's operands.
pub(super) fn through(stmt: &Stmt, after: Live, on_break: Live) -> Live {
  match stmt {
    Stmt::Set(lhs, _) => lhs.iter().fold(after, |m, v| match v {
      Reg(r) | RetainedLocal(r) => m & !bit(*r),
      _ => m,
    }),
    Stmt::Return { .. } => Live::EMPTY,
    Stmt::Break => on_break,
    Stmt::If(_, yes, no) => before(yes, after, on_break) | before(no, after, on_break),
    Stmt::ElseIf(arms, tail) => {
      let mut live = before(tail, after, on_break);
      for (i, (test, body)) in arms.iter().enumerate() {
        live |= before(body, after, on_break);
        if i != 0 {
          live |= test.reads();
        }
      }
      live
    }
    Stmt::Locals(slots, b, ..) => {
      (after & *slots) | (before(b, after & !*slots, on_break) & !*slots)
    }
    Stmt::For(r, _, body, _) => loop_live(body, after, bit(*r)),
    Stmt::Each(r, n, _, body, _) => loop_live(
      body,
      after,
      (*r..r + n).fold(Live::EMPTY, |m, i| m | bit(i)),
    ),
    Stmt::Repeat(body, cond, ..) => {
      let mut head = Live::EMPTY;
      loop {
        let next = head | before(body, cond.reads() | after | head, after);
        if next == head {
          return head;
        }
        head = next;
      }
    }
    Stmt::While(setup, cond, body, ..) => {
      let mut head = after;
      loop {
        let next = head
          | before(
            setup,
            cond.reads() | after | before(body, head, after),
            after,
          );
        if head == next {
          return head;
        }
        head = next;
      }
    }
    _ => after,
  }
}
pub(super) fn closure_destination(lhs: &[Expr], rhs: &[Expr]) -> Live {
  match (lhs, rhs) {
    ([Reg(r)], [Closure { .. }]) => bit(*r),
    _ => Live::EMPTY,
  }
}

pub(super) fn live_in(stmt: &Stmt, after: Live, on_break: Live) -> Live {
  through(stmt, after, on_break)
    | match stmt {
      Stmt::Set(lhs, v) => {
        // CLOSURE replaces its destination before binding a recursive upvalue.
        (reads(v) & !closure_destination(lhs, v))
          | lhs
            .iter()
            .filter(|v| matches!(v, Field(..) | RetainedLocal(_)))
            .fold(Live::EMPTY, |m, x| m | x.reads())
      }
      Stmt::Return { values: v, .. } | Stmt::Each(_, _, v, ..) | Stmt::For(_, v, ..) => reads(v),
      Stmt::If(c, _, _) | Stmt::Call { expression: c, .. } => c.reads(),
      Stmt::ElseIf(arms, _) => arms[0].0.reads(),
      Stmt::List(r, _, v) => bit(*r) | reads(v),
      Stmt::Close { slots, .. } => *slots,
      Stmt::Break | Stmt::Empty | Stmt::Locals(..) | Stmt::While(..) | Stmt::Repeat(..) => {
        Live::EMPTY
      }
    }
}

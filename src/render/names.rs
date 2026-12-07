//! Track reads when naming a generated Lua local.

use crate::ir::{Expr, Stmt};
use crate::pass::Analyze;
use crate::registers::{slot, Registers};

pub(super) struct AnalyzeLocalReads;
pub(super) struct AnalyzeCalleeReads;

impl Analyze<&[Stmt]> for AnalyzeLocalReads {
  type Facts = Registers;

  fn analyze(&self, body: &[Stmt]) -> Registers {
    ReadKind::All.block(body)
  }
}

impl Analyze<&[Stmt]> for AnalyzeCalleeReads {
  type Facts = Registers;

  fn analyze(&self, body: &[Stmt]) -> Registers {
    ReadKind::Callee.block(body)
  }
}

impl AnalyzeLocalReads {
  pub fn suffix_reads(body: &[Stmt]) -> Vec<Registers> {
    body
      .iter()
      .rev()
      .scan(Registers::EMPTY, |reads, statement| {
        *reads |= ReadKind::All.statement(statement);
        Some(*reads)
      })
      .collect()
  }
}

#[derive(Clone, Copy)]
enum ReadKind {
  All,
  Callee,
}

impl ReadKind {
  fn block(self, body: &[Stmt]) -> Registers {
    body
      .iter()
      .fold(Registers::EMPTY, |reads, stmt| reads | self.statement(stmt))
  }

  fn statement(self, stmt: &Stmt) -> Registers {
    let block = |body: &[Stmt]| self.block(body);
    let read = |value: &Expr| self.expression(value);
    let values = |values: &[Expr]| values.iter().map(read).fold(Registers::EMPTY, |a, b| a | b);
    match stmt {
      Stmt::Set(targets, source) => {
        let target_reads = targets
          .iter()
          .filter(|target| !matches!(target, Expr::Reg(_) | Expr::RetainedLocal(_)))
          .map(read)
          .fold(Registers::EMPTY, |a, b| a | b);
        target_reads | values(source)
      }
      Stmt::Return { values: source, .. } => values(source),
      Stmt::Call { expression, .. } => read(expression),
      Stmt::List(table, _, source) => {
        let receiver = match self {
          Self::All => slot(*table),
          Self::Callee => Registers::EMPTY,
        };
        receiver | values(source)
      }
      Stmt::If(test, yes, no) => read(test) | block(yes) | block(no),
      Stmt::ElseIf(arms, tail) => arms.iter().fold(block(tail), |reads, (test, arm)| {
        reads | read(test) | block(arm)
      }),
      Stmt::For(_, bounds, body, _) | Stmt::Each(_, _, bounds, body, _) => {
        values(bounds) | block(body)
      }
      Stmt::Repeat(body, test, ..) => block(body) | read(test),
      Stmt::While(setup, test, body, _) => block(setup) | read(test) | block(body),
      Stmt::Locals(_, body, _) => block(body),
      Stmt::Break | Stmt::Empty | Stmt::Close { .. } => Registers::EMPTY,
    }
  }

  fn expression(self, expr: &Expr) -> Registers {
    match self {
      Self::All => expr.reads(),
      Self::Callee => callee_reads(expr),
    }
  }
}

fn callee_reads(expr: &Expr) -> Registers {
  let arguments = |first, args: &[Expr]| {
    args
      .iter()
      .fold(first, |reads, arg| reads | callee_reads(arg))
  };
  match expr {
    Expr::Call(callee, args, _) => {
      let read = match callee.as_ref() {
        Expr::Reg(r) | Expr::RetainedLocal(r) => slot(*r),
        _ => callee_reads(callee),
      };
      arguments(read, args)
    }
    Expr::Method(receiver, _, args, _) => arguments(callee_reads(receiver), args),
    Expr::Field(left, right) | Expr::Binary(_, left, right, _) => {
      callee_reads(left) | callee_reads(right)
    }
    Expr::Unary(_, value)
    | Expr::Spread(value)
    | Expr::SingleResult(value)
    | Expr::RetainedInitializer(value) => callee_reads(value),
    Expr::Table { fields, .. } => fields.iter().fold(Registers::EMPTY, |reads, (key, value)| {
      reads | key.as_ref().map_or(Registers::EMPTY, callee_reads) | callee_reads(value)
    }),
    _ => Registers::EMPTY,
  }
}

//! Track reads when naming a generated Lua local.

use crate::ir::{Expr, Stmt};
use crate::pass::Analyze;
use crate::registers::{slot, Registers};

pub(super) struct AnalyzeLocalReads;

impl Analyze<&[Stmt]> for AnalyzeLocalReads {
  type Facts = Registers;

  fn analyze(&self, body: &[Stmt]) -> Registers {
    body.iter().fold(Registers::EMPTY, |reads, statement| {
      reads | statement_reads(statement)
    })
  }
}

impl AnalyzeLocalReads {
  pub fn suffix_reads(body: &[Stmt]) -> Vec<Registers> {
    body
      .iter()
      .rev()
      .scan(Registers::EMPTY, |reads, statement| {
        *reads |= statement_reads(statement);
        Some(*reads)
      })
      .collect()
  }
}

fn expression_reads(values: &[Expr]) -> Registers {
  values
    .iter()
    .fold(Registers::EMPTY, |reads, value| reads | value.reads())
}

fn statement_reads(statement: &Stmt) -> Registers {
  let block = |body: &[Stmt]| AnalyzeLocalReads.analyze(body);
  match statement {
    Stmt::Set(targets, values) => {
      let target_reads = targets
        .iter()
        .filter(|target| !matches!(target, Expr::Reg(_) | Expr::RetainedLocal(_)))
        .fold(Registers::EMPTY, |reads, target| reads | target.reads());
      target_reads | expression_reads(values)
    }
    Stmt::Return { values, .. } => expression_reads(values),
    Stmt::Call { expression, .. } => expression.reads(),
    Stmt::List(table, _, values) => slot(*table) | expression_reads(values),
    Stmt::If(test, yes, no) => test.reads() | block(yes) | block(no),
    Stmt::ElseIf(arms, tail) => arms.iter().fold(block(tail), |reads, (test, arm)| {
      reads | test.reads() | block(arm)
    }),
    Stmt::For(_, bounds, body, _) | Stmt::Each(_, _, bounds, body, _) => {
      expression_reads(bounds) | block(body)
    }
    Stmt::Repeat(body, test, ..) => block(body) | test.reads(),
    Stmt::While(setup, test, body, _) => block(setup) | test.reads() | block(body),
    // Keep reads inside nested plans as well. Some layouts rebind a slot
    // while others keep the surrounding declaration in scope.
    Stmt::Locals(_, body, _) => block(body),
    Stmt::Break | Stmt::Empty | Stmt::Close { .. } => Registers::EMPTY,
  }
}

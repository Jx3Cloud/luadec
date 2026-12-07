use super::{Expr, Node, Stmt};
use crate::func::{Chunk, Constant};
use crate::source::OptimizationLevel;
use std::collections::HashMap;

#[derive(PartialEq, Eq, Hash)]
enum Key<'a> {
  Nil,
  Bool(bool),
  Number(u64),
  String(&'a [u8]),
}
impl<'a> From<&'a Constant> for Key<'a> {
  fn from(constant: &'a Constant) -> Self {
    match constant {
      Constant::Nil => Self::Nil,
      Constant::Bool(value) => Self::Bool(*value),
      Constant::Number(value) => Self::Number(*value),
      Constant::String(value) => Self::String(value),
    }
  }
}

fn constant_ids<'a>(a: &'a [Constant], b: &'a [Constant]) -> (Vec<usize>, Vec<usize>) {
  let mut known = HashMap::new();
  let mut map = |values: &'a [Constant]| -> Vec<_> {
    values
      .into_iter()
      .map(|value| {
        let next = known.len();
        *known.entry(Key::from(value)).or_insert(next)
      })
      .collect()
  };
  (map(a), map(b))
}

fn resolve_expr(expr: &mut Expr, ids: &[usize]) {
  match expr {
    Expr::K(index) | Expr::Global(index) => *index = ids[*index],
    Expr::Field(a, b) | Expr::Binary(_, a, b, _) => {
      resolve_expr(a, ids);
      resolve_expr(b, ids);
    }
    Expr::Unary(_, value)
    | Expr::Spread(value)
    | Expr::SingleResult(value)
    | Expr::RetainedInitializer(value) => resolve_expr(value, ids),
    Expr::Call(callee, args, _) | Expr::Method(callee, _, args, _) => {
      resolve_expr(callee, ids);
      resolve_exprs(args, ids);
    }
    Expr::Table { fields, .. } => {
      for (key, value) in fields {
        if let Some(key) = key {
          resolve_expr(key, ids);
        }
        resolve_expr(value, ids);
      }
    }
    Expr::Reg(_)
    | Expr::RetainedLocal(_)
    | Expr::Up(_)
    | Expr::Bool(_)
    | Expr::Nil
    | Expr::PaddedNil
    | Expr::Varargs
    | Expr::LegacyArgs
    | Expr::Closure { .. } => {}
  }
}

fn resolve_exprs(values: &mut [Expr], ids: &[usize]) {
  for value in values {
    resolve_expr(value, ids);
  }
}

fn resolve_body(body: &mut [Stmt], ids: &[usize]) {
  for stmt in body {
    match stmt {
      Stmt::Set(to, from) => {
        resolve_exprs(to, ids);
        resolve_exprs(from, ids);
      }
      Stmt::Return { values, .. } | Stmt::List(_, _, values) => resolve_exprs(values, ids),
      Stmt::Call { expression, .. } => resolve_expr(expression, ids),
      Stmt::Break | Stmt::Empty => {}
      Stmt::Close { pc, .. } => *pc = 0,
      Stmt::Locals(_, body, _) => resolve_body(body, ids),
      Stmt::If(test, yes, no) => {
        resolve_expr(test, ids);
        resolve_body(yes, ids);
        resolve_body(no, ids);
      }
      Stmt::ElseIf(arms, tail) => {
        for (test, body) in arms {
          resolve_expr(test, ids);
          resolve_body(body, ids);
        }
        resolve_body(tail, ids);
      }
      Stmt::For(_, bounds, body, _) | Stmt::Each(_, _, bounds, body, _) => {
        resolve_exprs(bounds, ids);
        resolve_body(body, ids);
      }
      Stmt::While(setup, test, body, _) => {
        resolve_body(setup, ids);
        resolve_expr(test, ids);
        resolve_body(body, ids);
      }
      Stmt::Repeat(body, test, ..) => {
        resolve_body(body, ids);
        resolve_expr(test, ids);
      }
    }
  }
}

#[derive(Debug, Default)]
pub struct IrComparison {
  pub indexed_match: bool,
  pub resolved_match: bool,
  pub first_difference: Option<String>,
}

/// Compare the IR received by the renderer. The resolved comparison uses
/// constant values and preserves register, scope and capture information.
pub fn compare_ir(left: &Chunk, right: &Chunk, optimization: OptimizationLevel) -> IrComparison {
  if (left.layout.number, left.layout.integral) != (right.layout.number, right.layout.integral) {
    return IrComparison {
      first_difference: Some("main".to_owned()),
      ..IrComparison::default()
    };
  }
  fn visit(a: &mut Node, b: &mut Node, id: &str, comparison: &mut IrComparison) {
    let constants = a.f.constants == b.f.constants;
    let indexed_body = a.body == b.body;
    let body_matches = match (&mut a.body, &mut b.body) {
      (Some(left), Some(right)) => {
        let (left_ids, right_ids) = constant_ids(&a.f.constants, &b.f.constants);
        resolve_body(left, &left_ids);
        resolve_body(right, &right_ids);
        left == right
      }
      (None, None) => a.f.signature == b.f.signature && constants && a.f.code == b.f.code,
      _ => false,
    };
    let resolved = body_matches
      && a.f.signature[..3] == b.f.signature[..3]
      && a.cells == b.cells
      && a.captured == b.captured
      && a.entry_locals == b.entry_locals
      && a.parameter_names == b.parameter_names
      && a.globals == b.globals
      && a.children.len() == b.children.len();
    comparison.resolved_match &= resolved;
    comparison.indexed_match &=
      resolved && indexed_body && constants && a.f.signature == b.f.signature;
    if !resolved && comparison.first_difference.is_none() {
      comparison.first_difference = Some(id.to_owned());
    }
    for (index, (a, b)) in a.children.iter_mut().zip(&mut b.children).enumerate() {
      visit(a, b, &format!("{id}.{index}"), comparison);
    }
  }
  let mut comparison = IrComparison {
    indexed_match: true,
    resolved_match: true,
    first_difference: None,
  };
  visit(
    &mut Node::lift(&left.main, optimization),
    &mut Node::lift(&right.main, optimization),
    "main",
    &mut comparison,
  );
  comparison
}

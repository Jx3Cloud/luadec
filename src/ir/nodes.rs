//! Structured expressions, statements, and function prototypes.

use crate::bytecode::Capture;
use crate::func::Function;
use crate::registers::{range, slot, Registers};
use std::collections::HashSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum UnaryOp {
  Minus,
  Not,
  Length,
  // A NOT instruction negates a value. Its result can feed a separate test.
  MaterializedNot,
}

#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Expr {
  Reg(usize),
  // This operand requires an existing local binding.
  RetainedLocal(usize),
  Up(usize),
  Global(usize),
  K(usize),
  Bool(bool),
  Nil,
  // An assignment evaluates nil in a temporary and pads its remaining values.
  PaddedNil,
  // The following computation allocates its operands above this original write.
  RetainedInitializer(Box<Expr>),
  Field(Box<Expr>, Box<Expr>),
  Unary(UnaryOp, Box<Expr>),
  // A field update can retain the first slot of its prepared operands.
  Binary(&'static str, Box<Expr>, Box<Expr>, Option<usize>),
  // The original call base remains available after folding its operands.
  Call(Box<Expr>, Vec<Expr>, usize),
  Method(Box<Expr>, String, Vec<Expr>, usize),
  Varargs,
  LegacyArgs,
  Spread(Box<Expr>),
  // Parentheses restrict a call or vararg expression to one result.
  SingleResult(Box<Expr>),
  Table {
    base: usize,
    fields: Vec<(Option<Expr>, Expr)>,
    remaining_records: u64,
  },
  Closure {
    // Retain the allocation slot when a store consumes this closure.
    base: usize,
    prototype: usize,
    captures: Vec<Capture>,
    recursive_declaration: bool,
  },
}

#[derive(Debug, PartialEq)]
pub(crate) struct IterationCaptures {
  pub lexical: Registers,
  pub carried: Registers,
  // Slots captured elsewhere can hold private locals in this iterator.
  pub reusable: Registers,
  pub live_at_exit: Registers,
}

#[derive(Debug, PartialEq)]
pub(crate) struct ConditionalScope {
  pub first_local: usize,
  pub captures: IterationCaptures,
  pub closes_after_test: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LocalScopeEnd {
  Inferred,
  Shared,
  BeforeReuse,
}

#[derive(Debug, PartialEq)]
pub(crate) enum CloseKind {
  // A scope can require CLOSE even when every path to it has no open upvalue.
  Scope(Registers),
  Break(Registers),
  // The next instruction also closes every upvalue by returning. Use this
  // boundary to recover its lexical declarations when their layout is known.
  ReturnJoin,
}

#[derive(Debug, PartialEq)]
pub(crate) enum Stmt {
  Set(Vec<Expr>, Vec<Expr>),
  // Operand folding can erase the register that held the original callable.
  Call {
    base: usize,
    expression: Expr,
  },
  // Synthesized returns do not have an original operand base.
  Return {
    base: Option<usize>,
    values: Vec<Expr>,
  },
  Break,
  // Retains a branch that contains no executable statements.
  Empty,
  Close {
    slots: Registers,
    pc: usize,
    base: usize,
    live_after: Registers,
    kind: CloseKind,
  },
  Locals(Registers, Vec<Stmt>, LocalScopeEnd),
  List(usize, usize, Vec<Expr>),
  If(Expr, Vec<Stmt>, Vec<Stmt>),
  ElseIf(Vec<(Expr, Vec<Stmt>)>, Vec<Stmt>),
  For(usize, Vec<Expr>, Vec<Stmt>, IterationCaptures),
  Each(usize, usize, Vec<Expr>, Vec<Stmt>, IterationCaptures),
  While(Vec<Stmt>, Expr, Vec<Stmt>, Option<ConditionalScope>),
  // The test's first temporary distinguishes locals still in scope at until.
  Repeat(Vec<Stmt>, Expr, Option<ConditionalScope>, Option<usize>),
}

impl Stmt {
  pub(crate) fn locals(slots: Registers, body: Vec<Stmt>) -> Self {
    Self::Locals(slots, body, LocalScopeEnd::Inferred)
  }

  pub(crate) fn empty_close(&self) -> bool {
    match self {
      Self::Close { slots, kind, .. } => match kind {
        CloseKind::Scope(lexical) | CloseKind::Break(lexical) => {
          (*slots | *lexical) == Registers::EMPTY
        }
        CloseKind::ReturnJoin => *slots == Registers::EMPTY,
      },
      _ => false,
    }
  }

  pub fn local_initializer(&self) -> Option<Registers> {
    let Self::Set(targets, values) = self else {
      return None;
    };
    let slots = targets.iter().try_fold(Registers::EMPTY, |slots, target| {
      let Expr::Reg(slot) = target else {
        return None;
      };
      Some(slots | crate::registers::slot(*slot))
    })?;
    (slots != Registers::EMPTY
      && slots.count() == targets.len()
      && (values.iter().all(|v| v.reads() & slots == Registers::EMPTY)
        || matches!((targets.as_slice(), values.as_slice()),
          ([Expr::Reg(dst)], [Expr::Closure { base, recursive_declaration: true, .. }]) if dst == base)))
    .then_some(slots)
  }

  pub(crate) fn literal_initializer(&self) -> Option<usize> {
    let Self::Set(targets, values) = self else {
      return None;
    };
    match (targets.as_slice(), values.as_slice()) {
      ([Expr::Reg(slot)], [Expr::K(_) | Expr::Bool(_) | Expr::Nil]) => Some(*slot),
      _ => None,
    }
  }

  pub(crate) fn table_destination(&self) -> Option<usize> {
    let Self::Set(to, from) = self else {
      return None;
    };
    match (to.as_slice(), from.as_slice()) {
      ([Expr::Reg(dst)], [Expr::Table { .. }]) => Some(*dst),
      _ => None,
    }
  }

  pub fn free_registers(&self) -> Registers {
    let all = |v: &[Expr]| v.iter().fold(Registers::EMPTY, |m, v| m | v.reads());
    let block = |b: &[Stmt]| {
      b.iter()
        .fold(Registers::EMPTY, |m, s| m | s.free_registers())
    };
    match self {
      Stmt::Set(l, r) => all(l) | all(r),
      Stmt::Call { expression, .. } => expression.reads(),
      Stmt::Return { values: v, .. } => all(v),
      Stmt::Break | Stmt::Empty => Registers::EMPTY,
      Stmt::Close { slots, .. } => *slots,
      Stmt::Locals(slots, b, ..) => block(b) & !*slots,
      Stmt::List(i, _, v) => slot(*i) | all(v),
      Stmt::If(c, a, b) => c.reads() | block(a) | block(b),
      Stmt::ElseIf(arms, tail) => arms
        .iter()
        .fold(block(tail), |m, (c, b)| m | c.reads() | block(b)),
      Stmt::For(i, v, b, _) => all(v) | (block(b) & !slot(*i)),
      Stmt::Each(i, n, v, b, _) => all(v) | (block(b) & !range(*i, *i + *n)),
      Stmt::While(a, c, b, ..) => block(a) | c.reads() | block(b),
      Stmt::Repeat(b, c, _, base) => {
        let mut bindings = Registers::EMPTY;
        let mut scope = b.as_slice();
        while let Some(Stmt::Locals(slots, inner, end)) = scope.last() {
          if !base.is_some_and(|base| bindings_reach_repeat_test(*slots, end, base)) {
            break;
          }
          bindings |= *slots;
          scope = inner;
        }
        block(b) | (c.reads() & !bindings)
      }
    }
  }
}

pub(crate) fn bindings_reach_repeat_test(
  slots: Registers,
  end: &LocalScopeEnd,
  base: usize,
) -> bool {
  *end != LocalScopeEnd::BeforeReuse && slots & !Registers::below(base) == Registers::EMPTY
}

pub(super) fn retained_repeat_test_base(test: &Expr) -> Option<usize> {
  match test {
    Expr::RetainedLocal(slot) => Some(slot + 1),
    Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, operand) => {
      retained_repeat_test_base(operand)
    }
    _ => None,
  }
}

pub(crate) struct Node<'a> {
  pub f: &'a Function,
  pub body: Option<Vec<Stmt>>,
  pub children: Vec<Node<'a>>,
  pub cells: Registers,
  // Registers captured by child prototypes in the original instructions.
  pub captured: Registers,
  pub has_explicit_close: bool,
  pub entry_locals: Registers,
  pub parameter_names: Vec<Option<&'a str>>,
  // A local in this function must leave these global accesses visible in
  // its own body and in every closure it encloses.
  pub globals: HashSet<&'a str>,
}

impl Node<'_> {
  pub fn can_declare(&self, captures: &[Capture], is_cell: impl Fn(usize) -> bool) -> bool {
    self.body.is_some()
      && !captures
        .iter()
        .any(|c| matches!(c, Capture::Local(r) if is_cell(*r)))
  }

  pub fn can_initialize(&self, stmt: &Stmt, slots: Registers) -> bool {
    let Stmt::Set(lhs, rhs) = stmt else {
      return false;
    };
    slots != Registers::EMPTY
      && lhs.len() == slots.count()
      && lhs
        .iter()
        .all(|v| matches!(v, Expr::Reg(r) if slots.contains(*r)))
      && (rhs.iter().all(|v| v.reads() & slots == Registers::EMPTY)
        // A local function can capture its own name from its declaration.
        || matches!((&lhs[..], &rhs[..]), ([Expr::Reg(_)], [Expr::Closure { prototype: i, captures, .. }])
          if self.children[*i].can_declare(captures, |r| self.cells.contains(r))))
  }
}

impl Expr {
  pub(crate) fn is_boolean(&self) -> bool {
    match self {
      Expr::Bool(_)
      | Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, _)
      | Expr::Binary("==" | "~=" | "<" | "<=" | ">" | ">=", _, _, _) => true,
      Expr::Binary("and" | "or", left, right, _) => left.is_boolean() && right.is_boolean(),
      _ => false,
    }
  }
}

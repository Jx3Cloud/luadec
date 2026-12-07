//! Substitute a value only where its evaluation order and count are preserved.
use crate::ir::{Expr, Stmt};
use crate::registers::{slot as bit, Registers as Live};
use Expr::*;

pub(super) fn operands(s: &mut Stmt, mut visit: impl FnMut(&mut Expr)) {
  match s {
    Stmt::Set(lhs, rhs) => {
      for dst in lhs {
        if let Field(t, k) = dst {
          visit(t);
          visit(k)
        }
      }
      for e in rhs {
        visit(e)
      }
    }
    Stmt::Call { expression: e, .. } | Stmt::If(e, _, _) => visit(e),
    // Only the first test runs on every entry into the ladder.
    Stmt::ElseIf(arms, _) => visit(&mut arms[0].0),
    Stmt::Return { values: v, .. }
    | Stmt::List(_, _, v)
    | Stmt::For(_, v, ..)
    | Stmt::Each(_, _, v, ..) => {
      for e in v {
        visit(e)
      }
    }
    // Moving a definition into a repeated condition changes its frequency.
    Stmt::Break
    | Stmt::Empty
    | Stmt::Close { .. }
    | Stmt::Locals(..)
    | Stmt::While(..)
    | Stmt::Repeat(..) => {}
  }
}
// Count reads in evaluation order. Stop inlining across earlier calls, global
// reads or table access, all of which can run Lua through a metamethod.
struct UseSite {
  reg: usize,
  captured: Live,
  cells: Live,
  delays_captured_read: bool,
  count: usize,
  earlier_effect: bool,
  ordered: bool,
  replacement: Option<Expr>,
}
impl UseSite {
  fn native_register(&self, value: &Expr) -> Option<usize> {
    match value {
      Reg(slot) | RetainedLocal(slot) if !self.cells.contains(*slot) => Some(*slot),
      _ => None,
    }
  }

  fn statement(&mut self, stmt: &mut Stmt) {
    if let Stmt::Set(targets, values) = stmt {
      if let ([Field(table, key)], [value]) = (targets.as_mut_slice(), values.as_mut_slice()) {
        // SETTABLE reads native registers after the RHS. Computed table
        // operands run before it. Preserve an earlier snapshot of a
        // captured binding if the RHS can change it.
        let table_reg = self.native_register(table);
        let key_reg = self.native_register(key);
        if self.delays_captured_read {
          self.ordered &= (table_reg != Some(self.reg) || (key.inert() && value.inert()))
            && (key_reg != Some(self.reg) || value.inert());
        }
        if table_reg.is_none() || table_reg == Some(self.reg) {
          self.visit(table, 0);
        }
        if key_reg.is_none() || key_reg == Some(self.reg) {
          self.visit(key, 0);
        }
        self.visit(value, 0);
        return;
      }
    }
    operands(stmt, |operand| self.visit(operand, 0));
  }

  fn visit(&mut self, e: &mut Expr, level: usize) {
    if level >= crate::render::MAX_EXPRESSION_HEIGHT {
      self.count = 2;
      return;
    }
    if matches!(e, RetainedLocal(r) if *r == self.reg) {
      // Replacing this read would free a slot that the original compiler
      // kept reserved. Keep the producer as its own assignment.
      self.count += 2;
      return;
    }
    if matches!(e,Reg(r) if *r==self.reg) {
      self.count += 1;
      self.ordered &= !self.earlier_effect;
      if let Some(value) = self.replacement.take() {
        *e = value
      }
      return;
    }
    match e {
      Binary("and" | "or", a, b, _) => {
        self.visit(a, level + 1);
        self.earlier_effect = true; // the right operand can be skipped
        self.visit(b, level + 1);
      }
      Binary(
        "==" | "~=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/" | "%" | "^",
        a,
        b,
        _,
      ) => {
        if let Some(lhs) = self.native_register(a) {
          // An RK operand that names a native local has no load instruction.
          // Its register is read after the other operand's setup completes.
          if lhs != self.reg {
            self.visit(b, level + 1);
            self.visit(a, level + 1);
          } else {
            // Replacing a snapshot with a captured local would defer that
            // read until after the other operand could change the binding.
            self.ordered &= !self.delays_captured_read || b.inert();
            self.visit(a, level + 1);
            self.visit(b, level + 1);
          }
        } else {
          self.visit(a, level + 1);
          self.visit(b, level + 1);
        }
      }
      Field(a, b) | Binary(_, a, b, _) => {
        self.visit(a, level + 1);
        self.visit(b, level + 1)
      }
      Unary(_, a) | Spread(a) | SingleResult(a) => self.visit(a, level + 1),
      Method(f, _, args, _) => {
        self.visit(f, level + 1);
        self.earlier_effect = true; // method lookup precedes argument evaluation
        for v in args {
          self.visit(v, level + 1)
        }
      }
      Call(f, args, _) => {
        self.visit(f, level + 1);
        for v in args {
          self.visit(v, level + 1)
        }
      }
      Table { fields, .. } => {
        for (k, v) in fields {
          if let Some(k) = k {
            self.visit(k, level + 1)
          }
          self.visit(v, level + 1)
        }
      }
      _ => {}
    }
    if matches!(e, Up(_))
      || matches!(e, Reg(r) | RetainedLocal(r) if self.captured.contains(*r))
      || (!e.inert() && !matches!(e, Spread(_) | Table { .. } | Closure { .. } | Varargs))
    {
      self.earlier_effect = true
    }
  }
}
pub(crate) fn substitute(s: &mut Stmt, reg: usize, value: &Expr, captured: Live) -> bool {
  substitute_with_cells(s, reg, value, captured, Live::ALL)
}

pub(crate) fn substitute_operand(
  s: &mut Stmt,
  reg: usize,
  value: &Expr,
  captured: Live,
  proven_inert: bool,
) -> bool {
  substitute_in(s, reg, value, captured, Live::ALL, proven_inert)
}

pub(super) fn substitute_with_cells(
  s: &mut Stmt,
  reg: usize,
  value: &Expr,
  captured: Live,
  cells: Live,
) -> bool {
  substitute_in(s, reg, value, captured, cells, false)
}

fn substitute_in(
  s: &mut Stmt,
  reg: usize,
  value: &Expr,
  captured: Live,
  cells: Live,
  proven_inert: bool,
) -> bool {
  if let Stmt::List(table, ..) = s {
    // SETLIST reads the destination after the VM has evaluated its elements.
    // The Lua helper takes the table as its first argument. Keep that order
    // observable when an element could replace a captured destination.
    if *table == reg || (captured & bit(*table) != Live::EMPTY && !value.inert()) {
      return false;
    }
  }
  let mut site = UseSite {
    reg,
    captured,
    cells,
    delays_captured_read: matches!(value, Reg(slot) | RetainedLocal(slot)
      if captured.contains(*slot) && !cells.contains(*slot)),
    count: 0,
    earlier_effect: false,
    ordered: true,
    replacement: None,
  };
  site.statement(s);
  let stable = (value.inert() || proven_inert)
    && value.reads() & captured == Live::EMPTY
    && !matches!(value, Up(_));
  if site.count != 1 || (!site.ordered && !stable) {
    return false;
  }
  if !crate::render::fits_expression(value) {
    return false;
  }
  site.replacement = Some(value.clone());
  site.statement(s);
  true
}

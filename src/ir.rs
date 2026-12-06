//! Lift Lua 5.1 instructions into expressions, statements and single-entry regions.
//! Registers remain explicit until the value/liveness pass can eliminate them.
pub(crate) mod compare;
pub(crate) mod flow;
mod guards;
mod names;
mod values;
pub(crate) use guards::invert_guard;

use crate::func::{Constant, Function};
use crate::registers::{range, slot, Registers};
use crate::source::{fields, OptimizationLevel};
use std::collections::HashSet;

const FIELDS_PER_SETLIST: usize = 50;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) enum Capture {
  Local(usize),
  Up(usize),
}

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
  RetainedLiteral(Box<Expr>),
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
}

#[derive(Debug, PartialEq)]
pub(crate) struct ConditionalScope {
  pub first_local: usize,
  pub captures: IterationCaptures,
  pub closes_after_test: bool,
}

#[derive(Debug, PartialEq, Eq)]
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
  pub(super) fn locals(slots: Registers, body: Vec<Stmt>) -> Self {
    Self::Locals(slots, body, LocalScopeEnd::Inferred)
  }

  pub(super) fn empty_close(&self) -> bool {
    matches!(self, Self::Close { slots, kind: CloseKind::Scope(lexical) | CloseKind::Break(lexical), .. }
      if (*slots | *lexical) == Registers::EMPTY)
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

  pub(super) fn table_destination(&self) -> Option<usize> {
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

pub(super) fn bindings_reach_repeat_test(
  slots: Registers,
  end: &LocalScopeEnd,
  base: usize,
) -> bool {
  *end != LocalScopeEnd::BeforeReuse && slots & !Registers::below(base) == Registers::EMPTY
}

fn retained_repeat_test_base(test: &Expr) -> Option<usize> {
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
  pub entry_locals: Registers,
  pub parameter_names: Vec<Option<&'a str>>,
  // A local in this function must leave these global accesses visible in
  // its own body and in every closure it encloses.
  pub globals: HashSet<&'a str>,
}

pub(crate) struct LiftAlternatives<'a> {
  pub terminal_assignments: &'a HashSet<String>,
  pub capture_scopes: &'a HashSet<String>,
  pub register_lifetimes: &'a HashSet<String>,
}

impl<'a> Node<'a> {
  pub fn lift(f: &'a Function, optimization: OptimizationLevel) -> Self {
    Self::lift_with_alternatives(f, optimization, None)
  }

  pub(crate) fn lift_with_alternatives(
    f: &'a Function,
    optimization: OptimizationLevel,
    choices: Option<(&LiftAlternatives<'_>, &str)>,
  ) -> Self {
    let children: Vec<_> = f
      .children
      .iter()
      .enumerate()
      .map(|(index, child)| match choices {
        Some((enabled, path)) => Self::lift_with_alternatives(
          child,
          optimization,
          Some((enabled, &format!("{path}.{index}"))),
        ),
        None => Self::lift(child, optimization),
      })
      .collect();
    let mut globals: HashSet<_> = children
      .iter()
      .flat_map(|child| child.globals.iter().copied())
      .collect();
    for word in &f.code {
      let (op, _, _, _, k) = fields(*word);
      if matches!(op, 5 | 7) {
        globals.extend(global_name(f, k));
      }
    }
    let mut lift = Lift::new(f, optimization);
    let incoming = f.signature[1] as usize + usize::from(f.signature[2] & 4 != 0);
    let lifted = if f.signature[1] <= f.signature[3]
      && (f.signature[2] & 4 == 0 || (f.signature[2] & 7 == 7 && f.signature[1] < f.signature[3]))
      && f.signature[1] <= 200
      // Large data initializers often contain only a handful of branches.
      && (f.code.len() <= 12000
        || f
          .code
          .iter()
          .filter(|word| matches!(**word & 63,22..=27|31..=33))
          .take(12001)
          .count()
          <= 12000)
    {
      lift.function_region().or_else(|| {
        // Shared branch tails may need to appear in more than one arm.
        // Bound the work and output when the graph is deeply interleaved.
        lift.graph_budget = Some(256 + 8 * f.code.len());
        lift.function_region()
      })
    } else {
      None
    };
    let (mut body, retained_suffix) = match lifted {
      Some((body, retained)) => (Some(body), retained),
      None => (None, false),
    };
    // A straight-line close can shadow the old local. A close on one
    // branch must also change which storage subsequent branches capture.
    let mut cells = Registers::EMPTY;
    if let Some(body) = &mut body {
      if f.signature[2] & 4 != 0 {
        body.insert(
          0,
          Stmt::Set(vec![Reg(f.signature[1] as usize)], vec![Expr::LegacyArgs]),
        );
      }
      if lift.all_captures != Registers::EMPTY && f.code.iter().any(|word| word & 63 == 35) {
        // Recover the nested local declarations before close trimming can
        // wrap a whole arm in the scope of its innermost capture.
        if matches!(f.code.as_slice(), [.., inner, outer, ret]
          if matches!((fields(*inner), fields(*outer), fields(*ret)),
            ((35, nested, ..), (35, enclosing, ..), (30, _, 1, _, _)) if nested > enclosing))
        {
          crate::simplify::scope_terminal_captures(
            body,
            Registers::below(incoming),
            &f.constants,
            optimization,
          );
        }
        crate::simplify::recover_close_scopes(
          body,
          Registers::below(incoming),
          &f.constants,
          optimization,
          choices.is_some_and(|(enabled, path)| enabled.capture_scopes.contains(path)),
        );
      }
      let mut shadows = 0;
      for stmt in body.iter() {
        if let Stmt::Close { slots: bits, .. } = stmt {
          shadows += bits.count();
        } else {
          cells |= closed_slots(stmt);
        }
      }
      // Leave room below Lua 5.1's 200-local limit for parameters with
      // cells, hidden loop controls and the chunk prelude.
      if shadows + f.signature[3] as usize > 145 {
        cells |= body
          .iter()
          .fold(Registers::EMPTY, |m, s| m | closed_slots(s));
      }
    }
    // Record field stores while constructors still consist of individual writes.
    let parameter_names = body
      .as_deref()
      .map(|b| names::parameter_names(f, b, lift.all_captures))
      .unwrap_or_default();
    let mut node = Self {
      f,
      body,
      children,
      cells,
      captured: lift.all_captures,
      entry_locals: Registers::EMPTY,
      parameter_names,
      globals,
    };
    let returned_local = node.body.as_deref().map_or(Registers::EMPTY, |body| {
      returned_entry_locals(f, body, optimization)
    });
    if let Some(body) = &mut node.body {
      if let Some(length) = entry_method_setup(f, incoming).filter(|&length| {
        lift.all_captures.contains(incoming + 1)
          && matches!(body.get(length - 3..length), Some([
            Stmt::Set(saved, _), Stmt::Set(lookup, field), Stmt::Set(to, from)
          ]) if matches!((saved.as_slice(), lookup.as_slice(), field.as_slice(), to.as_slice(), from.as_slice()),
              ([Reg(receiver)], [Reg(callee)], [Expr::Field(object, _)], [Reg(result)], [Expr::Call(method, args, _)])
              if *receiver == incoming + 1 && *callee == incoming && *result == incoming
                && matches!(object.as_ref(), Reg(r) if r == receiver)
                && matches!(method.as_ref(), Reg(r) if r == callee)
                && matches!(args.as_slice(), [Reg(r)] if r == receiver)))
      }) {
        // Fold the receiver copy before scoping branches that reuse its slot.
        let mut setup = body.drain(..length).collect();
        crate::simplify::block(
          &mut setup,
          &f.constants,
          cells,
          Registers::below(incoming),
          optimization,
          false,
          false,
        );
        body.splice(..0, setup);
      }
      // Close trimming can already have put a capture inside a lexical
      // scope. A sibling arm is free to reuse that register.
      let unscoped_captures = crate::simplify::captures(body);
      let branch_captures = crate::simplify::scope_terminal_captures(
        body,
        Registers::below(incoming),
        &f.constants,
        optimization,
      );
      let count = unused_entry_locals(f, body, incoming, optimization);
      let initial = body.drain(..count).collect::<Vec<_>>();
      crate::simplify::block(
        body,
        &f.constants,
        cells,
        Registers::below(f.signature[1] as usize) | returned_local,
        optimization,
        choices.is_some_and(|(enabled, path)| enabled.terminal_assignments.contains(path)),
        choices.is_some_and(|(enabled, path)| enabled.register_lifetimes.contains(path)),
      );
      body.splice(..0, initial);
      crate::simplify::restore_literal_initializers(body);
      // At entry Lua clears every non-argument stack slot. A captured slot
      // can be changed indirectly and the legacy vararg table is an input.
      crate::simplify::initial_nil(
        body,
        range(incoming, f.signature[3] as usize) & !lift.all_captures,
      );
      // A reserved slot can mark an outer local even when its initial value
      // is dead. Lua clears entry locals implicitly and later locals explicitly.
      // An entry comparison can precede the first temporary allocation.
      let mut prefix = 0;
      while matches!(f.code.get(prefix..prefix + 2), Some([test, jump])
        if matches!(test & 63, 23..=26) && jump & 63 == 22)
      {
        prefix += 2;
      }
      let entry_base = (prefix == 0)
        .then_some(lift.entry_assignment_base)
        .flatten();
      let entry_nil = range(
        incoming,
        entry_base
          .or_else(|| f.initial_write_base(prefix))
          .unwrap_or(incoming),
      );
      let missing_entry = if prefix == 0 {
        Registers::EMPTY
      } else {
        body
          .iter()
          .fold(entry_nil, |missing, stmt| missing & !stmt.free_registers())
      };
      let mut implicit_nil = entry_nil;
      let mut nil_writes = [0; 256];
      let explicit_nil = f
        .code
        .iter()
        .enumerate()
        .fold(Registers::EMPTY, |slots, (pc, word)| {
          let (op, a, b, _, _) = fields(*word);
          match op {
            3 if lift.assignment_nils.contains(&pc) || lift.nil_expression_operands(pc, a, b) => {
              slots
            }
            // Nil values passed directly to a return or a single store
            // are temporary operands. Other branches can reuse their slots.
            3 if f.code.get(pc + 1).is_some_and(|next| {
              let (op, start, count, ..) = fields(*next);
              start == a
                && ((a == b && matches!(op, 7 | 8))
                  || (op == 30
                    && b >= a
                    && count == b - a + 2
                    && (a == b || optimization == OptimizationLevel::Roundtrip)))
            }) =>
            {
              slots
            }
            3 => {
              if let Some(writes) = nil_writes.get_mut(a..=b.min(255)) {
                writes.iter_mut().for_each(|count| *count += 1);
              }
              slots | range(a, b + 1)
            }
            // A propagated move can leave only its source register in the IR.
            0 if missing_entry.contains(a) => {
              implicit_nil |= slot(b);
              slots
            }
            _ => slots,
          }
        });
      let reserved_nil = explicit_nil | implicit_nil;
      // Parallel writes to outer locals take multiple results from a
      // higher temporary range. Keep that range distinguishable from
      // a declaration, even after simplification propagates the moves.
      let copied_results = f
        .code
        .iter()
        .enumerate()
        .fold(Registers::EMPTY, |slots, (pc, word)| {
          let (op, base, b, c, _) = fields(*word);
          let results = match op {
            28 if c > 2 => c - 1,
            37 if b > 2 => b - 1,
            _ => return slots,
          };
          let copied = f.code.get(pc + 1..pc + 1 + results).is_some_and(|moves| {
            moves.iter().enumerate().all(|(index, word)| {
              let (op, dst, src, _, _) = fields(*word);
              op == 0
                && dst < base
                && reserved_nil.contains(dst)
                && src == base + results - 1 - index
            })
          });
          if copied {
            slots | range(base, base + results)
          } else {
            slots
          }
        });
      let outer = Registers::below(incoming)
        | (unscoped_captures & !branch_captures)
        | cells
        | returned_local;
      let reservations = crate::simplify::ScopeReservations {
        nil: reserved_nil,
        copied_results,
        captured: lift.all_captures,
        keep_nil_declarations: optimization == OptimizationLevel::Roundtrip,
      };
      crate::simplify::scope_initializers(body, outer, reservations);
      if explicit_nil & !implicit_nil != Registers::EMPTY {
        // A slot whose nil writes all became lexical declarations can
        // be reused outside those scopes. Keep any implicit entry slots.
        let mut scoped_nil = [0; 256];
        crate::simplify::count_scoped_nil(body, &mut scoped_nil);
        let reusable = nil_writes.iter().zip(scoped_nil).enumerate().fold(
          Registers::EMPTY,
          |slots, (reg, (writes, scoped))| {
            if *writes > 0 && *writes == scoped && !implicit_nil.contains(reg) {
              slots | slot(reg)
            } else {
              slots
            }
          },
        );
        if reusable != Registers::EMPTY {
          crate::simplify::scope_initializers(
            body,
            outer,
            crate::simplify::ScopeReservations {
              nil: reserved_nil & !reusable,
              ..reservations
            },
          );
        }
      }
    }
    if let Some(body) = &node.body {
      node.entry_locals = node.entry_nil_slots(
        body,
        returned_local,
        lift.entry_assignment_base,
        optimization,
      );
    }
    if let Some(body) = &mut node.body {
      if f.signature[3] > 100 && !fits_wide_frame(f, body, cells, node.entry_locals) {
        node.body = None;
        node.cells = Registers::EMPTY;
        node.entry_locals = Registers::EMPTY;
      } else if !retained_suffix {
        trim_implicit_return(f, body, optimization);
        if optimization == OptimizationLevel::Roundtrip && node.captured == Registers::EMPTY {
          scope_locals_before_tail_call(f, body, &mut node.entry_locals);
        }
      }
    }
    node
  }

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

  fn entry_nil_slots(
    &self,
    body: &[Stmt],
    returned_local: Registers,
    entry_assignment_base: Option<usize>,
    optimization: OptimizationLevel,
  ) -> Registers {
    let first_write = entry_assignment_base.or_else(|| self.f.initial_write_base(0));
    let entry = first_write.or_else(|| {
      if optimization == OptimizationLevel::Roundtrip {
        guarded_entry_write_base(self.f, body)
      } else {
        None
      }
    });
    let Some(mut end) = entry else {
      return Registers::EMPTY;
    };
    if let [Stmt::Return {
      base: Some(base),
      values,
    }, ..] = body
    {
      // Lua returns multiple values from the first temporary slot. At
      // entry, leading nil operands need no instruction to clear them.
      // Their registers precede the first write without reserving locals.
      if values.len() > 1 && matches!(values.first(), Some(Expr::Nil)) {
        end = end.min(*base);
      }
    }
    let parameters = self.f.signature[1] as usize;
    // Lua 5.1 can reserve the compatibility `arg` slot even when `...`
    // disables the argument table. The compiler supplies that unused slot
    // when it recompiles the function, so it is not a source declaration.
    let unused_compat_arg = optimization == OptimizationLevel::Roundtrip
      && self.f.signature[2] == 3
      && !self.captured.contains(parameters)
      && body
        .iter()
        .all(|stmt| !stmt.free_registers().contains(parameters));
    let mut declared = Registers::below(parameters + usize::from(unused_compat_arg));
    let candidates = Registers::below(end) & !declared;
    if self.cells != Registers::EMPTY || candidates == Registers::EMPTY {
      return Registers::EMPTY;
    }
    let mut bare = Registers::EMPTY;
    for stmt in body {
      let needed = stmt.free_registers() & !declared;
      declared |= needed;
      if !self.can_initialize(stmt, needed) {
        bare |= needed;
      }
    }
    // Lua clears entry locals implicitly. A first write above the parameters
    // leaves an allocated prefix even if no later statement reads it.
    let bare = candidates & (bare | returned_local);
    let preserve_prefix = optimization == OptimizationLevel::Roundtrip && self.f.signature[2] == 0;
    if bare == candidates || preserve_prefix && (bare != Registers::EMPTY || first_write.is_some())
    {
      candidates
    } else {
      Registers::EMPTY
    }
  }
}

fn scope_locals_before_tail_call(f: &Function, body: &mut Vec<Stmt>, entry: &mut Registers) {
  let incoming = Registers::below(usize::from(f.signature[1]));
  let Some((
    Stmt::Return {
      base: Some(base),
      values,
    },
    preceding,
  )) = body.split_last()
  else {
    return;
  };
  let [Expr::Spread(call)] = values.as_slice() else {
    return;
  };
  if f.signature[2] != 0
    || *base != usize::from(f.signature[1])
    || !matches!(call.as_ref(), Expr::Call(..) | Expr::Method(..))
    || call.reads() & !incoming != Registers::EMPTY
  {
    return;
  }
  // The compiler puts a tail call above every active local. When it starts
  // at the first non-parameter slot, preceding locals have left scope.
  let mut declared = incoming | *entry;
  let declarations: Vec<_> = preceding
    .iter()
    .enumerate()
    .filter_map(|(index, stmt)| {
      let locals = stmt.free_registers() & !declared;
      declared |= locals;
      (locals != Registers::EMPTY).then_some((index, locals))
    })
    .collect();
  if declarations.is_empty() && *entry == Registers::EMPTY {
    return;
  }
  let mut prefix: Vec<_> = body.drain(..body.len() - 1).collect();
  for (index, locals) in declarations.into_iter().rev() {
    let suffix = prefix.split_off(index);
    prefix.push(Stmt::locals(locals, suffix));
  }
  body.insert(0, Stmt::locals(std::mem::take(entry), prefix));
}

// A first guard can compare parameters before either arm writes an existing
// local. The two arms' first temporaries show how many slots were reserved.
fn guarded_entry_write_base(f: &Function, body: &[Stmt]) -> Option<usize> {
  let [Stmt::If(_, yes, no), ..] = body else {
    return None;
  };
  let ([Stmt::Set(yes, _)], [Stmt::Set(no, _)]) = (yes.as_slice(), no.as_slice()) else {
    return None;
  };
  let ([Reg(dest)], [Reg(other)]) = (yes.as_slice(), no.as_slice()) else {
    return None;
  };
  let parameters = f.signature[1] as usize;
  if f.signature[2] != 0 || dest != other || *dest < parameters {
    return None;
  }
  let [test, jump, ..] = f.code.as_slice() else {
    return None;
  };
  let parameter_or_constant = |operand| operand < parameters || operand >= 256;
  match fields(*test) {
    (23..=25, _, left, right, _) if parameter_or_constant(left) && parameter_or_constant(right) => {
    }
    (26, input, ..) if input < parameters => {}
    _ => return None,
  }
  let (22, _, _, _, offset) = fields(*jump) else {
    return None;
  };
  let target = 2usize.checked_add_signed(offset as isize - 131071)?;
  let first = f.initial_write_base(2)?;
  (target > 2 && *dest < first && f.initial_write_base(target) == Some(first)).then_some(first)
}

fn entry_local_slots(f: &Function, optimization: OptimizationLevel) -> Registers {
  if optimization != OptimizationLevel::Roundtrip || f.signature[2] != 0 {
    return Registers::EMPTY;
  }
  let params = usize::from(f.signature[1]);
  range(params, f.initial_write_base(0).unwrap_or(params))
}

// Return operands marked by the lifter can refer to locals initialized at
// entry even when the assignments and returns occur inside loops or branches.
fn returned_entry_locals(
  f: &Function,
  body: &[Stmt],
  optimization: OptimizationLevel,
) -> Registers {
  fn returned(body: &[Stmt], candidates: Registers) -> Registers {
    if candidates == Registers::EMPTY {
      return Registers::EMPTY;
    }
    body.iter().fold(Registers::EMPTY, |locals, stmt| {
      locals
        | match stmt {
          Stmt::Return { values, .. } => match values.as_slice() {
            [Expr::RetainedLocal(reg)] => candidates & slot(*reg),
            _ => Registers::EMPTY,
          },
          Stmt::If(_, yes, no) => returned(yes, candidates) | returned(no, candidates),
          Stmt::ElseIf(arms, tail) => arms
            .iter()
            .fold(returned(tail, candidates), |locals, (_, arm)| {
              locals | returned(arm, candidates)
            }),
          Stmt::Locals(slots, inner, ..) => returned(inner, candidates & !*slots),
          Stmt::For(_, _, inner, _)
          | Stmt::Each(_, _, _, inner, _)
          | Stmt::Repeat(inner, _, ..) => returned(inner, candidates),
          Stmt::While(setup, _, inner, ..) => {
            returned(setup, candidates) | returned(inner, candidates)
          }
          _ => Registers::EMPTY,
        }
    })
  }
  returned(body, entry_local_slots(f, optimization))
}

fn trim_implicit_return(f: &Function, body: &mut Vec<Stmt>, optimization: OptimizationLevel) {
  let Some((Stmt::Return { values, .. }, preceding)) = body.split_last() else {
    return;
  };
  if !values.is_empty() {
    return;
  }
  fn ends_with_return(body: &[Stmt]) -> bool {
    match body.last() {
      Some(Stmt::Return { .. }) => true,
      Some(Stmt::If(_, yes, no)) => ends_with_return(yes) && ends_with_return(no),
      Some(Stmt::ElseIf(arms, tail)) => {
        ends_with_return(tail) && arms.iter().all(|(_, arm)| ends_with_return(arm))
      }
      Some(Stmt::Locals(_, scoped, ..)) => ends_with_return(scoped),
      _ => false,
    }
  }
  let is_bare_return = |word| {
    let (op, _, results, _, _) = fields(word);
    op == 30 && results == 1
  };
  // Lua appends an implicit return even after an explicit bare return.
  let explicit = optimization == OptimizationLevel::Roundtrip
    && matches!(f.code.as_slice(), [.., a, b] if is_bare_return(*a) && is_bare_return(*b))
    && !ends_with_return(preceding)
    && flow::code_stays_in_prefix(f, f.code.len() - 1);
  if !explicit {
    body.pop();
  }
}

fn entry_method_setup(f: &Function, incoming: usize) -> Option<usize> {
  if f.signature[2] & 4 != 0 {
    return None;
  }
  let (op, dest, ..) = fields(*f.code.first()?);
  let loads_receiver = matches!(op, 4..=6) && dest == incoming;
  let start = usize::from(loads_receiver);
  let [method, call] = f.code.get(start..start + 2)? else {
    return None;
  };
  let (11, base, receiver, ..) = fields(*method) else {
    return None;
  };
  let (28, called, 2, 2, _) = fields(*call) else {
    return None;
  };
  let receiver_ready = if loads_receiver {
    receiver == base
  } else {
    receiver < base
  };
  (base == incoming && called == base && receiver_ready).then_some(start + 3)
}

// Consecutive entry assignments can reserve low local slots even when the
// initial values are never read.
fn unused_entry_locals(
  f: &Function,
  body: &[Stmt],
  incoming: usize,
  optimization: OptimizationLevel,
) -> usize {
  let parameters = f.signature[1] as usize;
  let roundtrip = optimization == OptimizationLevel::Roundtrip;
  let mut preserve = 0;
  for (pc, (stmt, word)) in body.iter().zip(&f.code).enumerate() {
    let register = incoming + pc;
    let (op, dest, b, c, _) = fields(*word);
    let inert = (op == 0 && b < register)
      || op == 1
      || (op == 2 && c == 0)
      || (roundtrip && op == 10 && b == 0 && c == 0);
    // A direct constant store into a parameter allocates no temporaries.
    // The preceding parameter copy still has its own slot.
    let direct_store_after_copy = roundtrip
      && op == 0
      && b < parameters
      && f.code.get(pc + 1).is_some_and(|word| {
        matches!(fields(*word), (9, table, key, value, _)
          if table < parameters && key >= 256 && value >= 256)
      });
    let before_closure_or_return = roundtrip
      && inert
      && f.code.get(pc + 1).is_some_and(|word| match fields(*word) {
        (36, base, ..) => base > register,
        (30, _, 1, _, _) => true,
        _ => false,
      });
    // Constant field writes need no temporary. A following allocation above
    // the initializer shows that the intervening writes kept its slot live.
    let mut after_stores = pc + 1;
    if roundtrip && inert {
      while let Some(&word) = f.code.get(after_stores) {
        match fields(word) {
          (9, table, key, value, _) if table < register && key >= 256 && value >= 256 => {}
          (7 | 8, value, ..) if value == register => {}
          _ => break,
        }
        after_stores += 1;
      }
    }
    let stores_keep_slot = after_stores > pc + 1
      && f
        .initial_write_base(after_stores)
        .is_some_and(|next| next > register);
    // Testing an earlier local uses its existing register. A new operand
    // above this initializer on the fallthrough still needs the slot.
    let guard_keeps_slot = roundtrip
      && matches!(op, 1 | 2)
      && matches!(f.code.get(pc + 1..pc + 3), Some([test, jump])
        if matches!(fields(*test), (26, tested, ..) if tested < register)
          && matches!(fields(*jump), (22, _, _, _, offset) if offset > 131071))
      && f.initial_write_base(pc + 3) == Some(register + 1);
    if dest != register
      || !(inert || matches!(op, 5 | 6))
      || stmt.local_initializer() != Some(slot(register))
      || !(direct_store_after_copy
        || before_closure_or_return
        || stores_keep_slot
        || guard_keeps_slot
        || f
          .initial_write_base(pc + 1)
          .is_some_and(|next| next > register))
    {
      break;
    }
    let rest = &body[pc + 1..];
    let used = rest
      .iter()
      .any(|stmt| stmt.free_registers().contains(register));
    if used
      && !stores_keep_slot
      && (!roundtrip
        || !inert
        || crate::simplify::before(rest, Registers::EMPTY, Registers::EMPTY).contains(register))
    {
      break;
    }
    if inert {
      preserve = pc + 1;
    }
  }
  preserve
}

// The VM can reuse stack slots that become distinct locals or temporary
// argument lists in source. Check wide frames after eliminating temporaries.
fn fits_wide_frame(f: &Function, body: &[Stmt], cells: Registers, entry_locals: Registers) -> bool {
  fn scoped_locals(body: &[Stmt], cells: Registers) -> usize {
    let mut shadows = 0;
    let mut peak = 0;
    for stmt in body {
      let nested = match stmt {
        Stmt::Close { slots, .. } => {
          shadows += (*slots & !cells).count();
          0
        }
        Stmt::Locals(slots, b, ..) => slots.count() + scoped_locals(b, cells & !*slots),
        Stmt::For(_, _, b, _) => 4 + scoped_locals(b, cells),
        Stmt::Each(_, n, _, b, _) => 3 + n + scoped_locals(b, cells),
        Stmt::If(_, a, b) | Stmt::While(a, _, b, ..) => {
          scoped_locals(a, cells).max(scoped_locals(b, cells))
        }
        Stmt::ElseIf(arms, tail) => arms.iter().fold(scoped_locals(tail, cells), |n, (_, b)| {
          n.max(scoped_locals(b, cells))
        }),
        Stmt::Repeat(b, _, ..) => scoped_locals(b, cells),
        _ => 0,
      };
      peak = peak.max(shadows + nested);
    }
    peak
  }
  let params = Registers::below(f.signature[1] as usize);
  let declared = body.iter().fold(params | cells | entry_locals, |set, s| {
    set | s.free_registers()
  });
  // A captured parameter can have both an incoming name and a cell.
  // Reserve three locals for the chunk prelude and one for implicit arg.
  let locals = declared.count() + (params & cells).count() + scoped_locals(body, cells) + 4;
  let span = f
    .code
    .iter()
    .map(|w| {
      let (op, _, b, c, _) = fields(*w);
      match op {
        28 => b.max(c.saturating_sub(1)),
        29 | 30 | 37 => b,
        34 => b + 3, // the list helper also receives the table and offset
        _ => 0,
      }
    })
    .max()
    .unwrap_or(0);
  locals <= 200 && locals + span < 250
}

pub(super) fn closed_slots(stmt: &Stmt) -> Registers {
  explicit_closes(stmt, false)
}

pub(super) fn explicit_closes(stmt: &Stmt, allow_loop_breaks: bool) -> Registers {
  let block = |b: &[Stmt], allow_loop_breaks| {
    b.iter().fold(Registers::EMPTY, |m, s| {
      m | explicit_closes(s, allow_loop_breaks)
    })
  };
  match stmt {
    Stmt::Close {
      slots,
      kind: CloseKind::Break(implicit),
      ..
    } if allow_loop_breaks => *slots & !*implicit,
    Stmt::Close { slots, .. } => *slots,
    Stmt::Locals(slots, b, ..) => block(b, allow_loop_breaks) & !*slots,
    Stmt::If(_, a, b) => block(a, allow_loop_breaks) | block(b, allow_loop_breaks),
    Stmt::ElseIf(arms, tail) => arms
      .iter()
      .fold(block(tail, allow_loop_breaks), |m, (_, b)| {
        m | block(b, allow_loop_breaks)
      }),
    Stmt::While(a, _, b, ..) => block(a, false) | block(b, false),
    Stmt::For(_, _, b, _) | Stmt::Each(_, _, _, b, _) | Stmt::Repeat(b, _, ..) => block(b, false),
    _ => Registers::EMPTY,
  }
}

use Expr::{Reg, K};
fn rk(x: usize) -> Expr {
  if x < 256 {
    Reg(x)
  } else {
    K(x - 256)
  }
}
fn retain_local_operand(operand: usize, dest: usize) -> Expr {
  if operand < dest {
    Expr::RetainedLocal(operand)
  } else {
    rk(operand)
  }
}
fn regs(start: usize, n: usize) -> Vec<Expr> {
  (start..start + n).map(Reg).collect()
}
pub(crate) fn binary(op: &'static str, a: Expr, b: Expr) -> Expr {
  Expr::Binary(op, Box::new(a), Box::new(b), None)
}
fn field(t: Expr, k: Expr) -> Expr {
  Expr::Field(Box::new(t), Box::new(k))
}
pub(crate) fn negate(e: Expr) -> Expr {
  match e {
    Expr::Unary(UnaryOp::Not, x) => *x,
    Expr::Binary("==", a, b, _) => Expr::Binary("~=", a, b, None),
    Expr::Binary("~=", a, b, _) => Expr::Binary("==", a, b, None),
    e => Expr::Unary(UnaryOp::Not, Box::new(e)),
  }
}
impl Expr {
  pub(super) fn is_boolean(&self) -> bool {
    match self {
      Expr::Bool(_)
      | Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, _)
      | Expr::Binary("==" | "~=" | "<" | "<=" | ">" | ">=", _, _, _) => true,
      Expr::Binary("and" | "or", left, right, _) => left.is_boolean() && right.is_boolean(),
      _ => false,
    }
  }
}
pub(super) fn boolean(e: Expr) -> Expr {
  if e.is_boolean() {
    e
  } else {
    Expr::Unary(
      UnaryOp::Not,
      Box::new(Expr::Unary(UnaryOp::Not, Box::new(e))),
    )
  }
}
// A backwards branch can wrap statements already lifted in the outer loop.
pub(super) fn has_free_break(body: &[Stmt]) -> bool {
  body.iter().any(|stmt| match stmt {
    Stmt::Break => true,
    Stmt::If(_, yes, no) => has_free_break(yes) || has_free_break(no),
    Stmt::ElseIf(arms, tail) => has_free_break(tail) || arms.iter().any(|(_, b)| has_free_break(b)),
    Stmt::Locals(_, b, ..) => has_free_break(b),
    _ => false,
  })
}

// A close at the end of a break arm can be implicit in the enclosing loop.
// Breaks in nested loops do not exit this iteration's scope.
fn loop_break_closes<'a>(
  body: &'a mut [Stmt],
  exits: &mut Vec<(usize, &'a mut Registers, &'a mut CloseKind)>,
  approaching: &impl Fn(usize) -> Registers,
) -> Registers {
  let body = match body {
    [prefix @ .., Stmt::Close {
      slots, pc, kind, ..
    }, Stmt::Break] => {
      exits.push((*pc, slots, kind));
      prefix
    }
    _ => body,
  };
  body.iter_mut().fold(Registers::EMPTY, |closed, stmt| {
    closed
      | match stmt {
        Stmt::If(_, yes, no) => {
          loop_break_closes(yes, exits, approaching) | loop_break_closes(no, exits, approaching)
        }
        Stmt::ElseIf(arms, tail) => arms
          .iter_mut()
          .fold(loop_break_closes(tail, exits, approaching), |m, (_, b)| {
            m | loop_break_closes(b, exits, approaching)
          }),
        Stmt::Close {
          slots, pc, kind, ..
        } => {
          record_scope_close(slots, kind, approaching(*pc));
          *slots
        }
        _ => closed_slots(stmt),
      }
  })
}

fn record_scope_close(slots: &mut Registers, kind: &mut CloseKind, open: Registers) {
  let physical = *slots & open;
  if physical == Registers::EMPTY {
    *kind = CloseKind::Scope(*slots);
  }
  *slots = physical;
}

fn loop_close_base(body: &[Stmt]) -> Option<usize> {
  body
    .iter()
    .filter_map(|stmt| match stmt {
      Stmt::Close { base, .. } => Some(*base),
      Stmt::If(_, yes, no) => loop_close_base(yes)
        .into_iter()
        .chain(loop_close_base(no))
        .min(),
      Stmt::ElseIf(arms, tail) => arms
        .iter()
        .filter_map(|(_, arm)| loop_close_base(arm))
        .chain(loop_close_base(tail))
        .min(),
      Stmt::Locals(_, body, ..) => loop_close_base(body),
      _ => None,
    })
    .min()
}

// A loop with several back edges can still have one entry condition.
// Peel its first break guard, keeping any receiver or call setup inside
// the loop so it runs again on every iteration.
fn while_loop(mut body: Vec<Stmt>, scope: Option<ConditionalScope>, has_entry_break: bool) -> Stmt {
  fn break_guard(stmt: &Stmt) -> Option<Expr> {
    let Stmt::If(test, yes, no) = stmt else {
      return None;
    };
    let (test, arm) = match (&yes[..], &no[..]) {
      ([inner], []) => (test.clone(), inner),
      ([], [inner]) => (negate(test.clone()), inner),
      _ => return None,
    };
    if matches!(arm, Stmt::Break) {
      Some(test)
    } else {
      Some(binary("and", test, break_guard(arm)?))
    }
  }
  if let Some(i) = body
    .iter()
    .position(|stmt| !matches!(stmt, Stmt::Set(..) | Stmt::Call { .. }))
    .filter(|_| !has_entry_break)
  {
    if let Some(guard) = break_guard(&body[i]) {
      let rest = &body[i + 1..];
      let captures_a_binding = scope.as_ref().is_some_and(|scope| {
        let private = crate::simplify::captures(rest)
          & crate::simplify::before(rest, Registers::EMPTY, Registers::EMPTY)
          & !(Registers::below(scope.first_local) | scope.captures.carried);
        body[..i].iter().any(|stmt| {
          matches!(stmt, Stmt::Set(to, _) if to.iter().any(|value|
            matches!(value, Reg(reg) if private.contains(*reg))))
        })
      });
      // An early break may follow the initializer of a local that spans
      // the rest of the body. Keep that initializer in the loop's scope.
      if !captures_a_binding {
        let rest = body.split_off(i + 1);
        body.pop();
        return Stmt::While(body, guards::invert_guard(guard), rest, scope);
      }
    }
  }
  Stmt::While(Vec::new(), Expr::Bool(true), body, scope)
}
enum FieldArithmetic {
  Temporaries,
  ResultLocal,
}

struct FirstReferences {
  constants: Vec<usize>,
  upvalues: Vec<usize>,
}

struct Lift<'a> {
  f: &'a Function,
  optimization: OptimizationLevel,
  all_captures: Registers,
  open_at: std::cell::OnceCell<Vec<Registers>>,
  loop_headers: std::cell::OnceCell<std::collections::BTreeMap<usize, usize>>,
  next_control: std::cell::OnceCell<Vec<usize>>,
  live_before: std::cell::OnceCell<Vec<Registers>>,
  first_references: std::cell::OnceCell<FirstReferences>,
  assignment_nils: HashSet<usize>,
  entry_assignment_base: Option<usize>,
  graph_budget: Option<usize>,
}
impl<'a> Lift<'a> {
  fn new(f: &'a Function, optimization: OptimizationLevel) -> Self {
    Self {
      f,
      optimization,
      all_captures: flow::captures(f),
      open_at: std::cell::OnceCell::new(),
      loop_headers: std::cell::OnceCell::new(),
      next_control: std::cell::OnceCell::new(),
      live_before: std::cell::OnceCell::new(),
      first_references: std::cell::OnceCell::new(),
      assignment_nils: HashSet::new(),
      entry_assignment_base: None,
      graph_budget: None,
    }
  }
  fn ins(&self, pc: usize) -> Option<(usize, usize, usize, usize, usize)> {
    Some(fields(*self.f.code.get(pc)?))
  }
  fn first_constant_references(&self) -> &[usize] {
    &self.first_references().constants
  }
  fn first_references(&self) -> &FirstReferences {
    self.first_references.get_or_init(|| {
      let mut constants = vec![usize::MAX; self.f.constants.len()];
      let mut upvalues = vec![usize::MAX; usize::from(self.f.signature[0])];
      let mut code = self.f.code.iter().copied().enumerate();
      while let Some((pc, word)) = code.next() {
        let (op, _, b, c, bx) = fields(word);
        let mut mark = |index: usize| {
          if let Some(first) = constants.get_mut(index) {
            *first = (*first).min(pc);
          }
        };
        match op {
          1 | 5 | 7 => mark(bx),
          4 | 8 => {
            // GETUPVAL after a CLOSURE can be the first reference too.
            if let Some(first) = upvalues.get_mut(b) {
              *first = (*first).min(pc);
            }
          }
          6 | 11 if c >= 256 => mark(c - 256),
          9 | 12..=17 | 23..=25 => {
            if b >= 256 {
              mark(b - 256);
            }
            if c >= 256 {
              mark(c - 256);
            }
          }
          34 if c == 0 => {
            code.next(); // An extended SETLIST block number is data.
          }
          _ => {}
        }
      }
      FirstReferences {
        constants,
        upvalues,
      }
    })
  }
  fn retain_call_before_global_store(&self, pc: usize, slot: usize, target: usize) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip {
      return false;
    }
    if self.call_constant_before_store(pc, slot, target) {
      return true;
    }
    if pc < 2 || !matches!(self.ins(pc - 1), Some((28, a, 2, 2, _)) if a == slot) {
      return false;
    }
    let reference = match self.ins(pc - 2) {
      Some((5, argument_slot, _, _, argument)) if argument_slot == slot + 1 => {
        Some((argument, pc - 2))
      }
      Some((0, argument_slot, _, _, _)) if argument_slot == slot + 1 && pc >= 3 => {
        match self.ins(pc - 3) {
          Some((5, callee_slot, _, _, callee)) if callee_slot == slot => Some((callee, pc - 3)),
          _ => None,
        }
      }
      _ => None,
    };
    let Some((constant, reference_pc)) = reference else {
      return false;
    };
    // A direct assignment interns its global target before parsing the call.
    // Keep the result in a local when these first references show the reverse order.
    let first = self.first_constant_references();
    constant < target
      && first.get(constant) == Some(&reference_pc)
      && first.get(target) == Some(&pc)
  }
  fn assigned_call_result_before_store(&self, pc: usize) -> Option<usize> {
    // The call fills a temporary, then a MOVE updates the binding that
    // supplies an operand to the store.
    if self.optimization != OptimizationLevel::Roundtrip || pc < 2 {
      return None;
    }
    let (28, base, _, 2, _) = self.ins(pc - 2)? else {
      return None;
    };
    let (0, dst, src, ..) = self.ins(pc - 1)? else {
      return None;
    };
    (base == src && dst < src).then_some(dst)
  }
  fn retains_assigned_field_receiver(&self, pc: usize, table: usize, result: usize) -> bool {
    // The first call assigns its result to an existing local. The next
    // call reuses the temporary for the field value.
    table < result
      && result < 256
      && pc >= 4
      && matches!(self.ins(pc - 4), Some((28, slot, _, 2, _)) if slot == result)
      && matches!(self.ins(pc - 3), Some((0, dst, src, ..)) if dst == table && src == result)
      && matches!(self.ins(pc - 2), Some((4 | 5, slot, ..)) if slot == result)
      && matches!(self.ins(pc - 1), Some((28, slot, 1, 2, _)) if slot == result)
  }

  fn retains_constructor_receiver(
    &self,
    body: &[Stmt],
    table: usize,
    pc: usize,
    end: usize,
  ) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip
      || !self
        .prepared_value_base(pc + 1, end)
        .is_some_and(|base| base > table)
      || self.captured_at(pc).contains(table)
    {
      return false;
    }

    let mut records = 0;
    for statement in body.iter().rev().take(64) {
      match statement {
        Stmt::Set(targets, values) => {
          if targets
            .iter()
            .any(|target| matches!(target, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table))
          {
            // NEWTABLE encodes an upper bound on the record count. A store
            // beyond that count must follow the initializer, even for a mixed
            // constructor whose list fields are flushed separately.
            return matches!(
              (targets.as_slice(), values.as_slice()),
              ([Expr::Reg(slot)], [Expr::Table { base, remaining_records, .. }])
                if *slot == table && *base == table && records >= *remaining_records
            );
          }
          if matches!(targets.as_slice(), [Expr::Field(receiver, _)]
            if matches!(&**receiver, Expr::Reg(slot) | Expr::RetainedLocal(slot) if *slot == table))
          {
            records += 1;
          }
        }
        Stmt::List(..) => {}
        Stmt::Call { base, .. } if *base > table => {}
        _ => break,
      }
    }
    false
  }

  fn field_arithmetic(&self, pc: usize, start: usize, end: usize) -> Option<FieldArithmetic> {
    let (12..=17, base, left, right, _) = self.ins(pc)? else {
      return None;
    };
    let setup = pc.checked_sub(3)?;
    if setup < start || pc + 1 >= end || left != base || right <= base || right >= 256 {
      return None;
    }
    let (6, loaded, receiver, key, _) = self.ins(setup)? else {
      return None;
    };
    if loaded != base
      || receiver >= base
      || key < 256
      || !matches!(self.ins(setup + 1), Some((4 | 5, dst, ..)) if dst == right)
      || !matches!(self.ins(setup + 2), Some((6, dst, table, member, _))
        if dst == right && table == right && member >= 256)
      || !matches!(self.ins(pc + 1), Some((9, table, member, value, _))
        if table == receiver && member == key && value == base)
    {
      return None;
    }
    // Both arithmetic operands occupy the slots just used by the field
    // results. Otherwise a call may have reserved both as result locals.
    if right == base + 1 {
      return Some(FieldArithmetic::Temporaries);
    }
    let count = right - base;
    let call = setup.checked_sub(count + 1)?;
    (call >= start
      && matches!(self.ins(call), Some((28, result, _, results, _))
        if result == base && results == count + 1)
      && (call + 1..setup).rev().zip(base..right).all(|(pc, slot)| {
        matches!(self.ins(pc), Some((9, table, member, value, _))
          if table < base && member >= 256 && value == slot)
      }))
    .then_some(FieldArithmetic::ResultLocal)
  }

  fn retain_call_before_direct_field_store(
    &self,
    pc: usize,
    table: usize,
    key: usize,
    result: usize,
  ) -> bool {
    self.optimization == OptimizationLevel::Roundtrip
      && key >= 256
      && result > table
      && result < 256
      && self.call_constant_before_store(pc, result, key - 256)
  }

  fn retain_field_read_before_next_store(&self, pc: usize, table: usize, result: usize) -> bool {
    if self.optimization != OptimizationLevel::Roundtrip || !(table < result && result < 255) {
      return false;
    }
    // The next field read allocates above this store's value. Inlining the
    // first read would free its slot and shift the second read down.
    pc.checked_sub(1).is_some_and(|read| {
      matches!(self.ins(read), Some((6, dst, receiver, key, _))
        if dst == result && receiver < result && key >= 256)
    }) && matches!(self.ins(pc + 1), Some((6, dst, receiver, key, _))
      if dst == result + 1 && receiver < result && key >= 256)
      && matches!(self.ins(pc + 2), Some((9, dst, key, value, _))
        if dst < result && key >= 256 && value == result + 1)
  }

  fn call_constant_before_store(&self, pc: usize, result: usize, target: usize) -> bool {
    if pc < 2 {
      return false;
    }
    let Some((28, function, count @ 1.., 2, _)) = self.ins(pc - 1) else {
      return false;
    };
    if function != result {
      return false;
    }
    // Inline assignments intern the destination before parsing the call.
    // Earlier first references in the call setup distinguish a saved result.
    let references = self.first_constant_references();
    if references.get(target) != Some(&pc) {
      return false;
    }
    let before_target =
      |constant, reference| constant < target && references.get(constant) == Some(&reference);
    let mut setup = pc - 2;
    let mut remaining_arguments = count - 1;
    let mut earlier_argument = false;
    // Walk back through the fixed arguments. SELF prepares the receiver
    // together with the callee, leaving one argument to account for.
    while remaining_arguments > 0 {
      let Some((op, destination, source, c, bx)) = self.ins(setup) else {
        return false;
      };
      if destination != result + remaining_arguments {
        break;
      }
      match op {
        0 if source < result => {}
        1 | 5 => earlier_argument |= before_target(bx, setup),
        2 if source <= 1 && c == 0 => {}
        4 => {}
        6 if source < result && c >= 256 => earlier_argument |= before_target(c - 256, setup),
        6 if source == destination && c >= 256 => {
          earlier_argument |= before_target(c - 256, setup);
          let Some(receiver) = setup.checked_sub(1) else {
            return false;
          };
          match self.ins(receiver) {
            Some((5, dst, _, _, global)) if dst == destination => {
              earlier_argument |= before_target(global, receiver);
            }
            Some((4, dst, ..)) if dst == destination => {}
            _ => return false,
          }
          setup = receiver;
        }
        _ => break,
      }
      let Some(previous) = setup.checked_sub(1) else {
        return false;
      };
      setup = previous;
      remaining_arguments -= 1;
    }
    match (remaining_arguments, self.ins(setup)) {
      (0, Some((0, function, source, ..))) if function == result && source < result => {
        earlier_argument
      }
      (0, Some((4, function, ..))) if function == result => earlier_argument,
      (0, Some((5, function, _, _, callee))) if function == result => {
        earlier_argument || before_target(callee, setup)
      }
      (0, Some((6, function, receiver, member, _)))
      | (1, Some((11, function, receiver, member, _)))
        if function == result && receiver < result && member >= 256 =>
      {
        earlier_argument || before_target(member - 256, setup)
      }
      (0, Some((6, function, receiver, member, _)))
        if function == result && receiver == result && member >= 256 =>
      {
        // A global or captured table can be loaded into the callee's own slot.
        let Some(load) = setup.checked_sub(1) else {
          return false;
        };
        let earlier_receiver = match self.ins(load) {
          Some((5, dst, _, _, global)) if dst == result => before_target(global, load),
          Some((4, dst, ..)) if dst == result => false,
          _ => return false,
        };
        earlier_receiver || before_target(member - 256, setup) || earlier_argument
      }
      _ => false,
    }
  }
  fn retains_key_before_next_store(
    &self,
    pc: usize,
    table: usize,
    key: usize,
    value: usize,
  ) -> bool {
    // The second store still uses the slot above the first key after the
    // first assignment has completed. Keep that key's slot reserved.
    if self.optimization != OptimizationLevel::Roundtrip
      || key >= 256
      || key <= table
      || value != key + 1
      || pc < 2
      || !matches!(self.ins(pc - 2), Some((28, a, _, 2, _)) if a == key)
      || !matches!(self.ins(pc - 1), Some((6, a, _, _, _)) if a == value)
      || !matches!(self.ins(pc + 1), Some((5, a, _, _, _)) if a == value)
      || !matches!(self.ins(pc + 2), Some((6, a, b, _, _)) if a == value && b == value)
    {
      return false;
    }
    if matches!(self.ins(pc + 3), Some((9, a, b, _, _)) if a == table && b == value) {
      return true;
    }

    // A short-circuit value can keep the computed key live until either
    // operand has supplied the value for the second store.
    let result = value + 1;
    let supplies_result = |at| {
      self
        .f
        .code
        .get(at)
        .is_some_and(|&word| fields(word).1 == result && values::value_instruction(word))
    };
    supplies_result(pc + 3)
      && matches!(self.ins(pc + 4), Some((26, tested, _, _, _)) if tested == result)
      && matches!(self.ins(pc + 5), Some((22, ..)))
      && self.target(pc + 5) == Some(pc + 7)
      && supplies_result(pc + 6)
      && matches!(self.ins(pc + 7), Some((9, a, b, c, _)) if a == table && b == value && c == result)
  }
  fn target(&self, pc: usize) -> Option<usize> {
    (pc + 1).checked_add_signed(self.ins(pc)?.4 as isize - 131071)
  }
  fn assignment_reuse_base(
    &self,
    pc: usize,
    end: usize,
    include_field_receiver: bool,
  ) -> Option<usize> {
    let (op, base, _, skip, _) = self.ins(pc)?;
    match op {
      10 | 11 => Some(base),
      1..=3 if op != 2 || skip == 0 => {
        // A following return can consume a single literal from this slot.
        matches!(self.ins(pc + 1), Some((30, returned, 2, ..)) if returned == base).then_some(base)
      }
      0 | 4..=6 => {
        // A load can also assign to a local directly. Look for a consumer
        // that uses the loaded slot as the base of its operand frame.
        for at in pc + 1..end {
          match self.ins(at)? {
            (28 | 29, callee, ..) if callee == base => return Some(base),
            (30, returned, count, ..) if returned == base && count > 2 => return Some(base),
            (9, receiver, ..) if receiver == base => {
              // The receiver's slot is temporary if the expression after
              // this store starts its own operand frame at the same base.
              return (include_field_receiver
                || self.prepared_value_base(at + 1, end) == Some(base))
              .then_some(base);
            }
            (6 | 11, dst, receiver, ..) if dst == base && receiver == base => {}
            (0 | 1 | 3..=6 | 10..=21 | 28, dst, ..) if dst > base => {}
            (2, dst, _, 0, _) if dst > base => {}
            (9, table, ..) | (34, table, _, 1.., _) if table > base => {}
            _ => break,
          }
        }
        None
      }
      _ => None,
    }
  }
  fn guarded_assignment_reuse_base(&self, pc: usize, end: usize) -> Option<usize> {
    let (op, tested, left, right, _) = self.ins(pc)?;
    if !matches!(op, 23..=26) || self.ins(pc + 1)?.0 != 22 {
      return None;
    }
    let start = pc + 2;
    let stop = end.min(self.target(pc + 1)?);
    if start >= stop {
      return None;
    }
    // A guard over existing operands leaves the assignment's frame free
    // for the first assignment or call in its fallthrough block.
    let base = self
      .assignment_reuse_base(start, stop, false)
      .or_else(|| self.prepared_assignment_base(start, stop))?;
    let existing = |operand| operand < base || operand >= 256;
    (if op == 26 {
      tested < base
    } else {
      existing(left) && existing(right)
    })
    .then_some(base)
  }
  fn assignment_successor(&self, mut next: usize, end: usize) -> (usize, Registers, bool) {
    let mut reads = Registers::EMPTY;
    let mut constant_stores = true;
    let limit = end.min(next + 32);
    // These stores can run between two operand frames without allocating.
    // Remember their operands to rule out reuse across a live temporary.
    while next < limit {
      match self.ins(next) {
        Some((7 | 8, value, ..)) => {
          reads |= slot(value);
          constant_stores = false;
        }
        Some((9, table, key, value, _)) => {
          reads |= slot(table) | slot(key) | slot(value);
          constant_stores &= value >= 256;
        }
        _ => break,
      }
      next += 1;
    }
    (next, reads, constant_stores)
  }
  fn nil_store_reuses_top_slot(&self, pc: usize, end: usize, last: usize) -> bool {
    let following = pc + 2;
    (following < end)
      && matches!(self.ins(pc + 1), Some((7 | 8, source, ..)) if source == last)
      && self.assignment_reuse_base(following, end, false) == Some(last)
      && !self.captured_at(pc).contains(last)
      && !self.live_at(following).contains(last)
      && !self.has_external_entry(pc, following + 1)
  }
  fn terminal_assignment_base(&self, pc: usize, next: usize, end: usize) -> Option<usize> {
    let base = match self.ins(pc)? {
      (0, dst, source, ..) if dst < source => source,
      (9, _, _, source, _) if source < 256 => source,
      (7 | 8, source, ..) => source,
      _ => return None,
    };
    let existing = |operand| operand < base || operand >= 256;
    if next == end {
      return Some(base);
    }
    match self.ins(next)? {
      (30, _, 1, ..) => Some(base),
      (30, returned, 2, ..) if returned < base => Some(base),
      // An edge leaving a block may consume no temporary registers. The
      // staged source of the final store supplies a candidate in this case.
      (22, ..) if self.target(next)? >= end => Some(base),
      (23..=25, _, left, right, _) if existing(left) && existing(right) => Some(base),
      (26, tested, ..) if tested < base => Some(base),
      (31 | 33 | 35, ..) => Some(base),
      (1 | 3, dst, ..) if dst == base => Some(base),
      _ => None,
    }
  }
  fn reversed_assignment_names(&self, start: usize, end: usize) -> bool {
    // The parser visits the targets from left to right, interning names
    // and numbering upvalues before the compiler emits the reversed stores.
    let references = self.first_references();
    let mut constant = None;
    let mut upvalue = None;
    for pc in start..end {
      let (index, first, previous) = match self.ins(pc) {
        Some((7, _, _, _, name)) => (name, &references.constants, &mut constant),
        Some((9, _, key @ 256.., _, _)) => (key - 256, &references.constants, &mut constant),
        Some((8, _, index, _, _)) => (index, &references.upvalues, &mut upvalue),
        _ => continue,
      };
      if first.get(index) == Some(&pc) {
        if previous.is_some_and(|higher| higher > index) {
          return true;
        }
        *previous = Some(index);
      }
    }
    false
  }
  fn preserve_guard_bindings(
    &self,
    prefix: &mut [Stmt],
    branch: &mut Stmt,
    next: usize,
    end: usize,
  ) {
    let Stmt::If(test, yes, no) = branch else {
      return;
    };
    if next >= end {
      return;
    }
    let allocation = self.assignment_reuse_base(next, end, false).or_else(|| {
      // A following simple guard can return or call on its fallthrough.
      // Its test does not release any of the active locals.
      let (op, ..) = self.ins(next)?;
      (matches!(op, 23..=26) && next + 2 < end && self.ins(next + 1)?.0 == 22)
        .then(|| self.assignment_reuse_base(next + 2, end, false))
        .flatten()
    });
    let Some(allocation) = allocation else {
      return;
    };
    // Consecutive initializers below the join's temporary base can
    // belong to the enclosing block even if both arms overwrite them.
    let mut first = allocation;
    let mut prefix_start = prefix.len();
    for (index, stmt) in prefix.iter().enumerate().rev() {
      let Stmt::Set(targets, values) = stmt else {
        break;
      };
      let Some(start) = first
        .checked_sub(targets.len())
        .filter(|_| !targets.is_empty())
      else {
        break;
      };
      let slots = range(start, first);
      if stmt.local_initializer() != Some(slots)
        // The call can read its callee and arguments from the same
        // slots that its results initialize.
        && !(matches!(values.as_slice(), [Expr::Call(_, _, base) | Expr::Method(_, _, _, base)] if *base == start)
          && targets
            .iter()
            .zip(start..first)
            .all(|(target, reg)| matches!(target, Reg(r) if *r == reg)))
      {
        break;
      }
      first = start;
      prefix_start = index;
    }
    // Value liveness and choice reconstruction already handle slots
    // consumed by the test or by the code after the branch.
    let locals = range(first, allocation) & !test.reads();
    if locals == Registers::EMPTY {
      return;
    }
    let locals = locals & !self.live_at(next);
    if locals == Registers::EMPTY {
      return;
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
    retain_writes(yes, locals);
    retain_writes(no, locals);
    for stmt in &mut prefix[prefix_start..] {
      if stmt
        .local_initializer()
        .is_some_and(|slots| slots & !locals == Registers::EMPTY)
      {
        if let Stmt::Set(_, values) = stmt {
          if let [value @ (Expr::Nil | Expr::Bool(_) | Expr::K(_))] = values.as_mut_slice() {
            *value = Expr::RetainedLiteral(Box::new(std::mem::replace(value, Expr::Nil)));
          }
        }
      }
    }
  }
  fn push_statement(&self, body: &mut Vec<Stmt>, mut statement: Stmt, next: usize, end: usize) {
    if self.optimization == OptimizationLevel::Roundtrip {
      self.preserve_guard_bindings(body, &mut statement, next, end);
    }
    body.push(statement);
  }
  fn nil_expression_operands(&self, pc: usize, first: usize, last: usize) -> bool {
    // The false operand of `value or nil` writes into the tested slot.
    if first == last
      && pc >= 2
      && matches!(self.ins(pc - 2), Some((26, test, _, 1, _)) if test == first)
      && matches!(self.ins(pc - 1), Some((22, ..)))
      && self.target(pc - 1) == Some(pc + 1)
    {
      return true;
    }
    // One LOADNIL can supply several argument slots. The argument setup
    // above the range can end in a nested call with open results.
    let mut call = pc + 1;
    while self.ins(call).is_some_and(|(op, dst, _, skip, _)| {
      dst > last && (matches!(op, 0 | 1 | 4..=6 | 11..=21) || op == 2 && skip == 0)
    }) {
      call += 1;
    }
    // A leading nil can share the return range with literals above it.
    if last >= first
      && call > pc + 1
      && matches!(self.ins(call), Some((30, base, count, ..))
        if base == first && count == last - first + call - pc + 1)
      && (pc + 1..call).enumerate().all(|(offset, pc)| {
        matches!(self.ins(pc), Some((1, dst, ..) | (2, dst, 0..=1, 0, _))
          if dst == last + 1 + offset)
      })
    {
      return true;
    }
    let consumer = match self.ins(call) {
      Some((28 | 29, base, b, _, _)) if base < first && last < base + b => Some(call),
      Some((28, base, b, 0, _))
        if base == last + 1
          && b != 0
          && matches!(self.ins(pc + 1), Some((0 | 4 | 5 | 6 | 11, dst, ..)) if dst == base)
          && matches!(self.ins(call + 1), Some((28 | 29, outer, 0, _, _)) if outer < first) =>
      {
        Some(call + 1)
      }
      _ => None,
    };
    let slots = range(first, last + 1);
    if slots & self.captured_at(pc) == Registers::EMPTY
      && consumer.is_some_and(|end| {
        // Fixed call results overwrite argument slots in their range.
        let overwritten = match self.ins(end) {
          Some((28, base, _, count, _)) if count > 1 => range(base, base + count - 1),
          _ => Registers::EMPTY,
        };
        self.dead_from(vec![(end + 1, slots & !overwritten)])
      })
    {
      return true;
    }
    // The first operand of `x, y = nil, table.field[key]` stays in a
    // temporary until the indexed second value has been stored into `y`.
    first == last
      && matches!(
        (self.ins(pc + 1), self.ins(pc + 2), self.ins(pc + 3)),
        (Some((6, scratch, table, key, _)), Some((6, lookup, base, index, _)),
          Some((0, clear, source, ..)))
          if scratch == first + 1 && base == scratch && source == first
            && clear < first && lookup < first && clear != lookup
            && table != first && key != first && index != first
      )
  }
  fn for_body(
    &mut self,
    start: usize,
    latch: usize,
    exit: usize,
    bindings: Registers,
    depth: usize,
  ) -> Option<(Vec<Stmt>, IterationCaptures)> {
    let mut body = self.region(start, latch, depth, Some(exit))?;
    if self.optimization == OptimizationLevel::Roundtrip {
      if let Some(reserved) = self.iteration_reserves_nil(start, latch, bindings) {
        if let Some(Stmt::Set(_, values)) = body
          .first_mut()
          .filter(|stmt| stmt.local_initializer() == Some(reserved))
        {
          if let [value @ Expr::Nil] = values.as_mut_slice() {
            *value = Expr::RetainedLiteral(Box::new(Expr::Nil));
          }
        }
      }
    }
    let (_, base, ..) = self.ins(latch)?;
    let captures = self.iteration_captures(&mut body, start..latch, exit, base, bindings);
    Some((body, captures))
  }
  fn conditional_scope(
    &self,
    body: &mut Vec<Stmt>,
    start: usize,
    latch: usize,
    exit: usize,
  ) -> Option<ConditionalScope> {
    if self.all_captures == Registers::EMPTY {
      return None;
    }
    let base = loop_close_base(body)?;
    let captures = self.iteration_captures(body, start..latch, exit, base, Registers::EMPTY);
    Some(ConditionalScope {
      first_local: base,
      captures,
      closes_after_test: self.closes_after_loop_test(latch, exit),
    })
  }
  fn closes_after_loop_test(&self, latch: usize, exit: usize) -> bool {
    let Some(test) = latch.checked_sub(5) else {
      return false;
    };
    // Lua emits one close for a true until test and another for a false
    // test. The false edge lands on its CLOSE before going around again.
    matches!(
      (self.ins(test), self.ins(latch - 3), self.ins(latch - 1)),
      (Some((23..=26, ..)), Some((35, exit_base, ..)), Some((35, repeat_base, ..)))
        if exit_base == repeat_base
    ) && self.target(test + 1) == Some(latch - 1)
      && self.ins(test + 1).is_some_and(|ins| ins.0 == 22)
      && self.ins(latch - 2).is_some_and(|ins| ins.0 == 22)
      && self.target(latch - 2) == Some(exit)
  }
  fn iteration_captures(
    &self,
    body: &mut Vec<Stmt>,
    region: std::ops::Range<usize>,
    exit: usize,
    base: usize,
    bindings: Registers,
  ) -> IterationCaptures {
    let (start, latch) = (region.start, region.end);
    let mut captures = IterationCaptures {
      lexical: Registers::EMPTY,
      carried: self.captured_at(start),
    };
    if self.all_captures == Registers::EMPTY {
      return captures;
    }
    let targets = if self.graph_budget.is_some() {
      self.exit_targets(exit)
    } else {
      vec![exit]
    };
    if targets.iter().any(|&target| target >= self.f.code.len()) {
      return captures;
    }
    let open = targets.iter().fold(
      captures.carried | self.captured_at(latch),
      |open, &target| open | self.captured_at(target),
    );
    let private = self.all_captures & !(open | self.live_at(exit));
    // A close at the latch may end the visible iterator bindings. Other
    // close instructions can end a body-local scope anywhere in the loop.
    let at_latch = matches!(body.last(), Some(Stmt::Close { pc, .. }) if *pc + 1 == latch);
    let split = body.len() - usize::from(at_latch);
    let (statements, tail) = body.split_at_mut(split);
    let approaching = |pc| self.captured_at(pc);
    let mut native = match tail {
      [Stmt::Close { slots, .. }] => *slots & bindings & private,
      _ => Registers::EMPTY,
    };
    // Lua's breakstat closes at the base of the loop, including its
    // hidden control registers, then jumps to the loop's exit.
    let exits_loop = |pc| {
      self.ins(pc).is_some_and(|i| i.0 == 35 && i.1 == base)
        && self.ins(pc + 1).is_some_and(|i| i.0 == 22)
        && self
          .target(pc + 1)
          .is_some_and(|target| targets.contains(&target))
    };
    for (pc, word) in self.f.code.iter().enumerate().take(latch - 1).skip(start) {
      let (op, a, _, _, _) = fields(*word);
      if op == 35 && !exits_loop(pc) {
        native &= !(self.captured_at(pc) & !Registers::below(a));
      }
    }
    let mut break_closes = Vec::new();
    native &= !loop_break_closes(statements, &mut break_closes, &approaching);
    for (pc, slots, kind) in break_closes {
      if exits_loop(pc) {
        // An earlier arm can make the compiler emit CLOSE even when the
        // captured slot is never open along this particular break path.
        *kind = CloseKind::Break(*slots & private & !bindings);
        *slots &= self.captured_at(pc) & !native;
      } else {
        record_scope_close(slots, kind, approaching(pc));
      }
    }
    if let [stmt @ Stmt::Close { .. }] = tail {
      let Stmt::Close { slots, kind, .. } = stmt else {
        unreachable!();
      };
      *slots &= !native;
      record_scope_close(slots, kind, approaching(latch - 1));
      if stmt.empty_close() {
        body.pop();
      }
    }
    captures.lexical = native;
    captures
  }
  fn else_arms(
    &mut self,
    fallthrough: usize,
    otherwise: usize,
    join: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<(Vec<Stmt>, Vec<Stmt>)> {
    let yes = self.region(fallthrough, otherwise - 1, depth, loop_exit)?;
    let no = if otherwise == join {
      vec![Stmt::Empty]
    } else {
      self.else_region(otherwise, join, depth, loop_exit)?
    };
    Some((yes, no))
  }
  // With more values than targets Lua evaluates the entire expression
  // list in consecutive slots, then stores only the assigned prefix.
  fn retain_discarded_assignment_values(
    &self,
    pc: usize,
    end: usize,
    body: &mut Vec<Stmt>,
    stmt: &mut Stmt,
  ) -> Option<()> {
    let Stmt::Set(to, from) = stmt else {
      return None;
    };
    let ([target @ (Expr::Global(_) | Expr::Up(_) | Expr::Field(..))], [Reg(base)]) =
      (to.as_slice(), from.as_slice())
    else {
      return None;
    };
    let (_, last, ..) = self.ins(pc.checked_sub(1)?)?;
    if last <= *base || target.reads() & !Registers::below(*base) != Registers::EMPTY {
      return None;
    }
    let count = last - *base + 1;
    let first = pc.checked_sub(count)?;
    let previous = body.len().checked_sub(count)?;
    let next = pc + 1;
    if next >= end
      || !matches!(self.ins(next),
        Some((4..=6 | 10 | 11, allocation, ..)) if allocation <= *base
      )
      || (self.live_at(next) | self.captured_at(pc)) & range(*base, last + 1) != Registers::EMPTY
    {
      return None;
    }
    let mut values = Vec::with_capacity(count);
    for (offset, producer) in body[previous..].iter().enumerate() {
      let register = *base + offset;
      let (op, a, b, c, _) = self.ins(first + offset)?;
      if a != register || !(matches!(op, 0 | 1 | 4..=6) || op == 2 && c == 0 || op == 3 && a == b) {
        return None;
      }
      let Stmt::Set(lhs, rhs) = producer else {
        return None;
      };
      let ([Reg(dst)], [value]) = (lhs.as_slice(), rhs.as_slice()) else {
        return None;
      };
      if *dst != register || value.reads() & !Registers::below(*base) != Registers::EMPTY {
        return None;
      }
      values.push(value.clone());
    }
    if self.has_external_entry(first, pc + 1) {
      return None;
    }
    body.truncate(previous);
    *from = values;
    Some(())
  }
  fn skipped_arm_end(
    &self,
    jump: usize,
    end: usize,
    local_target: impl FnOnce(usize) -> usize,
  ) -> Option<usize> {
    let (22, ..) = self.ins(jump)? else {
      return None;
    };
    let target = local_target(self.target(jump)?);
    (jump + 1 < target && target <= end && !self.has_external_entry(jump, target)).then_some(target)
  }

  fn threaded_arm_join(&self, end: usize, loop_exit: Option<usize>) -> Option<usize> {
    let (22, ..) = self.ins(end)? else {
      return None;
    };
    let target = self.target(end)?;
    (target > end
      || loop_exit == Some(end + 1) && self.unconditional_back_edge(end) == Some(target))
    .then_some(target)
  }

  // Lua interns truthy string tests even when the condition emits no code.
  fn folded_string_condition(&self, arm: std::ops::Range<usize>) -> Option<Expr> {
    let references = self.first_constant_references();
    let first = references
      .iter()
      .position(|pc| arm.contains(pc))
      .or_else(|| (arm.end == self.f.code.len()).then_some(references.len()))?;
    let count = (0..first)
      .rev()
      .take_while(|&index| {
        references[index] == usize::MAX && matches!(self.f.constants[index], Constant::String(_))
      })
      .count();
    (first - count..first)
      .map(Expr::K)
      .reduce(|a, b| binary("and", a, b))
  }

  fn folded_string_anchor(&self, arm: std::ops::Range<usize>) -> Option<usize> {
    self
      .first_constant_references()
      .windows(2)
      .zip(&self.f.constants)
      .filter_map(|(pcs, constant)| {
        (pcs[0] == usize::MAX && matches!(constant, Constant::String(_)) && arm.contains(&pcs[1]))
          .then_some(pcs[1])
      })
      .max()
  }

  fn else_region(
    &mut self,
    start: usize,
    join: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<Vec<Stmt>> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return self.region(start, join, depth, loop_exit);
    }
    let (body, next) = self.region_with_end(start, join, depth, loop_exit)?;
    let skips_suffix = self.skipped_arm_end(next, join, |target| target) == Some(join);
    if !skips_suffix && next < join {
      return Some(body);
    }
    let literal = self.folded_string_condition(start..next);
    if skips_suffix {
      // An elseif with an always-true condition still ends with a jump
      // over the subsequent arms, which Lua keeps in the prototype.
      let budget = self.graph_budget;
      if let Some(tail) = self.else_region(next + 1, join, depth + 1, loop_exit) {
        return Some(vec![Stmt::If(
          literal.unwrap_or(Expr::Bool(true)),
          body,
          tail,
        )]);
      }
      self.graph_budget = budget;
    } else if let Some(literal) = literal {
      return Some(vec![Stmt::If(literal, body, Vec::new())]);
    }
    Some(body)
  }
  fn region(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<Vec<Stmt>> {
    let (mut body, next) = self.region_with_end(start, end, depth, loop_exit)?;
    self.append_dead_block(&mut body, next, end, depth, loop_exit);
    Some(body)
  }

  fn append_dead_block(
    &mut self,
    body: &mut Vec<Stmt>,
    next: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) {
    if self.optimization == OptimizationLevel::Roundtrip
      && next < end
      && matches!(body.last(), Some(Stmt::Return { .. } | Stmt::Break))
      && !self.has_edge((0..next).chain(end..self.f.code.len()), next..end)
    {
      let threaded = self.threaded_arm_join(end, loop_exit);
      let mut statements_end = end;
      while statements_end > next && self.ins(statements_end - 1).is_some_and(|ins| ins.0 == 35) {
        // The enclosing block will emit its own closes. A close skipped
        // by a forward arm belongs to that arm and must be lifted with it.
        let close = statements_end - 1;
        if close == next && statements_end == end {
          let base = self.ins(close).unwrap().1;
          if matches!(body.last(), Some(Stmt::Return { .. }))
            && crate::simplify::captures(body).contains(base)
            && !self.live_at(end).contains(base)
          {
            // Keep the scope boundary when the return captures a local
            // whose register is available again at the branch join.
            break;
          }
        }
        let closes_skipped_arm = (next..close).any(|jump| {
          self
            .skipped_arm_end(jump, end, |target| {
              if threaded == Some(target) {
                end
              } else {
                target
              }
            })
            .is_some_and(|target| target > close)
        });
        if closes_skipped_arm {
          break;
        }
        statements_end -= 1;
      }
      let budget = self.graph_budget;
      if let Some(suffix) = self.sequential_regions(next, statements_end, depth, loop_exit) {
        body.extend(suffix);
      } else {
        self.graph_budget = budget;
      }
    }
  }

  fn function_region(&mut self) -> Option<(Vec<Stmt>, bool)> {
    let end = self.f.code.len();
    let (mut body, next) = self.region_with_end(0, end, 0, None)?;
    let implicit_return = end.saturating_sub(1);
    if self.optimization != OptimizationLevel::Roundtrip
      || next >= implicit_return
      || !matches!(body.last(), Some(Stmt::Return { .. }))
      || !matches!(self.ins(implicit_return), Some((30, 0, 1, 0, _)))
      || !flow::code_stays_in_prefix(self.f, next)
    {
      return Some((body, false));
    }

    // The compiler keeps code after `do return ... end`. Lift each remaining
    // region in order, leaving the final implicit return for recompilation.
    if let Some(suffix) = self.sequential_regions(next, implicit_return, 0, None) {
      body.extend(suffix);
      return Some((body, true));
    }
    Some((body, false))
  }

  // A return ends one source block. The compiler can still emit
  // subsequent blocks before the end of the surrounding region.
  fn sequential_regions(
    &mut self,
    mut start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<Vec<Stmt>> {
    let mut body = Vec::new();
    while start < end {
      let (statements, next) = match self.region_with_end(start, end, depth, loop_exit) {
        Some(region) => region,
        None if self.graph_budget.is_none() => {
          // A dead block can still contain a branch threaded directly
          // to its enclosing loop's latch.
          self.graph_budget = Some(256 + 8 * (end - start));
          let lifted = self.region_with_end(start, end, depth, loop_exit);
          self.graph_budget = None;
          lifted?
        }
        None => return None,
      };
      if next <= start {
        return None;
      }
      body.extend(statements);
      start = next;
    }
    Some(body)
  }

  fn loop_after_terminal(
    &mut self,
    body: &mut Vec<Stmt>,
    index: usize,
    head: usize,
    continuation: std::ops::Range<usize>,
    latch: usize,
    depth: usize,
  ) -> Option<Stmt> {
    let exit = latch + 1;
    let after = continuation.end;
    if self.has_external_entry(head, exit)
      || self.has_edge(head..continuation.start, continuation.start..exit)
    {
      return None;
    }
    // Find the earliest suffix entirely consumed by the until test.
    // Any preceding instructions remain in the repeat's lexical body.
    let scope = |lift: &Self, body: &mut Vec<Stmt>| {
      lift.conditional_scope(body, head, latch, exit).or_else(|| {
        // A nested loop can close its own captures before this loop's
        // latch. Preserve the bindings open at this entry independently.
        (lift.all_captures != Registers::EMPTY).then(|| ConditionalScope {
          first_local: lift.f.signature[1] as usize + usize::from(lift.f.signature[2] & 4 != 0),
          captures: IterationCaptures {
            lexical: Registers::EMPTY,
            carried: lift.captured_at(head),
          },
          closes_after_test: false,
        })
      })
    };
    if self.unconditional_back_edge(latch) == Some(head) {
      let suffix = self.sequential_regions(after, latch, depth + 1, Some(exit))?;
      let mut repeated = body.split_off(index);
      repeated.extend(suffix);
      let scope = scope(self, &mut repeated);
      return Some(Stmt::While(Vec::new(), Expr::Bool(true), repeated, scope));
    }
    for start in after..latch {
      let budget = self.graph_budget;
      let recovered = self
        .repeat_condition(start, head, latch, depth + 1)
        .and_then(|(condition, base)| {
          let suffix = self.sequential_regions(after, start, depth + 1, Some(exit))?;
          let mut repeated = body.split_off(index);
          repeated.extend(suffix);
          let scope = scope(self, &mut repeated);
          Some(Stmt::Repeat(repeated, condition, scope, base))
        });
      if recovered.is_some() {
        return recovered;
      }
      self.graph_budget = budget;
    }
    None
  }

  fn compound_repeat(&mut self, head: usize, latch: usize, depth: usize) -> Option<Stmt> {
    let exit = latch + 1;
    let (test_jump, restart) = if self.closes_after_loop_test(latch, exit) {
      (latch - 4, latch - 1)
    } else {
      (latch, head)
    };
    if test_jump <= head || !matches!(self.ins(test_jump - 1)?.0, 23..=26) {
      return None;
    }
    for start in self.compound_repeat_starts(head, test_jump, restart)? {
      let budget = self.graph_budget;
      let recovered = self
        .repeat_condition(start, restart, test_jump, depth)
        .filter(|_| !self.has_external_entry(start, exit))
        .and_then(|(condition, base)| {
          let mut body = self.region(head, start, depth, Some(exit))?;
          if test_jump == latch {
            let scope = self.conditional_scope(&mut body, head, start, exit);
            return Some(Stmt::Repeat(body, condition, scope, base));
          }
          // Keep both explicit closes for the existing iteration scope
          // analysis. It can make the condition part of that lexical block.
          let done = self.region(test_jump + 1, restart, depth, Some(exit))?;
          body.push(Stmt::If(condition, done, Vec::new()));
          body.extend(self.region(restart, latch, depth, Some(exit))?);
          let scope = self.conditional_scope(&mut body, head, latch, exit);
          Some(Stmt::While(Vec::new(), Expr::Bool(true), body, scope))
        });
      if recovered.is_some() {
        return recovered;
      }
      self.graph_budget = budget;
    }
    None
  }

  fn region_with_end(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
  ) -> Option<(Vec<Stmt>, usize)> {
    if depth > 38 || end > self.f.code.len() || end < start {
      return None;
    }
    let mut body = Vec::new();
    let mut pc = start;
    let mut open: Option<(usize, Expr)> = None;
    // A then-arm ends at the JMP over its else-arm. A nested test can jump
    // directly to the same join instead of landing on that final JMP.
    let join = if self.ins(end).is_some_and(|i| i.0 == 22) {
      self.target(end).filter(|&target| target > end)
    } else {
      None
    };
    // An early jump to this loop's head has the same effect as reaching
    // its final back edge. Numeric and generic for loops have distinct
    // iterator instructions and keep their original targets.
    let back_edge = loop_exit
      .and_then(|exit| {
        let latch = exit.checked_sub(1)?;
        Some((self.unconditional_back_edge(latch)?, latch))
      })
      .filter(|_| self.graph_budget.is_some());
    let exit_targets = loop_exit
      .filter(|_| self.graph_budget.is_some())
      .map(|exit| self.exit_targets(exit))
      .unwrap_or_default();
    let local_target = |target| {
      if exit_targets.contains(&target) {
        return exit_targets[0];
      }
      if Some(target) == join {
        return end;
      }
      if let Some((head, latch)) = back_edge {
        if target == head {
          return latch;
        }
      }
      target
    };
    let threaded_arm_join = self.threaded_arm_join(end, loop_exit);
    // Identify the start of repeated condition evaluation, including its operands.
    let mut offsets = std::collections::BTreeMap::new();
    // Associate statement boundaries with their bytecode positions.
    // SELF emits two statements, and an open call emits none yet.
    let mut assignment_origins = Vec::new();
    let mut assignment_end = (start, 0);
    // An inner SETLIST ends assignment setup but leaves its outer table open.
    let mut table_origins = std::collections::BTreeMap::new();
    while pc < end {
      if let Some(remaining) = &mut self.graph_budget {
        *remaining = remaining.checked_sub(1)?;
      }
      let loop_latch = self.loop_headers().get(&pc).copied();
      if let Some(latch) = loop_latch.filter(|&latch| {
        open.is_none() && latch < end && self.ins(latch).is_some_and(|i| i.0 == 22)
      }) {
        if let Some(stmt) = self.compound_repeat(pc, latch, depth + 1) {
          body.push(stmt);
          pc = latch + 1;
          continue;
        }
        if self.graph_budget.is_some() {
          let repeated = if self.unconditional_back_edge(latch) == Some(pc) {
            let mut inner = self.region(pc, latch, depth + 1, Some(latch + 1))?;
            let scope = self.conditional_scope(&mut inner, pc, latch, latch + 1);
            let has_entry_break = (self.optimization == OptimizationLevel::Roundtrip
              || scope.as_ref().is_some_and(|scope| scope.closes_after_test))
              && self.next_guard_test(pc, latch).is_some_and(|test| {
                self.target(test + 1) == Some(test + 3)
                  && self.ins(test + 2).is_some_and(|ins| ins.0 == 22)
                  && self.target(test + 2) == Some(latch + 1)
              });
            Some(while_loop(inner, scope, has_entry_break))
          } else if latch > pc && matches!(self.ins(latch - 1)?.0, 23..=26) {
            let condition = self.predicate(latch - 1)?;
            let (mut inner, after) =
              self.region_with_end(pc, latch - 1, depth + 1, Some(latch + 1))?;
            if self.optimization == OptimizationLevel::Roundtrip
              && after < latch - 1
              && matches!(inner.last(), Some(Stmt::Return { .. } | Stmt::Break))
            {
              if let Some(repeated) =
                self.loop_after_terminal(&mut inner, 0, pc, after..after, latch, depth)
              {
                body.push(repeated);
                pc = latch + 1;
                continue;
              }
            }
            self.append_dead_block(&mut inner, after, latch - 1, depth + 1, Some(latch + 1));
            let scope = self.conditional_scope(&mut inner, pc, latch - 1, latch + 1);
            let base = retained_repeat_test_base(&condition);
            Some(Stmt::Repeat(inner, condition, scope, base))
          } else {
            None
          };
          if let Some(stmt) = repeated {
            body.push(stmt);
            pc = latch + 1;
            continue;
          }
        }
      }
      if loop_latch.is_some() {
        offsets.insert(pc, body.len());
      }
      let (op, a, b, c, bx) = self.ins(pc)?;
      // Check every register operand before using it as a lexical slot.
      let slots = self.f.signature[3] as usize;
      let r = |x: usize| x < slots;
      let operand = |x: usize| {
        if x < 256 {
          r(x)
        } else {
          x - 256 < self.f.constants.len()
        }
      };
      let valid = match op {
        0 | 18..=20 => r(a) && r(b),
        1 | 5 | 7 => r(a) && bx < self.f.constants.len(),
        2 | 10 | 26 | 35 | 36 => r(a),
        3 | 21 => r(a) && r(b) && (op != 21 || r(c)),
        4 | 8 => r(a) && b < self.f.signature[0] as usize,
        6 | 11 => r(a) && r(b) && operand(c) && (op != 11 || r(a + 1)),
        9 | 12..=17 => r(a) && operand(b) && operand(c),
        23..=25 => operand(b) && operand(c),
        27 => r(a) && r(b),
        28 | 29 => r(a) && (b == 0 || r(a + b - 1)) && (c < 2 || r(a + c - 2)),
        30 | 37 => (b == 1 || r(a)) && (b < 2 || r(a + b - 2)),
        31 | 32 => r(a + 3),
        33 => c > 0 && r(a + 2 + c),
        34 => r(a) && r(a + b),
        22 => true,
        _ => false,
      };
      if !valid {
        return None;
      }
      let statement_start = body.len();
      if assignment_end != (pc, statement_start) {
        assignment_origins.clear();
        table_origins.clear();
      }
      let operand_setup = matches!(op, 0..=21 | 28 | 36 | 37);
      if self.optimization == OptimizationLevel::Roundtrip
        && operand_setup
        && assignment_origins
          .last()
          .is_none_or(|&(index, _)| index != statement_start)
      {
        assignment_origins.push((statement_start, pc));
      }
      if open.is_some() && !(matches!(op, 28..=30 | 34) && b == 0) {
        return None;
      }
      if self.optimization == OptimizationLevel::Roundtrip && op == 3 && a < b {
        if let Some((after, assignment)) = self.scoped_field_assignment(pc, end, a, b) {
          body.extend(assignment);
          pc = after;
          continue;
        }
      }
      if self.optimization == OptimizationLevel::Roundtrip
        && op == 22
        && !loop_exit.is_some_and(|exit| self.target(pc).map(local_target) == Some(exit))
      {
        let arm_target = |target| {
          if threaded_arm_join == Some(target) {
            end
          } else {
            local_target(target)
          }
        };
        if let Some(after) = self.skipped_arm_end(pc, end, arm_target).filter(|&after| {
          (after == end || !self.ins(after).is_some_and(|i| i.0 == 33))
            && !self.cuts_loop(pc, after)
        }) {
          // In a terminal suffix, Lua can thread a constant arm's skip
          // through its enclosing branch join or loop latch.
          let budget = self.graph_budget;
          let frame_start = self
            .prepared_value_base(pc + 1, after)
            .or_else(|| {
              let test = self.next_guard_test(pc + 1, after)?;
              self.branch_value_base(test)
            })
            .and_then(|base| {
              let reference = self.folded_string_anchor(start..pc);
              self.private_frame_start(start, pc, base, reference)
            });
          let split = frame_start.filter(|&at| at > start).and_then(|at| {
            let (outer, split) = self.region_with_end(start, at, depth + 1, loop_exit)?;
            if split != at {
              return None;
            }
            let (taken, finish) = self.region_with_end(at, pc, depth + 1, loop_exit)?;
            (finish == pc && !taken.is_empty()).then_some((at, outer, taken))
          });
          if split.is_none() {
            self.graph_budget = budget;
          }
          let owns_prefix = frame_start == Some(start) || split.is_some();
          let taken_start = split.as_ref().map_or(start, |(at, ..)| *at);
          let literal_prefix = taken_start < pc
            && (owns_prefix
              || (start..pc).all(|at| self.ins(at).is_some_and(|i| matches!(i.0, 0..=21 | 28)))
                && !self.cuts_loop(start, pc));
          let prefix_condition = literal_prefix
            .then(|| self.folded_string_condition(taken_start..pc))
            .flatten();
          let arm = if prefix_condition.is_some() {
            // The alternate arm can have a folded string test of its own.
            self.else_region(pc + 1, after, depth + 1, loop_exit)
          } else {
            self.sequential_regions(pc + 1, after, depth + 1, loop_exit)
          };
          if let Some(arm) = arm.filter(|arm| {
            // A lone loop exit can already belong to a preceding guard
            // whose branches jump directly to the latch and exit.
            !arm.is_empty() && !matches!(arm.as_slice(), [Stmt::Break] if !body.is_empty())
          }) {
            let (test, taken) = if let Some((at, outer, taken)) = split {
              body = outer;
              offsets.retain(|&head, _| head <= at);
              if let Some(index) = offsets.get_mut(&at) {
                *index = body.len();
              }
              (prefix_condition.unwrap_or(Expr::Bool(true)), taken)
            } else if owns_prefix || prefix_condition.is_some() {
              (
                prefix_condition.unwrap_or(Expr::Bool(true)),
                std::mem::take(&mut body),
              )
            } else {
              let condition = self.folded_string_condition(pc + 1..self.f.code.len());
              (condition.unwrap_or(Expr::Bool(true)), Vec::new())
            };
            body.push(Stmt::If(test, taken, arm));
            pc = after;
            continue;
          }
          self.graph_budget = budget;
        }
      }
      let mut values = |first: usize, count: usize| -> Option<Vec<Expr>> {
        if count != 0 {
          return Some(regs(first, count - 1));
        }
        let (last, e) = open.take()?;
        let mut args = regs(first, last.checked_sub(first)?);
        args.push(Expr::Spread(Box::new(e)));
        Some(args)
      };
      let mut next = pc + 1;
      let mut completed_constructor = false;
      let assign = |e| Stmt::Set(vec![Reg(a)], vec![e]);
      let stmt = match op {
        0 => {
          // A copy from below its destination can identify a lexical local.
          // Keep copies into a SETLIST batch available to constructor folding.
          let list_slot = b < a
            && self.f.code[pc + 1..]
              .iter()
              .take(FIELDS_PER_SETLIST)
              .map(|word| fields(*word))
              .find(|&(op, ..)| op != 0)
              .is_some_and(|(op, first, count, ..)| op == 34 && first < a && a <= first + count);
          assign(if list_slot {
            Reg(b)
          } else {
            retain_local_operand(b, a)
          })
        }
        1 => assign(K(bx)),
        2 => {
          next += usize::from(c != 0);
          assign(Expr::Bool(b != 0))
        }
        3 => {
          let count = b.checked_sub(a)? + 1;
          if count > 1
            && self.optimization == OptimizationLevel::Roundtrip
            && self.nil_store_reuses_top_slot(pc, end, b)
          {
            // Lua can merge the local initialization and the nil temporary
            // used by the next store into one LOADNIL range.
            body.push(Stmt::Set(
              regs(a, count - 1),
              vec![Expr::RetainedLiteral(Box::new(Expr::Nil))],
            ));
            assignment_origins.clear();
            assignment_origins.push((body.len(), pc));
            Stmt::Set(vec![Reg(b)], vec![Expr::Nil])
          } else {
            Stmt::Set(regs(a, count), vec![Expr::Nil])
          }
        }
        4 => assign(Expr::Up(b)),
        5 => assign(Expr::Global(bx)),
        6 => {
          // A value read from the call result is stored in a lower local.
          // The return then starts above both locals when it concatenates it.
          let table_is_local = self.optimization == OptimizationLevel::Roundtrip
            && b == a + 1
            && pc > start
            && matches!(self.ins(pc - 1), Some((28, base, _, 2, _)) if base == b)
            && matches!(self.ins(pc + 1), Some((0, dst, src, ..)) if dst == b + 1 && src == a)
            && matches!(self.ins(pc + 2), Some((1, dst, ..)) if dst == b + 2)
            && matches!(self.ins(pc + 3), Some((21, dst, first, last, _))
              if dst == b + 1 && first == b + 1 && last == b + 2)
            && matches!(self.ins(pc + 4), Some((30, base, 2, ..)) if base == b + 1);
          let table = if table_is_local {
            Expr::RetainedLocal(b)
          } else {
            retain_local_operand(b, a)
          };
          assign(field(table, retain_local_operand(c, a)))
        }
        7 => {
          let value = if self.assigned_call_result_before_store(pc) == Some(a)
            || self.retain_call_before_global_store(pc, a, bx)
          {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
          Stmt::Set(vec![Expr::Global(bx)], vec![value])
        }
        8 => {
          let value = if self.assigned_call_result_before_store(pc) == Some(a)
            || self.staged_store_operand(pc, start, a)
          {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
          Stmt::Set(vec![Expr::Up(b)], vec![value])
        }
        9 => {
          let assigned_call = self.assigned_call_result_before_store(pc);
          let before_method = self.optimization == OptimizationLevel::Roundtrip
            && pc
              .checked_sub(1)
              .and_then(|prev| self.ins(prev))
              .is_some_and(|(op, dest, _, _, _)| op == 6 && dest == a)
            && matches!(self.ins(pc + 1), Some((11, base, receiver, _, _)) if base == a + 1 && receiver < a);
          // The guard's branch still allocates above the field receiver.
          let before_guard = self.optimization == OptimizationLevel::Roundtrip
            && b >= 256
            && c == a + 1
            && pc >= 3
            && matches!(self.ins(pc - 3), Some((28, base, _, 2, _)) if base == a)
            && matches!(self.ins(pc - 2), Some((4 | 5, base, ..)) if base == c)
            && matches!(self.ins(pc - 1), Some((28, base, 1, 2, _)) if base == c)
            && matches!(self.ins(pc + 1), Some((23..=26, ..)))
            && matches!(self.ins(pc + 2), Some((22, ..)))
            && self.branch_value_base(pc + 1) == Some(a + 1);
          let receiver = if before_method
            || before_guard
            || assigned_call == Some(a)
            || self.retains_assigned_field_receiver(pc, a, c)
            || self.retains_constructor_receiver(&body, a, pc, end)
          {
            Expr::RetainedLocal(a)
          } else {
            Reg(a)
          };
          let key = if assigned_call == Some(b) || self.retains_key_before_next_store(pc, a, b, c) {
            Expr::RetainedLocal(b)
          } else {
            retain_local_operand(b, a)
          };
          // The first declaration after a close can reuse that slot. Keep
          // the declaration if the following guard still allocates above it.
          let table_after_close = self.optimization == OptimizationLevel::Roundtrip
            && a < c
            && c < 256
            && b >= 256
            && pc >= 2
            && matches!(self.ins(pc - 2), Some((35, closed, ..)) if closed == c)
            && matches!(self.ins(pc - 1), Some((10, dst, 0, 0, _)) if dst == c)
            && matches!(self.ins(pc + 1), Some((23..=26, ..)))
            && matches!(self.ins(pc + 2), Some((22, ..)))
            && self.branch_value_base(pc + 1) == Some(c + 1);
          let value = if table_after_close
            || assigned_call == Some(c)
            || self.staged_store_operand(pc, start, c)
            || self.retain_call_before_direct_field_store(pc, a, b, c)
            || self.retain_field_read_before_next_store(pc, a, c)
            || pc.checked_sub(1).is_some_and(|arithmetic| {
              matches!(
                self.field_arithmetic(arithmetic, start, end),
                Some(FieldArithmetic::ResultLocal)
              )
            }) {
            Expr::RetainedLocal(c)
          } else {
            retain_local_operand(c, a)
          };
          Stmt::Set(vec![field(receiver, key)], vec![value])
        }
        10 => {
          // Lua encodes the literal's record count as a floating-byte hash
          // capacity in NEWTABLE's C operand.
          let remaining_records = match c >> 3 {
            0 => c as u64,
            exponent => (1u64 << (exponent - 1)).saturating_mul((8 + (c & 7)) as u64),
          };
          let follows_nil_operands = self.optimization == OptimizationLevel::Roundtrip
            && matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Expr::Nil]));
          if follows_nil_operands || self.all_captures & !Registers::below(a) != Registers::EMPTY {
            table_origins.insert(a, (statement_start, pc));
          }
          assign(Expr::Table {
            base: a,
            fields: Vec::new(),
            remaining_records,
          })
        }
        11 => {
          let budget = self.graph_budget;
          if let Some((after, call)) = self.method_before_capture(pc, end, depth, &mut body) {
            body.push(call);
            pc = after;
            continue;
          }
          self.graph_budget = budget;
          // Lua releases a temporary receiver before reserving the call
          // slots. A receiver below the call base retains its local slot.
          let receiver = retain_local_operand(b, a);
          body.push(Stmt::Set(vec![Reg(a + 1)], vec![receiver]));
          assign(field(Reg(a + 1), rk(c)))
        }
        12..=17 => {
          let layout = self.field_arithmetic(pc, start, end);
          // A numeric literal that fits in RK would be encoded directly as
          // an arithmetic operand. LOADK into the result slot followed by
          // a self-read preserves a separate initializer and assignment.
          let initializes_result = self.optimization == OptimizationLevel::Roundtrip
            && pc > start
            && ((b == a && c >= 256) || (c == a && b >= 256))
            && matches!(self.ins(pc - 1), Some((1, dst, _, _, constant))
              if dst == a && constant < 256
                && matches!(self.f.constants.get(constant), Some(Constant::Number(_))))
            && !self.enters_span_after_start(pc - 1, pc);
          // A computation in a higher temporary can assign back to a local
          // before a second expression reads it into a lower destination.
          let reassigned = match self.ins(pc.saturating_sub(1)) {
            Some((12..=17, local, temporary, constant, _))
              if self.optimization == OptimizationLevel::Roundtrip
                && pc >= start + 2
                && local > a
                && temporary > local
                && temporary < 256
                && constant >= 256
                && matches!(self.ins(pc - 2), Some((12..=17, dst, left, right, _))
                  if dst == temporary && (left == local || right == local)) =>
            {
              Some(local)
            }
            _ => None,
          };
          let operand = |slot| {
            if ((initializes_result || matches!(layout, Some(FieldArithmetic::ResultLocal)))
              && slot == a)
              || reassigned == Some(slot)
            {
              Expr::RetainedLocal(slot)
            } else {
              retain_local_operand(slot, a)
            }
          };
          assign(Expr::Binary(
            ["+", "-", "*", "/", "%", "^"][op - 12],
            Box::new(operand(b)),
            Box::new(operand(c)),
            matches!(layout, Some(FieldArithmetic::Temporaries)).then_some(a),
          ))
        }
        18..=20 => {
          let mut operator = [UnaryOp::Minus, UnaryOp::Not, UnaryOp::Length][op - 18];
          if operator == UnaryOp::Not && self.optimization == OptimizationLevel::Roundtrip {
            operator = UnaryOp::MaterializedNot;
          }
          assign(Expr::Unary(operator, Box::new(retain_local_operand(b, a))))
        }
        21 if c > b => {
          let mut e = Reg(c);
          for i in (b..c).rev() {
            e = binary("..", Reg(i), e)
          }
          assign(e)
        }
        22 if loop_exit.is_some_and(|exit| self.target(pc).map(local_target) == Some(exit)) => {
          Stmt::Break
        }
        22 => {
          let iter = local_target(self.target(pc)?);
          if iter == end {
            break;
          }
          if self.graph_budget.is_some() && pc < iter && iter < end && self.ins(iter)?.0 != 33 {
            pc = iter;
            continue;
          }
          if iter <= pc || iter + 2 > end {
            return None;
          }
          let (op, base, _, count, _) = self.ins(iter)?;
          if op != 33
            || count == 0
            || base + 2 + count >= slots
            || self.ins(iter + 1)?.0 != 22
            || self.target(iter + 1)? != pc + 1
          {
            return None;
          }
          let bindings = range(base + 3, base + 3 + count);
          let (loop_body, captures) = self.for_body(pc + 1, iter, iter + 2, bindings, depth + 1)?;
          next = iter + 2;
          Stmt::Each(base + 3, count, regs(base, 3), loop_body, captures)
        }
        23..=27 => {
          if pc + 1 >= end || self.ins(pc + 1)?.0 != 22 {
            return None;
          }
          let roundtrip = self.optimization == OptimizationLevel::Roundtrip;
          let mut emit_operand_value = |body: &mut Vec<Stmt>, first, join, value| {
            if roundtrip && matches!(&value, Stmt::Set(..)) {
              // A materialized result can belong to the same operand
              // frame as the statements before and after its test.
              assignment_origins.push((body.len(), first));
              assignment_end = (join, body.len() + 1);
            }
            body.push(value);
          };
          if let Some((join, value)) = self.literal_boolean_value(pc, pc, end, None) {
            emit_operand_value(&mut body, pc, join, value);
            pc = join;
            continue;
          }
          if self.graph_budget.is_some() && op != 27 {
            if let Some((join, chain)) = self.elseif_chain(pc, end, depth, loop_exit) {
              body.push(chain);
              pc = join;
              continue;
            }
          }
          if let Some((join, value)) = self.logical_value(pc, end, depth) {
            emit_operand_value(&mut body, pc, join, value);
            pc = join;
            continue;
          }
          // At a while head the first break guard synthesized by the
          // lifter will become the loop condition. Preserve its boundary
          // with a later break in the body.
          let probing_while_head = self
            .loop_headers()
            .get(&start)
            .is_some_and(|&latch| self.unconditional_back_edge(latch) == Some(start))
            && body
              .iter()
              .all(|stmt| matches!(stmt, Stmt::Set(..) | Stmt::Call { .. }));
          if let Some(exit) = loop_exit.filter(|_| op != 27 && !probing_while_head) {
            let budget = self.graph_budget;
            if let Some((after, test)) = self.compound_break(pc, end, exit, depth, local_target) {
              body.push(Stmt::If(test, vec![Stmt::Break], vec![]));
              pc = after;
              continue;
            }
            self.graph_budget = budget;
          }
          let first_test = pc;
          let compound = if op == 27 {
            None
          } else {
            self.compound_guard(pc, end, depth, local_target, loop_exit)
          };
          let single_test = compound.is_none();
          let mut cond = if let Some((last, cond)) = compound {
            pc = last;
            cond
          } else {
            self.predicate(pc)?
          };
          let dest = local_target(self.target(pc + 1)?);
          if dest > end {
            if op != 27 && Some(dest) == loop_exit {
              if let Some((after, yes)) =
                self.terminal_else_break(pc + 2, end, dest, depth + 1, local_target)
              {
                if single_test {
                  cond = self.branch_predicate(pc)?;
                }
                body.push(Stmt::If(cond, yes, vec![Stmt::Break]));
                pc = after;
                continue;
              }
              if let Some(yes) =
                self.terminal_shared_break(pc + 2, end, dest, depth + 1, local_target)
              {
                if single_test {
                  cond = self.branch_predicate(pc)?;
                }
                body.push(Stmt::If(cond, yes, vec![]));
                body.push(Stmt::Break);
                pc = end;
                continue;
              }
              body.push(Stmt::If(negate(cond), vec![Stmt::Break], vec![]));
              pc += 2;
              continue;
            }
            return None;
          }
          if dest <= pc && op != 27 {
            let mut repeated = body.split_off(*offsets.get(&dest)?);
            offsets.retain(|&offset, _| offset < dest);
            if has_free_break(&repeated) {
              return None;
            }
            let scope = self.conditional_scope(&mut repeated, dest, pc, pc + 2);
            let base = retained_repeat_test_base(&cond);
            body.push(Stmt::Repeat(repeated, cond, scope, base));
            pc += 2;
            continue;
          }
          if dest < pc + 2 {
            return None;
          }
          // The source of a returned TESTSET value occupies its own local
          // slot below the result. Keep the operand there when folding the
          // short-circuit copy and fallback into a single expression.
          let tested = if let Some(source) = self.retained_testset_source(pc, dest) {
            let local = Expr::RetainedLocal(source);
            cond = if c != 0 {
              negate(local.clone())
            } else {
              local.clone()
            };
            local
          } else {
            Reg(b)
          };
          // A truthy literal after an equality test can be interned by the
          // compiler even though both edges reach the same instruction.
          if self.optimization == OptimizationLevel::Roundtrip
            && op == 23
            && a == 1
            && single_test
            && b.max(c) >= 256
            && self.target(pc + 1) == Some(pc + 2)
          {
            let index = b.max(c) - 256;
            let references = self.first_constant_references();
            let unused = index + 1;
            if references.get(index) == Some(&pc)
              && references.get(unused) == Some(&usize::MAX)
              && matches!(self.f.constants.get(unused), Some(Constant::String(_)))
            {
              body.push(Stmt::If(
                binary("or", negate(cond), Expr::K(unused)),
                vec![],
                vec![],
              ));
              pc += 2;
              continue;
            }
          }
          if op == 27 && dest == pc + 2 {
            // Both edges rejoin here. TESTSET copies the selected operand
            // only on its jump edge, and otherwise keeps the destination.
            let operator = if c != 0 { "or" } else { "and" };
            body.push(assign(binary(operator, Reg(b), Reg(a))));
            pc = dest;
            continue;
          }
          if op != 27 {
            if let Some(value) = self.guarded_update(first_test, pc, dest, depth, &cond) {
              body.push(value);
              pc = dest;
              continue;
            }
            if let Some((join, value)) = self.boolean_value(first_test, pc + 2, dest, end, &cond) {
              emit_operand_value(&mut body, first_test, join, value);
              pc = join;
              continue;
            }
            if let Some((join, value)) = self.guarded_value(pc, dest, end, depth, loop_exit, &cond)
            {
              body.extend(value);
              pc = join;
              continue;
            }
          }
          if op != 27 && single_test {
            cond = self.branch_predicate(pc)?;
            let budget = self.graph_budget;
            if self
              .inline_guard_before_capture(pc, start, depth, &mut body, &mut cond)
              .is_none()
            {
              self.graph_budget = budget;
            }
          }
          if self.graph_budget.is_some() {
            // A then-arm can return before its jump over the else-arm, so
            // finding joins through reachable paths alone can miss that split.
            if self.optimization == OptimizationLevel::Roundtrip
              && op != 27
              && dest > pc + 2
              && matches!(self.ins(dest - 1), Some((22, ..)))
              && !matches!(
                self.ins(dest - 2),
                Some((23..=27 | 33, ..) | (34, _, _, 0, _))
              )
            {
              if let Some(exit) = self.target(dest - 1).map(local_target).filter(|&exit| {
                exit >= dest && exit <= end && Some(exit) != loop_exit && !self.cuts_loop(pc, exit)
              }) {
                let budget = self.graph_budget;
                if let Some((yes, no)) = self.else_arms(pc + 2, dest, exit, depth + 1, loop_exit) {
                  self.push_statement(&mut body, Stmt::If(cond, yes, no), exit, end);
                  pc = exit;
                  continue;
                }
                self.graph_budget = budget;
              }
            }
            if let Some(join) = self
              .forward_join(pc + 2, dest, end, loop_exit, local_target)
              .filter(|&join| !self.cuts_loop(pc, join))
            {
              let yes = self.region(pc + 2, join, depth + 1, loop_exit)?;
              let mut no = self.region(dest, join, depth + 1, loop_exit)?;
              if op == 27 {
                no.insert(0, assign(tested));
              }
              self.push_statement(&mut body, Stmt::If(cond, yes, no), join, end);
              pc = join;
              continue;
            }
          }
          if op == 27 {
            body.push(Stmt::If(
              cond,
              self.region(pc + 2, dest, depth + 1, loop_exit)?,
              vec![assign(tested)],
            ));
            pc = dest;
            continue;
          }
          let jump = if dest > pc + 2 && self.ins(dest - 1)?.0 == 22 {
            Some(local_target(self.target(dest - 1)?))
          } else {
            None
          };
          next = dest;
          match jump {
            Some(head) if head <= pc => {
              let setup = body.split_off(*offsets.get(&head)?);
              offsets.retain(|&offset, _| offset < head);
              if has_free_break(&setup) {
                return None;
              }
              let mut inner = self.region(pc + 2, dest - 1, depth + 1, Some(dest))?;
              let scope = self.conditional_scope(&mut inner, head, dest - 1, dest);
              Stmt::While(setup, cond, inner, scope)
            }
            Some(exit) if exit == dest && Some(exit) != loop_exit => {
              // An explicit empty else can leave a jump to the next instruction.
              let budget = self.graph_budget;
              if let Some((yes, no)) = self.else_arms(pc + 2, dest, exit, depth + 1, loop_exit) {
                Stmt::If(cond, yes, no)
              } else {
                // Nested edges can still need the final jump to identify their join.
                self.graph_budget = budget;
                Stmt::If(
                  cond,
                  self.region(pc + 2, dest, depth + 1, loop_exit)?,
                  Vec::new(),
                )
              }
            }
            Some(exit) if exit > dest && exit <= end && Some(exit) != loop_exit => {
              next = exit;
              let (yes, no) = self.else_arms(pc + 2, dest, exit, depth + 1, loop_exit)?;
              Stmt::If(cond, yes, no)
            }
            _ => Stmt::If(
              cond,
              self.region(pc + 2, dest, depth + 1, loop_exit)?,
              Vec::new(),
            ),
          }
        }
        28 | 29 => {
          let mut call = Expr::Call(Box::new(Reg(a)), values(a + 1, b)?, a);
          let frame = range(a, a + b);
          if self.optimization == OptimizationLevel::Roundtrip
            && op == 28
            && c > 2
            && b > 1
            && frame & self.all_captures != Registers::EMPTY
            && self.live_at(next) & frame & !range(a, a + c - 1) == Registers::EMPTY
          {
            if let (Some(first), Some(index)) = (pc.checked_sub(b), body.len().checked_sub(b)) {
              // Preserve the call frame before a following branch captures
              // its results or reuses one of its argument slots.
              let setup = &body[index..];
              let staged = setup.iter().zip(a..a + b).all(|(stmt, slot)| {
                matches!(stmt, Stmt::Set(to, from)
                  if matches!((to.as_slice(), from.as_slice()), ([Reg(dst)], [_]) if *dst == slot))
              });
              if staged
                && assignment_origins
                  .binary_search_by_key(&index, |&(at, _)| at)
                  .is_ok_and(|origin| assignment_origins[origin].1 == first)
                && frame & self.captured_at(first) == Registers::EMPTY
                && !self.has_external_entry(first, next)
              {
                if let Some((value, written)) = self.inline_operand(first, pc, call.clone(), depth)
                {
                  if written == frame {
                    call = value;
                    body.truncate(index);
                    offsets.retain(|&head, _| head <= first);
                    table_origins.retain(|_, (at, _)| *at < index);
                    assignment_origins.retain(|&(at, _)| at <= index);
                  }
                }
              }
            }
          }
          if op == 29 {
            if self.ins(next).is_some_and(|i| i.0 == 30 && i.2 == 0) && next < end {
              next += 1
            }
            Stmt::Return {
              base: Some(a),
              values: vec![Expr::Spread(Box::new(call))],
            }
          } else if c == 0 {
            open = Some((a, call));
            assignment_end = (next, body.len());
            pc = next;
            continue;
          } else if c == 1 {
            Stmt::Call {
              base: a,
              expression: call,
            }
          } else {
            Stmt::Set(regs(a, c - 1), vec![call])
          }
        }
        30 => {
          // Keep an assignment that used higher operands before writing a
          // local. An inline return would release that local's slot.
          let updated_local = self.optimization == OptimizationLevel::Roundtrip
            && b == 2
            && pc
              .checked_sub(1)
              .is_some_and(|prev| self.write_inputs_above(prev, a) != Registers::EMPTY);
          let entry_local = b == 2
            && entry_local_slots(self.f, self.optimization).contains(a)
            && match body.last() {
              Some(Stmt::Set(to, from)) => {
                matches!((to.as_slice(), from.as_slice()),
                ([Reg(dst)], [Reg(src)]) if *dst == a && *src > a)
                  || matches!(to.as_slice(), [Expr::Field(table, _)] if matches!(table.as_ref(), Reg(receiver) if *receiver == a))
              }
              _ => false,
            };
          Stmt::Return {
            base: Some(a),
            values: if updated_local || entry_local {
              vec![Expr::RetainedLocal(a)]
            } else {
              values(a, b)?
            },
          }
        }
        32 => {
          let latch = self.target(pc)?;
          let (op, reg, _, _, _) = self.ins(latch)?;
          if latch <= pc || latch >= end || op != 31 || reg != a || self.target(latch)? != pc + 1 {
            return None;
          }
          next = latch + 1;
          let (loop_body, captures) =
            self.for_body(pc + 1, latch, latch + 1, slot(a + 3), depth + 1)?;
          Stmt::For(a + 3, regs(a, 3), loop_body, captures)
        }
        34 => {
          let block = if c == 0 {
            next += 1;
            *self.f.code.get(pc + 1)? as usize
          } else {
            c
          };
          let list = Stmt::List(
            a,
            block.checked_sub(1)?.checked_mul(FIELDS_PER_SETLIST)?,
            if b == 0 {
              values(a + 1, 0)?
            } else {
              regs(a + 1, b)
            },
          );
          // A sibling scope can capture these registers without exposing
          // their contents while this constructor is being evaluated.
          // Finish the frame before the enclosing scope combines its captures.
          let candidate = table_origins.get(&a).and_then(|&(index, first)| {
            if next > end || b > FIELDS_PER_SETLIST || body.get(index)?.table_destination()? != a {
              return None;
            }
            let constructor = crate::simplify::constructor_frame(
              a,
              &body[index..],
              Some(&list),
              self.live_at(next),
              self.captured_at(first) | self.captured_at(pc),
              &self.f.constants,
            )?;
            (!self.has_external_entry(first, next)).then_some((index, first, constructor))
          });
          candidate.map_or(list, |(index, first, constructor)| {
            completed_constructor = true;
            body.truncate(index);
            offsets.retain(|&head, _| head <= first);
            table_origins.retain(|_, (at, _)| *at <= index);
            assignment_origins.retain(|&(at, _)| at <= index);
            constructor
          })
        }
        35 => {
          let closes = self.all_captures & !Registers::below(a);
          // Keep a branch-local constructor's explicit close at the join.
          // Its register may have held temporaries before the table existed.
          let ends_lexical_arm = self.optimization == OptimizationLevel::Roundtrip
            && next == end
            && closes == slot(a)
            && match self.ins(next) {
              Some((30, _, 1, _, _))
                if next + 1 == self.f.code.len()
                  && body.first().and_then(Stmt::local_initializer) == Some(slot(a)) =>
              {
                true
              }
              Some((30, ..)) => {
                self.dead_from(vec![(next, closes)])
                  && body.iter().any(|stmt| stmt.table_destination() == Some(a))
              }
              _ => false,
            };
          if closes == Registers::EMPTY
            || (self.ins(next).is_some_and(|i| i.0 == 30) && !ends_lexical_arm)
          {
            pc = next;
            continue;
          }
          Stmt::Close {
            slots: closes,
            pc,
            base: a,
            live_after: self.live_at(next),
            kind: CloseKind::Scope(Registers::EMPTY),
          }
        }
        36 => {
          let child = self.f.children.get(bx)?;
          let mut up = Vec::new();
          for _ in 0..child.signature[0] {
            let (op, _, index, _, _) = self.ins(next)?;
            up.push(match op {
              0 if r(index) => Capture::Local(index),
              4 if index < self.f.signature[0] as usize => Capture::Up(index),
              _ => return None,
            });
            next += 1;
          }
          assign(Expr::Closure {
            base: a,
            prototype: bx,
            captures: up,
            recursive_declaration: false,
          })
        }
        37 if b == 0 => {
          open = Some((a, Expr::Varargs));
          assignment_end = (next, body.len());
          pc = next;
          continue;
        }
        37 if b == 1 => {
          pc = next;
          continue;
        }
        37 => Stmt::Set(regs(a, b - 1), vec![Expr::Varargs]),
        _ => return None,
      };
      if next > end {
        return None;
      }
      let mut stmt = if self.optimization == OptimizationLevel::Roundtrip {
        let single_literal = op == 1 || op == 2 && c == 0 || op == 3 && a == b;
        if single_literal && self.releases_literal_slot(pc, end, a) {
          Stmt::Locals(slot(a), vec![stmt], LocalScopeEnd::BeforeReuse)
        } else if (single_literal
          && (self.guard_reserves_literal_slot(pc, end, a)
            || self.condition_reserves_slot(pc, end, a)
            || self.lower_guard_reserves_slot(pc, end, a)
            || self.calls_reserve_literal_slot(pc, end, a)
            || self.literal_after_call_copy(pc, a)
            || self.arithmetic_reassigns_below_literal(pc, end, a)))
          || (op == 3
            && ((a < b
              && (self.call_reassigns_nil_group(pc, end, a, b)
                || self.field_store_reuses_slot_above_nil_group(pc, end, a, b)))
              || self.closures_reserve_nil_group(pc, end, a, b)))
        {
          let Stmt::Set(to, mut values) = stmt else {
            unreachable!();
          };
          Stmt::Set(
            to,
            vec![Expr::RetainedLiteral(Box::new(values.pop().unwrap()))],
          )
        } else {
          stmt
        }
      } else {
        stmt
      };
      if self.optimization == OptimizationLevel::Roundtrip && matches!(op, 7..=9) {
        if self
          .retain_discarded_assignment_values(pc, end, &mut body, &mut stmt)
          .is_some()
        {
          assignment_origins.clear();
          table_origins.retain(|_, (at, _)| *at < body.len());
        }
      }
      let returns = matches!(stmt, Stmt::Return { .. });
      let terminates = returns || matches!(stmt, Stmt::Break);
      let raw_setup = (operand_setup || completed_constructor) && matches!(stmt, Stmt::Set(..));
      let raw_assignment = self.optimization == OptimizationLevel::Roundtrip && raw_setup;
      self.push_statement(&mut body, stmt, next, end);
      if raw_assignment
        && matches!(op, 0 | 7..=9)
        && matches!(body.last(), Some(Stmt::Set(_, values)) if matches!(values.as_slice(), [Reg(_)]))
      {
        let (following, reads, constant_stores) = self.assignment_successor(next, end);
        let eligible = |base: &usize| reads & !Registers::below(*base) == Registers::EMPTY;
        let reused = (following < end)
          .then(|| {
            // The next assignment can prepare a field operand in the
            // same frame even when no stores separate the assignments.
            self
              .assignment_reuse_base(following, end, false)
              .or_else(|| self.prepared_assignment_base(following, end))
              .or_else(|| self.guarded_assignment_reuse_base(following, end))
          })
          .flatten()
          .filter(eligible);
        let ordered_stores = || {
          // Without a following allocation, register-valued stores may
          // still be consuming earlier results of this same assignment.
          constant_stores
            .then(|| self.terminal_assignment_base(pc, following, end))
            .flatten()
            .or_else(|| {
              if following >= end {
                return None;
              }
              self
                .assignment_reuse_base(following, end, true)
                .or_else(|| self.prepared_assignment_base(following, end))
                .or_else(|| match self.ins(following)? {
                  (36, base, ..) => Some(base),
                  _ => None,
                })
            })
            .filter(eligible)
        };
        if let Some(base) = reused.or_else(ordered_stores) {
          if let Some((start, stores)) =
            reused.and_then(|base| crate::simplify::retained_staged_stores(&body, base))
          {
            if let Ok(origin) = assignment_origins.binary_search_by_key(&start, |&(index, _)| index)
            {
              if !self.has_external_entry(assignment_origins[origin].1, next) {
                for stmt in &mut body[stores..] {
                  let Stmt::Set(_, values) = stmt else {
                    unreachable!();
                  };
                  if let [Reg(source)] = values.as_mut_slice() {
                    values[0] = Expr::RetainedLocal(*source);
                  }
                }
              }
            }
          }
          let at_entry = assignment_origins.first() == Some(&(0, 0))
            && base >= self.f.signature[1] as usize + usize::from(self.f.signature[2] & 4 != 0);
          if let Some((start, assignment)) = crate::simplify::parallel_assignment(
            &body,
            base,
            at_entry,
            || (self.live_at(next), self.captured_at(pc)),
            &self.f.constants,
          ) {
            if let Ok(origin) = assignment_origins.binary_search_by_key(&start, |&(index, _)| index)
            {
              let first = assignment_origins[origin].1;
              // A key can already be interned by a test in an enclosing
              // branch, outside the statements lifted for this arm.
              if !self.has_external_entry(first, next)
                && match &assignment {
                  Stmt::Set(targets, values) => {
                    let references = self.first_constant_references();
                    (reused.is_some() || self.reversed_assignment_names(first, next))
                      && crate::simplify::assignment_constants_in_order(
                        &body[..start],
                        targets,
                        values,
                        &self.f.constants,
                        |index| references.get(index).is_some_and(|&pc| pc < first),
                      )
                  }
                  Stmt::Locals(..) => reused.is_some(),
                  _ => unreachable!(),
                }
              {
                // These LOADNIL writes supplied assignment operands.
                // Their slots do not reserve locals in sibling regions.
                self
                  .assignment_nils
                  .extend((first..next).filter(|&at| self.f.code[at] & 63 == 3));
                body.truncate(start);
                body.push(assignment);
                table_origins.retain(|_, (at, _)| *at < start);
                if first == 0 {
                  self.entry_assignment_base = Some(base);
                }
                assignment_origins.clear();
              }
            }
          }
        }
      }
      if !raw_assignment {
        assignment_origins.clear();
      }
      if !raw_setup && op != 34 {
        table_origins.clear();
      }
      assignment_end = (next, body.len());
      pc = next;
      if returns && self.optimization == OptimizationLevel::Roundtrip {
        let terminal_end = pc;
        let mut recovered = false;
        while !offsets.is_empty() {
          // An outer loop may share the inner loop's entry. Try each
          // latch within this region until its condition fits the frame.
          // When a while encloses a repeat with the same entry, first
          // recover the until test so its locals can leave scope there.
          let conditional = |latch: usize| {
            latch > 0
              && self
                .ins(latch - 1)
                .is_some_and(|ins| matches!(ins.0, 23..=26))
          };
          let (tests, jumps): (Vec<_>, Vec<_>) = (pc..end)
            .rev()
            .filter(|&latch| self.ins(latch).is_some_and(|ins| ins.0 == 22))
            .partition(|&latch| conditional(latch));
          let repeated = tests.into_iter().chain(jumps).find_map(|latch| {
            let head = self.target(latch)?;
            let &index = offsets.get(&head)?;
            let repeated =
              self.loop_after_terminal(&mut body, index, head, terminal_end..pc, latch, depth)?;
            Some((head, latch + 1, repeated))
          });
          let Some((head, exit, repeated)) = repeated else {
            break;
          };
          body.push(repeated);
          offsets.retain(|&offset, _| offset <= head);
          recovered = true;
          let can_exit = self.has_edge(head..terminal_end, exit..self.f.code.len());
          pc = exit;
          if can_exit {
            break;
          }
        }
        if recovered {
          continue;
        }
      }
      if terminates {
        // The region has a single entry. Other branches entering later
        // instructions are lifted separately by the enclosing region.
        break;
      }
    }
    open.is_none().then_some((body, pc))
  }
}

pub(crate) fn global_name(f: &Function, k: usize) -> Option<&str> {
  let Constant::String(s) = f.constants.get(k)? else {
    return None;
  };
  crate::source::identifier(s)
}

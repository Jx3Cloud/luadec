//! Render structured IR in lexical scopes. A prototype with unstructured
//! edges shares upvalue cells with its surrounding lexical functions.
mod continuation;
mod fallback;
mod guard;
mod lifetime;
mod operand;

use crate::bytecode::fields;
use crate::func::{Chunk, Constant, Function, Layout};
use crate::ir::{binary, global_name, invert_guard, negate, Capture, Expr, Node, Stmt, UnaryOp};
use crate::registers::{range, slot, Registers};
use crate::source::{identifier, lua_literal, prototype, OptimizationLevel, TextEncoding};
use anyhow::{Context, Result};
use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;
use std::io::Write;

struct Render<'a> {
  layout: Layout,
  encoding: TextEncoding,
  out: String,
  helpers: bool,
  env: bool,
  setlist: bool,
  legacy_args: bool,
  choices: Option<RenderChoices<'a>>,
  scoped_initializers: Vec<*const Stmt>,
}

struct RenderChoices<'a> {
  selected: &'a [RenderSite],
  sites: Vec<RenderChoice>,
}

// The statement stays in the same lifted tree for all trials. Changing an
// enclosing layout can change which other choices the renderer encounters.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) struct RenderSite(*const Stmt, LayoutChoice);

#[derive(Clone, Copy, PartialEq, Eq)]
enum LayoutChoice {
  ArithmeticPrefix(usize),
  BooleanCallArgument,
  BooleanReturn,
  BranchLocals,
  EntryReturnLocals,
  FalseFallback(usize),
  FieldResult(usize),
  GuardedAssignment,
  StageGuardNegation(usize),
  LogicalAssignmentSplit(usize),
  LogicalValueBranches(usize, bool),
  LoopHeaderGuard,
  MaterializeFallback(usize),
  Receiver,
  ReturnLocal,
  ReturnedArray,
  ReturningLoop,
  SignedZeroLiteral,
  RetainGuardOperand(usize, usize, bool, usize),
  ContinueGuard(bool, usize),
  ContinueGuardThroughLoop(bool, usize),
  DeferLocals,
  GuardFallback(usize, usize),
  InitializeGuardResult(bool, usize),
  IterationLocals,
  NestedDeclarationOrder,
  RebindBranchLocal(usize),
  RetainOperand(usize),
  RetainStoredOperand(usize),
  RetainTableStore,
  ReuseLocals,
  SequentialCallInitializers,
  SharedContinuation(bool),
  SharedContinuationGuard,
  SharedGuard,
  SharedGuardSwapped,
  SharedLoopBreak,
  SharedReturn,
  SharedTerminalElse,
  ShortcutAssignment,
  ShortcutReturn,
  StagedArithmetic,
  StageArithmeticLocal,
  StoreGuardField(usize, usize, bool, usize),
  ShortenScope(usize),
  TerminalBreakElse,
}

enum RenderedGuard {
  Guard,
  GuardAndLoop,
}

struct Materialization<'a> {
  slot: usize,
  initializer: &'a Expr,
  result: Expr,
  local: bool,
}

pub(crate) struct RenderChoice {
  pub site: RenderSite,
  pub prototype: String,
}
#[derive(Clone)]
struct Scope {
  regs: Vec<String>,
  cells: HashMap<usize, String>,
  up: Vec<Binding>,
  locals: Registers,
  consecutive_closes: bool,
  signed_zero_literal: bool,
}
#[derive(Clone)]
enum Binding {
  Value(String),
  Cell(String),
}
impl Binding {
  fn name(&self) -> &str {
    match self {
      Self::Value(name) | Self::Cell(name) => name,
    }
  }
  fn read(&self) -> String {
    match self {
      Self::Value(value) => value.clone(),
      Self::Cell(cell) => format!("{cell}[1]"),
    }
  }
}
impl Scope {
  fn register(&self, r: usize) -> Result<Binding> {
    if let Some(cell) = self.cells.get(&r) {
      Ok(Binding::Cell(cell.clone()))
    } else {
      Ok(Binding::Value(
        self.regs.get(r).context("invalid IR register")?.clone(),
      ))
    }
  }

  fn iterator_bindings(
    &self,
    n: &Node,
    slots: std::ops::Range<usize>,
    iter: &[Expr],
    body: &[Stmt],
  ) -> Result<(String, Scope)> {
    let mut names = self
      .regs
      .get(slots.clone())
      .context("invalid iterator registers")?
      .to_vec();
    let mut inner = self.clone();
    inner.locals |= range(slots.start, slots.end);
    if n.f.locals.is_empty() {
      let mut taken = reserved_names(n);
      taken.extend(self.regs.iter().chain(self.cells.values()).cloned());
      taken.extend(self.up.iter().map(|u| u.name().to_owned()));
      let discard = !taken.contains("_");
      let used = body
        .iter()
        .fold(Registers::EMPTY, |r, stmt| r | stmt.free_registers());
      let roles = iterator_roles(n, iter);
      for (i, (slot, name)) in slots.zip(&mut names).enumerate() {
        if discard && !used.contains(slot) && !self.cells.contains_key(&slot) {
          // Only the loop header discards this value. A nested local can
          // reuse the same register and still needs its own binding.
          *name = "_".into();
          inner.locals &= !crate::registers::slot(slot);
        } else if let Some(role) = roles.get(i) {
          *name = allocate((*role).to_owned(), &mut taken);
          inner.regs[slot] = name.clone();
        }
      }
    }
    Ok((names.join(", "), inner))
  }
}

fn loop_scopes(mut body: &[Stmt], outer: Registers) -> Vec<(Registers, &[Stmt])> {
  let mut scopes = Vec::new();
  let mut locals = Registers::EMPTY;
  while let Some((Stmt::Locals(slots, inner, end), prefix)) = body.split_last() {
    if *slots & outer != Registers::EMPTY || *end == crate::ir::LocalScopeEnd::BeforeReuse {
      break;
    }
    scopes.push((locals, prefix));
    locals = *slots;
    body = inner;
  }
  scopes.push((locals, body));
  scopes
}

/// Find the registers whose first use in a block is an unconditional local
/// initializer. A parallel initializer must introduce all its targets.
fn first_initializers(
  body: &[Stmt],
  slots: Registers,
) -> impl Iterator<Item = (*const Stmt, Registers)> + '_ {
  body
    .iter()
    .scan(slots, |unseen, stmt| {
      let initialized = stmt
        .local_initializer()
        .filter(|targets| *targets & !*unseen == Registers::EMPTY);
      *unseen &= !stmt.free_registers();
      Some(initialized.map(|slots| (std::ptr::from_ref(stmt), slots)))
    })
    .flatten()
}

fn reused_locals(
  stmt: &Stmt,
  following: &[Stmt],
  needed: Registers,
) -> Option<(Registers, Vec<*const Stmt>)> {
  if needed == Registers::EMPTY {
    return None;
  }
  if let Stmt::Locals(_, body, _) = stmt {
    // Closing a captured scope can also release uncaptured locals.
    // A later independent initializer can give their slots new bindings.
    let rebound = first_initializers(following, needed)
      .fold(Registers::EMPTY, |slots, (_, binding)| slots | binding);
    return lifetime::scope_rebindings(body, rebound);
  }
  let reads = |values: &[Expr]| {
    values
      .iter()
      .fold(Registers::EMPTY, |slots, value| slots | value.reads())
  };
  let (blocks, header) = match stmt {
    Stmt::If(..) | Stmt::ElseIf(..) => {
      let (arms, tail) = branch_arms(stmt);
      let header = arms
        .iter()
        .fold(Registers::EMPTY, |live, (test, _)| live | test.reads());
      (
        arms.into_iter().map(|(_, arm)| arm).chain([tail]).collect(),
        header,
      )
    }
    Stmt::For(index, bounds, body, _) => (
      vec![body.as_slice()],
      reads(bounds) | Registers::below(index + 1),
    ),
    Stmt::Each(index, count, bounds, body, _) => (
      vec![body.as_slice()],
      reads(bounds) | Registers::below(index + count),
    ),
    Stmt::While(setup, test, body, _) if setup.is_empty() => (vec![body.as_slice()], test.reads()),
    Stmt::Repeat(body, test, None, _) => (vec![body.as_slice()], test.reads()),
    _ => return None,
  };
  // A later local can reuse the register only after the block's binding
  // has gone out of scope. Keep registers read or captured by the header
  // or captured inside the block.
  let available = needed & !(header | crate::simplify::captures(std::slice::from_ref(stmt)));
  let rebound = first_initializers(following, available)
    .fold(Registers::EMPTY, |rebound, (_, slots)| rebound | slots);
  scoped_initializers(blocks, rebound)
}

fn branch_locals(
  stmt: &Stmt,
  following: &[Stmt],
  needed: Registers,
) -> Option<(Registers, Vec<*const Stmt>)> {
  if needed == Registers::EMPTY || !matches!(stmt, Stmt::If(..) | Stmt::ElseIf(..)) {
    return None;
  }
  let (arms, tail) = branch_arms(stmt);
  let used_outside = following.iter().fold(Registers::EMPTY, |slots, stmt| {
    slots | stmt.free_registers()
  });
  let used_outside = arms
    .iter()
    .fold(used_outside, |slots, (test, _)| slots | test.reads());
  // A capture also belongs to the branch when its slot is initialized
  // there and has no binding in the conditions or following statements.
  scoped_initializers(
    arms.into_iter().map(|(_, arm)| arm).chain([tail]),
    needed & !used_outside,
  )
}

fn scoped_initializers<'a>(
  blocks: impl IntoIterator<Item = &'a [Stmt]>,
  slots: Registers,
) -> Option<(Registers, Vec<*const Stmt>)> {
  if slots == Registers::EMPTY {
    return None;
  }
  let mut placed = Vec::new();
  for block in blocks {
    let used = block
      .iter()
      .fold(Registers::EMPTY, |used, stmt| used | stmt.free_registers())
      & slots;
    let mut initialized = Registers::EMPTY;
    for (site, slots) in first_initializers(block, used) {
      initialized |= slots;
      placed.push(site);
    }
    if initialized != used {
      return None;
    }
  }
  (!placed.is_empty()).then_some((slots, placed))
}

fn branch_arms(stmt: &Stmt) -> (Vec<(&Expr, &[Stmt])>, &[Stmt]) {
  let mut arms = Vec::new();
  let mut tail = std::slice::from_ref(stmt);
  loop {
    match tail {
      [Stmt::If(test, branch, rest)] => {
        arms.push((test, branch.as_slice()));
        tail = rest;
      }
      [Stmt::ElseIf(chain, rest)] => {
        arms.extend(chain.iter().map(|(test, branch)| (test, branch.as_slice())));
        tail = rest;
      }
      _ => return (arms, tail),
    }
  }
}

fn logical_terms<'a>(value: &'a Expr, operator: &str, out: &mut Vec<&'a Expr>) {
  if let Expr::Binary(op, left, right, _) = value {
    if *op == operator {
      logical_terms(left, operator, out);
      logical_terms(right, operator, out);
      return;
    }
  }
  out.push(value);
}

fn whole_boolean(
  value: &Expr,
  base: usize,
  code: &[u32],
  consumes_result: impl Fn(u32) -> bool,
) -> Option<Expr> {
  fn strip(value: &Expr, changed: &mut bool) -> Expr {
    match value {
      Expr::Binary(op @ ("and" | "or"), left, right, _) => {
        binary(op, strip(left, changed), strip(right, changed))
      }
      Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, inner) => match inner.as_ref() {
        Expr::Unary(UnaryOp::Not | UnaryOp::MaterializedNot, operand) => {
          *changed = true;
          operand.as_ref().clone()
        }
        _ => value.clone(),
      },
      _ => value.clone(),
    }
  }

  // Lua can leave the final operand's two NOTs before the short-circuit
  // boolean loads. Rebuild that source form when all outcomes are booleans.
  if !matches!(value, Expr::Binary("and" | "or", ..))
    || !value.is_boolean()
    || !code.windows(6).any(|words| {
      matches!(fields(words[0]), (19, intermediate, ..)
        if matches!(fields(words[1]), (19, result, from, ..)
          if intermediate == from && result == base))
        && words[2] & 63 == 22
        && operand::boolean_result(words[3], words[4]) == Some(base)
        && consumes_result(words[5])
    })
  {
    return None;
  }
  let mut changed = false;
  let inner = strip(value, &mut changed);
  // Each and/or edge only tests truthiness. One outer conversion preserves
  // both the short-circuit order and the strict boolean result.
  let result = Expr::Unary(
    UnaryOp::Not,
    Box::new(Expr::Unary(UnaryOp::Not, Box::new(inner))),
  );
  (changed && fits_expression(&result)).then_some(result)
}

fn boolean_call_argument(call: &Expr, code: &[u32]) -> Option<Expr> {
  let (arguments, base, first_arg) = match call {
    Expr::Call(_, args, base) => (args, *base, *base + 1),
    Expr::Method(_, _, args, base) => (args, *base, *base + 2),
    _ => return None,
  };
  let (last, earlier) = arguments.split_last()?;
  let argument = first_arg + earlier.len();
  let boolean = whole_boolean(last, argument, code, |word| {
    matches!(fields(word), (28, callee, count, ..)
      if callee == base && callee + count == argument + 1)
  })?;
  let args = earlier.iter().cloned().chain([boolean]).collect();
  Some(match call {
    Expr::Call(callee, _, _) => Expr::Call(callee.clone(), args, base),
    Expr::Method(receiver, name, _, _) => Expr::Method(receiver.clone(), name.clone(), args, base),
    _ => unreachable!(),
  })
}

fn guarded_assignment(stmt: &Stmt) -> Option<(usize, &'static str, &Expr, bool)> {
  use Expr::{Binary, Reg, RetainedLocal, Unary};
  match stmt {
    Stmt::Set(lhs, rhs) => match (lhs.as_slice(), rhs.as_slice()) {
      ([Reg(dst)], [Binary(op @ ("and" | "or"), left, right, _)]) if matches!(left.as_ref(), Reg(src) | RetainedLocal(src) if src == dst) => {
        Some((*dst, *op, right, true))
      }
      _ => None,
    },
    Stmt::If(test, yes, no) => {
      let (assignment, sense) = match (yes.as_slice(), no.as_slice()) {
        ([stmt], []) => (stmt, true),
        ([], [stmt]) => (stmt, false),
        _ => return None,
      };
      let (test, sense) = match test {
        Unary(UnaryOp::Not, value) => (value.as_ref(), !sense),
        value => (value, sense),
      };
      let (Reg(src) | RetainedLocal(src)) = test else {
        return None;
      };
      let Stmt::Set(lhs, rhs) = assignment else {
        return None;
      };
      match (lhs.as_slice(), rhs.as_slice()) {
        ([Reg(dst)], [value]) if dst == src => {
          Some((*dst, if sense { "and" } else { "or" }, value, false))
        }
        _ => None,
      }
    }
    _ => None,
  }
}

fn has_logical_initializer_boundary(code: &[u32], dst: usize, op: &str) -> bool {
  use crate::bytecode::fields;
  use crate::bytecode::jump_target;
  // The first test's jump stops at another test of the same register.
  // An initialized local can hold the first value across that boundary.
  let test = |word| matches!(fields(word), (26, slot, _, sense, _) if slot == dst && (sense != 0) == (op == "or"));
  code.windows(2).enumerate().any(|(pc, pair)| {
    test(pair[0])
      && pair[1] & 63 == 22
      && jump_target(code, pc + 1).is_some_and(|next| {
        next > pc + 2
          && code.get(next).copied().is_some_and(test)
          && code.get(next + 1).is_some_and(|word| word & 63 == 22)
      })
  })
}

fn has_field_assignment_boundary(code: &[u32], dst: usize, op: &str) -> bool {
  use crate::bytecode::fields;
  // The lookup already writes the destination before Lua tests it.
  code.windows(3).any(|words| {
    matches!(fields(words[0]), (6, slot, ..) if slot == dst)
      && matches!(fields(words[1]), (26, slot, _, sense, _) if slot == dst && (sense != 0) == (op == "or"))
      && words[2] & 63 == 22
  })
}

fn return_local_write(code: &[u32], dst: usize, value: &Expr) -> bool {
  if matches!(value, Expr::Binary(..)) && value.is_boolean() {
    return code.windows(3).any(|words| {
      operand::boolean_result(words[0], words[1]) == Some(dst)
        && matches!(fields(words[2]), (30, slot, 2, ..) if slot == dst)
    });
  }
  if !matches!(
    value,
    Expr::Reg(_)
      | Expr::RetainedLocal(_)
      | Expr::K(_)
      | Expr::Bool(_)
      | Expr::Nil
      | Expr::PaddedNil
  ) {
    return false;
  }
  code.windows(2).any(|words| {
    if !matches!(fields(words[1]), (30, slot, 2, _, _) if slot == dst) {
      return false;
    }
    match (fields(words[0]), value) {
      ((0, to, from, _, _), Expr::Reg(r) | Expr::RetainedLocal(r)) => {
        to == dst && from == *r && to != from
      }
      ((1, to, _, _, k), Expr::K(index)) => to == dst && k == *index,
      ((2, to, bit, 0, _), Expr::Bool(value)) => to == dst && bit == usize::from(*value),
      ((3, to, end, _, _), Expr::Nil | Expr::PaddedNil) => to == dst && end == dst,
      _ => false,
    }
  })
}

fn arithmetic_opcode(op: &str) -> Option<usize> {
  ["+", "-", "*", "/", "%", "^"]
    .iter()
    .position(|&name| name == op)
    .map(|i| i + 12)
}

fn comparison_opcode(op: &str) -> Option<(usize, bool)> {
  Some(match op {
    "==" | "~=" => (23, false),
    "<" => (24, false),
    ">" => (24, true),
    "<=" => (25, false),
    ">=" => (25, true),
    _ => return None,
  })
}

fn register_or_constant(value: &Expr) -> Option<usize> {
  match value {
    Expr::Reg(slot) | Expr::RetainedLocal(slot) => Some(*slot),
    Expr::K(index) => Some(256 + *index),
    _ => None,
  }
}

fn first_call_slot(body: &[Stmt]) -> Option<usize> {
  for stmt in body {
    match stmt {
      Stmt::Call { base, .. } => return Some(*base),
      Stmt::Set(_, values) => {
        if let [Expr::Call(_, _, base) | Expr::Method(_, _, _, base)] = values.as_slice() {
          return Some(*base);
        }
      }
      Stmt::Return { base, values } => {
        return match values.as_slice() {
          [Expr::Spread(call) | Expr::SingleResult(call)]
            if matches!(call.as_ref(), Expr::Call(..) | Expr::Method(..)) =>
          {
            *base
          }
          _ => None,
        };
      }
      Stmt::Empty => {}
      _ => break,
    }
  }
  None
}

fn logical_value_branches(value: &Expr, f: &Function, dst: usize) -> Vec<(Expr, Expr, Expr)> {
  use crate::bytecode::fields;
  use Expr::{Binary, Bool, Closure, Table};
  let Binary(op @ ("and" | "or"), left, right, _) = value else {
    return Vec::new();
  };
  if *op == "or" {
    if let Binary("and", test, yes, _) = left.as_ref() {
      // A constructor or closure is always truthy, so the other arm
      // cannot run after evaluating it.
      let copied = || {
        f.code.windows(2).any(|words| {
          matches!(fields(words[0]), (0, to, from, ..) if to == dst && from > dst)
            && words[1] & 63 == 22
        })
      };
      let stored = match yes.as_ref() {
        Table { .. } => copied(),
        Closure {
          prototype,
          captures,
          ..
        } => {
          // CLOSURE can write the destination directly. Its upvalue
          // binding words precede the jump over the fallback.
          f.code.iter().enumerate().any(|(pc, &word)| {
            matches!(fields(word), (36, slot, _, _, child) if slot == dst && child == *prototype)
              && f
                .code
                .get(pc + 1 + captures.len())
                .is_some_and(|word| word & 63 == 22)
          }) || copied()
        }
        _ => false,
      };
      if stored {
        return vec![(
          test.as_ref().clone(),
          yes.as_ref().clone(),
          right.as_ref().clone(),
        )];
      }
    }
  }
  let truth = *op == "or";
  if !f.code.iter().any(|&word| {
    matches!(fields(word), (2, slot, literal, 0, _) if slot == dst && literal == usize::from(truth))
  }) {
    return Vec::new();
  }
  let mut terms = Vec::new();
  logical_terms(value, op, &mut terms);
  let prefix = terms[..terms.len() - 1]
    .iter()
    .take_while(|term| term.is_boolean())
    .count();
  let counts: &[usize] = match prefix {
    0 => return Vec::new(),
    1 => &[1],
    _ => &[1, prefix],
  };
  let combine = |parts: &[&Expr]| {
    parts[1..].iter().fold(parts[0].clone(), |left, right| {
      binary(op, left, (*right).clone())
    })
  };
  // Every operand in the prefix short-circuits with the same Boolean
  // value. Lua can use one literal store for all of them.
  counts
    .iter()
    .map(|&count| {
      let (tests, tail) = terms.split_at(count);
      let test = combine(tests);
      let fallback = combine(tail);
      if truth {
        (test, Bool(true), fallback)
      } else {
        (test, fallback, Bool(false))
      }
    })
    .collect()
}

fn shared_guard(stmt: &Stmt) -> Option<(Expr, &[Stmt], &[Stmt])> {
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  // Follow the path that bypasses the repeated block. Combining the
  // tests preserves their order and evaluates each test at most once.
  for (positive, mut next, shared) in [
    (true, yes.as_slice(), no.as_slice()),
    (false, no.as_slice(), yes.as_slice()),
  ] {
    if !matches!(next, [Stmt::If(..)]) {
      continue;
    }
    let mut merged = false;
    let mut condition = if positive {
      test.clone()
    } else {
      invert_guard(test.clone())
    };
    while let [Stmt::If(test, yes, no)] = next {
      let test = if no == shared {
        next = yes;
        test.clone()
      } else if yes == shared {
        next = no;
        invert_guard(test.clone())
      } else {
        break;
      };
      condition = binary("and", condition, test);
      merged = true;
    }
    if merged {
      return Some(if next.is_empty() {
        (invert_guard(condition), shared, next)
      } else {
        (condition, next, shared)
      });
    }
  }
  None
}

fn shared_branch_value(stmt: &Stmt) -> Option<(usize, Expr)> {
  fn assignment(arm: &[Stmt]) -> Option<(usize, &Expr)> {
    let [Stmt::Set(targets, values)] = arm else {
      return None;
    };
    let ([Expr::Reg(dst) | Expr::RetainedLocal(dst)], [value]) =
      (targets.as_slice(), values.as_slice())
    else {
      return None;
    };
    Some((*dst, value))
  }
  let Stmt::If(test, yes, no) = stmt else {
    return None;
  };
  let (dst, yes) = assignment(yes)?;
  let (other, no) = assignment(no)?;
  if dst != other {
    return None;
  }
  // A shared fallback can be reached directly or after evaluating a
  // prefix of the other arm. Keep that prefix short-circuited by the test.
  for (positive, extended, shared) in [(true, yes, no), (false, no, yes)] {
    let Expr::Binary(operator @ ("or" | "and"), ..) = extended else {
      continue;
    };
    let mut whole = Vec::new();
    let mut suffix = Vec::new();
    logical_terms(extended, operator, &mut whole);
    logical_terms(shared, operator, &mut suffix);
    if let Some((head, rest)) = whole
      .strip_suffix(suffix.as_slice())
      .and_then(<[_]>::split_first)
    {
      let prefix = rest.iter().fold((*head).clone(), |left, right| {
        binary(operator, left, (*right).clone())
      });
      let gate = if (*operator == "or") == positive {
        test.clone()
      } else {
        negate(test.clone())
      };
      let op = if *operator == "or" { "and" } else { "or" };
      return Some((
        dst,
        binary(operator, binary(op, gate, prefix), shared.clone()),
      ));
    }
  }
  None
}

fn iterator_roles(n: &Node, iter: &[Expr]) -> &'static [&'static str] {
  let [Expr::Spread(call)] = iter else {
    return &[];
  };
  let Expr::Call(func, _, _) = call.as_ref() else {
    return &[];
  };
  let Expr::Global(k) = func.as_ref() else {
    return &[];
  };
  match global_name(n.f, *k) {
    Some("ipairs") => &["index", "item"],
    Some("pairs") => &["key", "value"],
    _ => &[],
  }
}
fn allocate(base: String, names: &mut HashSet<String>) -> String {
  if names.insert(base.clone()) {
    return base;
  }
  for n in 2.. {
    let s = format!("{base}_{n}");
    if names.insert(s.clone()) {
      return s;
    }
  }
  unreachable!()
}
fn id_for(parent: &str, i: usize) -> String {
  format!("{parent}.{i}")
}
impl Render<'_> {
  fn choose(&mut self, stmt: &Stmt, layout: LayoutChoice, id: &str) -> Option<usize> {
    let choices = self.choices.as_mut()?;
    let site = RenderSite(stmt, layout);
    let index = choices.sites.len();
    choices.sites.push(RenderChoice {
      site,
      prototype: id.to_owned(),
    });
    choices.selected.contains(&site).then_some(index)
  }

  fn scope(&self, node: &Node, up: Vec<Binding>) -> Scope {
    let mut used = reserved_names(node);
    used.extend(up.iter().map(|u| u.name().to_owned()));
    let f = node.f;
    let mut names: HashMap<usize, HashSet<&str>> = HashMap::new();
    let mut active = Vec::new();
    for (name, start, end) in &f.locals {
      active.retain(|to| to > start);
      if let Some(name) = identifier(name) {
        names.entry(active.len()).or_default().insert(name);
      }
      active.push(*end);
    }
    let mut inferred = HashMap::new();
    if let Some(body) = &node.body {
      infer_names(node, body, &mut inferred)
    }
    let regs: Vec<_> = (0..f.signature[3] as usize)
      .map(|r| {
        let base = names
          .get(&r)
          .filter(|v| v.len() == 1)
          .and_then(|v| v.iter().next())
          .map(|s| s.to_string())
          .or_else(|| {
            if r < usize::from(f.signature[1]) {
              node
                .parameter_names
                .get(r)
                .copied()
                .flatten()
                .map(str::to_owned)
            } else {
              inferred.get(&r).cloned().flatten()
            }
          })
          .unwrap_or_else(|| {
            if r < (f.signature[1] as usize) {
              format!("arg{}", r + 1)
            } else {
              format!("value{}", r + 1)
            }
          });
        let base = if crate::source::valid_identifier(&base) {
          base
        } else {
          format!("value{}", r + 1)
        };
        allocate(base, &mut used)
      })
      .collect();
    let cells = regs
      .iter()
      .enumerate()
      .filter(|(r, _)| node.cells.contains(*r))
      .map(|(r, name)| (r, allocate(format!("{name}Cell"), &mut used)))
      .collect();
    let consecutive_closes = f
      .code
      .windows(2)
      .any(|pair| pair.iter().all(|word| word & 63 == 35));
    Scope {
      regs,
      cells,
      up,
      locals: Registers::below(f.signature[1] as usize),
      consecutive_closes,
      signed_zero_literal: false,
    }
  }
  fn line(&mut self, indent: usize, s: &str) {
    self.out.push_str(&"  ".repeat(indent));
    self.out.push_str(s);
    self.out.push('\n')
  }
  fn global(&mut self, node: &Node, k: usize) -> Result<String> {
    if let Some(n) = global_name(node.f, k) {
      if !RESERVED.contains(&n) {
        return Ok(n.into());
      }
    }
    self.env = true;
    Ok(format!(
      "__lua_env(1)[{}]",
      lua_literal(
        node.f.constants.get(k).context("unknown global")?,
        self.layout,
        self.encoding
      )
    ))
  }
  fn binding(&self, s: &Scope, c: &Capture) -> Result<Binding> {
    match c {
      Capture::Local(i) => s.register(*i),
      Capture::Up(i) => s.up.get(*i).cloned().context("invalid closure capture"),
    }
  }
  fn closure(
    &mut self,
    child: &Node,
    s: &Scope,
    child_id: &str,
    bindings: &[Capture],
    indent: usize,
    name: Option<&str>,
  ) -> Result<String> {
    let up = bindings
      .iter()
      .map(|c| self.binding(s, c))
      .collect::<Result<Vec<_>>>()?;
    if child.body.is_none() {
      self.env = true;
      let cells = up
        .iter()
        .enumerate()
        .map(|(i, u)| {
          if let Binding::Cell(cell) = u {
            return format!("[{i}] = {{{cell}, 1}}");
          }
          let u = u.name();
          let get = format!("function() return {u} end");
          let set = format!("function(__captured) {u} = __captured end");
          format!("[{i}] = H.reference({get}, {set})")
        })
        .collect::<Vec<_>>()
        .join(", ");
      return Ok(format!(
        "H.closure(\"{child_id}\", {{{cells}}}, __lua_env(1))"
      ));
    }
    // Capture the current cell by value. A later CLOSE rebinds the
    // parent's cell while sibling closures keep sharing its old contents.
    let mut frozen = Vec::new();
    for capture in bindings {
      if let Capture::Local(r) = capture {
        if let Some(cell) = s.cells.get(r) {
          if !frozen.contains(&cell.as_str()) {
            frozen.push(cell.as_str());
          }
        }
      }
    }
    let scope = self.scope(child, up);
    let buffer = std::mem::take(&mut self.out);
    if !frozen.is_empty() {
      writeln!(self.out, "(function({})", frozen.join(", "))?;
      write!(self.out, "{}return ", "  ".repeat(indent + 1))?;
    }
    let inner = indent + usize::from(!frozen.is_empty());
    writeln!(
      self.out,
      "function{}({})",
      name.map(|n| format!(" {n}")).unwrap_or_default(),
      params(child, &scope)
    )?;
    self.body(child, &scope, child_id, inner + 1)?;
    write!(self.out, "{}end", "  ".repeat(inner))?;
    if !frozen.is_empty() {
      write!(
        self.out,
        "\n{}end)({})",
        "  ".repeat(indent),
        frozen.join(", ")
      )?;
    }
    Ok(std::mem::replace(&mut self.out, buffer))
  }
  fn expr(&mut self, e: &Expr, n: &Node, s: &Scope, id: &str, level: usize) -> Result<String> {
    use Expr::*;
    let mut sub = |v: &Expr| self.expr(v, n, s, id, level);
    Ok(match e {
      Reg(r) | RetainedLocal(r) => s.register(*r)?.read(),
      RetainedLiteral(value) => self.expr(value, n, s, id, level)?,
      Up(i) => s.up.get(*i).context("invalid IR upvalue")?.read(),
      K(k) => {
        let value = n.f.constants.get(*k).context("invalid constant")?;
        if s.signed_zero_literal && self.is_negative_zero(value) {
          "(-0.0)".into()
        } else {
          lua_literal(value, self.layout, self.encoding)
        }
      }
      Global(k) => self.global(n, *k)?,
      Bool(v) => v.to_string(),
      Nil | PaddedNil => "nil".into(),
      Varargs => "...".into(),
      LegacyArgs => {
        self.legacy_args = true;
        "{ n = __lua_select('#', ...), ... }".into()
      }
      Spread(v) => sub(v)?,
      SingleResult(v) => format!("({})", sub(v)?),
      Unary(op, v) => {
        let rhs = operand(v, sub(v)?, 7, false);
        match op {
          UnaryOp::Minus if rhs.starts_with('-') => format!("- {rhs}"),
          UnaryOp::Minus => format!("-{rhs}"),
          UnaryOp::Not | UnaryOp::MaterializedNot => format!("not {rhs}"),
          UnaryOp::Length => format!("#{rhs}"),
        }
      }
      Binary(op, l, r, _) => {
        let prec = precedence(e);
        let ((left_level, group_left), (right_level, group_right)) = binary_operands(op, prec);
        let left = operand(l, sub(l)?, left_level, group_left);
        let right = operand(r, sub(r)?, right_level, group_right);
        format!("{left} {op} {right}")
      }
      Field(t, k) => {
        let table = prefix(t, sub(t)?);
        if let Some(name) = key(n, k) {
          format!("{table}.{name}")
        } else {
          format!("{table}[{}]", sub(k)?)
        }
      }
      Call(f, args, _) => {
        let func = prefix(f, sub(f)?);
        format!(
          "{func}({})",
          self.values(args, n, s, id, level, false)?.join(", ")
        )
      }
      Method(obj, name, args, _) => {
        let obj = prefix(obj, sub(obj)?);
        format!(
          "{obj}:{name}({})",
          self.values(args, n, s, id, level, false)?.join(", ")
        )
      }
      Table {
        fields: entries, ..
      } => {
        let mut items = Vec::new();
        for (k, v) in entries {
          let key = match k {
            Some(k) => {
              if let Some(name) = key(n, k) {
                format!("{name} = ")
              } else {
                format!("[{}] = ", self.expr(k, n, s, id, level + 1)?)
              }
            }
            None => String::new(),
          };
          let mut vstr = self.expr(v, n, s, id, level + 1)?;
          if k.is_none() && matches!(v, Call(..) | Method(..) | Varargs) {
            vstr = format!("({vstr})")
          }
          items.push(format!("{key}{vstr}"));
        }
        if items.is_empty() {
          "{}".into()
        } else if items.iter().map(String::len).sum::<usize>() + items.len() * 2 < 85
          && !items.iter().any(|s| s.contains('\n'))
        {
          format!("{{ {} }}", items.join(", "))
        } else {
          let sep = format!(",\n{}", "  ".repeat(level + 1));
          format!(
            "{{\n{}{}\n{}}}",
            "  ".repeat(level + 1),
            items.join(&sep),
            "  ".repeat(level)
          )
        }
      }
      Closure {
        prototype: i,
        captures: up,
        ..
      } => self.closure(&n.children[*i], s, &id_for(id, *i), up, level, None)?,
    })
  }
  fn values(
    &mut self,
    v: &[Expr],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    multiple: bool,
  ) -> Result<Vec<String>> {
    v.iter()
      .enumerate()
      .map(|(i, e)| {
        let text = self.expr(e, n, s, id, level)?;
        Ok(
          if i + 1 == v.len()
            && !multiple
            && matches!(e, Expr::Call(..) | Expr::Method(..) | Expr::Varargs)
          {
            format!("({text})")
          } else {
            text
          },
        )
      })
      .collect()
  }
  fn declare_locals(&mut self, s: &Scope, slots: Registers, level: usize) {
    if slots == Registers::EMPTY {
      return;
    }
    let vars = s
      .regs
      .iter()
      .enumerate()
      .filter(|(i, _)| slots.contains(*i))
      .map(|(_, v)| v.as_str())
      .collect::<Vec<_>>();
    self.line(level, &format!("local {}", vars.join(", ")));
  }

  fn is_negative_zero(&self, value: &Constant) -> bool {
    !self.layout.integral
      && matches!(
        (self.layout.number, value),
        (4, Constant::Number(0x8000_0000)) | (8, Constant::Number(0x8000_0000_0000_0000))
      )
  }

  fn body(&mut self, n: &Node, s: &Scope, id: &str, level: usize) -> Result<()> {
    let body = n.body.as_ref().context("missing structured body")?;
    let mut scope = s.clone();
    if self.choices.is_some() {
      if let Some(first) = body.first() {
        // Stock Lua can encode a negative zero literal directly. A
        // prototype with both signs needs the ordinary runtime expression
        // because the compiler interns the two zeros as one constant.
        if !n.f.constants.contains(&Constant::Number(0))
          && n
            .f
            .constants
            .iter()
            .any(|value| self.is_negative_zero(value))
        {
          scope.signed_zero_literal = self
            .choose(first, LayoutChoice::SignedZeroLiteral, id)
            .is_some();
        }
      }
    }
    for (i, name) in s.regs.iter().enumerate() {
      if let Some(cell) = s.cells.get(&i) {
        let initial = if i < n.f.signature[1] as usize {
          name.as_str()
        } else {
          ""
        };
        self.line(level, &format!("local {cell} = {{{initial}}}"));
      }
    }
    let mut entry = n.entry_locals;
    if self.choices.is_some() {
      if let Some(slots) = lifetime::entry_return_locals(body, n, s.locals | entry) {
        if self
          .choose(&body[0], LayoutChoice::EntryReturnLocals, id)
          .is_some()
        {
          entry |= slots;
        }
      }
      let steps = lifetime::prototype_steps(body, entry, s.locals | n.cells);
      if self.render_scope_exits(&steps, n, &scope, id, level)? {
        return Ok(());
      }
    }
    self.declare_locals(s, entry, level);
    scope.locals |= entry;
    let mut rebindings = Vec::<lifetime::BranchRebinding>::new();
    let mut statements = body.iter().enumerate();
    while let Some((index, stmt)) = statements.next() {
      if self.choices.is_some() {
        if let Some(rendered) =
          self.render_continuing_guard(&body[index..], n, &mut scope, id, level)?
        {
          if matches!(rendered, RenderedGuard::GuardAndLoop) {
            statements.next();
          }
          continue;
        }
      }
      if self.choices.is_some() && self.render_stored_operand(stmt, n, &mut scope, id, level)? {
        continue;
      }
      let s = &scope;
      let declared = s.locals | n.cells;
      if self.choices.is_some() && self.render_retained_operand(&body[index..], n, s, id, level)? {
        statements.next();
        continue;
      }
      if let Stmt::Return {
        base: Some(dst),
        values,
      } = stmt
      {
        if let [value @ Expr::Binary("and" | "or", ..)] = values.as_slice() {
          if declared.contains(*dst)
            && !n.captured.contains(*dst)
            && stmt.free_registers() & !declared == Registers::EMPTY
            && self.render_logical_value_branches(stmt, *dst, value, n, s, id, level, false)?
          {
            let ret = Stmt::Return {
              base: Some(*dst),
              values: vec![Expr::Reg(*dst)],
            };
            self.statement_in_block(&ret, n, s, id, level, false, index + 1 < body.len())?;
            continue;
          }
        }
      }
      if let [Stmt::Repeat(_, _, None, _), exit @ Stmt::Return { .. }] = &body[index..] {
        let locals = (stmt.free_registers() | exit.free_registers()) & !declared;
        if self.returning_loop(&body[index..], locals, n, s, id, level)? {
          break;
        }
      }
      if self.shortcut_return(&body[index..], declared | n.captured, n, s, id, level)? {
        break;
      }
      if self.shared_terminal_else(&body[index..], declared, n, s, id, level)? {
        break;
      }
      let mut needed = stmt.free_registers() & !declared;
      let checkpoint = self.scoped_initializers.len();
      if self.choices.is_some() {
        rebindings.retain(|binding| {
          if binding.index != index {
            return true;
          }
          needed &= !binding.slots;
          self.scoped_initializers.extend(&binding.initializers);
          false
        });
        if let Some((slots, initializers)) = reused_locals(stmt, &body[index + 1..], needed) {
          if self.choose(stmt, LayoutChoice::ReuseLocals, id).is_some() {
            needed &= !slots;
            self.scoped_initializers.extend(initializers);
          }
        }
        if let Some((slots, initializers)) = branch_locals(stmt, &body[index + 1..], needed) {
          if self.choose(stmt, LayoutChoice::BranchLocals, id).is_some() {
            needed &= !slots;
            self.scoped_initializers.extend(initializers);
          }
        }
        if let Some((slots, initializers)) =
          lifetime::iteration_locals(stmt, &body[index + 1..], needed)
        {
          if self
            .choose(stmt, LayoutChoice::IterationLocals, id)
            .is_some()
          {
            needed &= !slots;
            self.scoped_initializers.extend(initializers);
          }
        }
        for dst in 0..scope.regs.len() {
          let binding = slot(dst);
          if needed & binding == Registers::EMPTY {
            continue;
          }
          if let Some((initializers, mut later)) =
            lifetime::branch_rebindings(stmt, &body[index + 1..], binding)
          {
            if self
              .choose(stmt, LayoutChoice::RebindBranchLocal(dst), id)
              .is_none()
            {
              continue;
            }
            needed &= !binding;
            self.scoped_initializers.extend(initializers);
            for binding in &mut later {
              binding.index += index + 1;
            }
            rebindings.extend(later);
          }
        }
      }
      let inline = n.can_initialize(stmt, needed);
      if !inline {
        self.declare_locals(&scope, needed, level);
        scope.locals |= needed;
      }
      self.statement_in_block(stmt, n, &scope, id, level, inline, index + 1 < body.len())?;
      scope.locals |= needed;
      self.scoped_initializers.truncate(checkpoint);
    }
    Ok(())
  }
  fn shortcut_return(
    &mut self,
    tail: &[Stmt],
    occupied: Registers,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let [branch @ Stmt::If(..), Stmt::Return { values, .. }] = tail else {
      return Ok(false);
    };
    let [Expr::Reg(ret) | Expr::RetainedLocal(ret)] = values.as_slice() else {
      return Ok(false);
    };
    if self.choices.is_none() || occupied.contains(*ret) {
      return Ok(false);
    }
    if let Some((dst, value)) = shared_branch_value(branch) {
      if dst == *ret
        && self
          .choose(branch, LayoutChoice::ShortcutReturn, id)
          .is_some()
      {
        let value = self.expr(&value, n, s, id, level)?;
        self.line(level, &format!("return {value}"));
        return Ok(true);
      }
    }
    Ok(false)
  }

  fn shared_terminal_else(
    &mut self,
    tail: &[Stmt],
    declared: Registers,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let [guard @ Stmt::If(..), otherwise @ Stmt::Return { .. }] = tail else {
      return Ok(false);
    };
    if self.choices.is_none()
      || (guard.free_registers() | otherwise.free_registers()) & !declared != Registers::EMPTY
    {
      return Ok(false);
    }
    let Some((test, yes @ [Stmt::Return { .. }], [])) = shared_guard(guard) else {
      return Ok(false);
    };
    if self
      .choose(guard, LayoutChoice::SharedTerminalElse, id)
      .is_none()
    {
      return Ok(false);
    }
    let test = self.condition(&test, n, s, id, level)?;
    self.line(level, &format!("if {test} then"));
    self.branch(yes, n, s, id, level + 1)?;
    self.line(level, "else");
    self.statement(otherwise, n, s, id, level + 1, false)?;
    self.line(level, "end");
    Ok(true)
  }

  fn returning_loop(
    &mut self,
    tail: &[Stmt],
    locals: Registers,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let [repeat @ Stmt::Repeat(body, test, None, _), exit @ Stmt::Return { .. }] = tail else {
      return Ok(false);
    };
    if self.choices.is_none()
      || locals & n.captured != Registers::EMPTY
      || crate::ir::has_free_break(body)
    {
      return Ok(false);
    }
    let scopes = loop_scopes(
      body,
      locals | n.captured | test.reads() | exit.free_registers(),
    );
    // Every moved binding starts with its own initializer on each visit.
    // A read or a conditional write before that point needs an outer slot.
    let mut pending = locals;
    for (_, block) in &scopes {
      for stmt in *block {
        let slots = stmt.free_registers() & pending;
        if slots != Registers::EMPTY && stmt.local_initializer() != Some(slots) {
          return Ok(false);
        }
        pending &= !slots;
      }
    }
    if pending != Registers::EMPTY
      || self
        .choose(repeat, LayoutChoice::ReturningLoop, id)
        .is_none()
    {
      return Ok(false);
    }
    self.line(level, "while true do");
    let mut scope = s.clone();
    pending = locals;
    for (bindings, block) in scopes {
      let rest;
      (scope, rest) = self.local_bindings(bindings, block, n, &scope, id, level + 1)?;
      for stmt in rest {
        let fresh = stmt.free_registers() & pending;
        self.statement_in_block(
          stmt,
          n,
          &scope,
          id,
          level + 1,
          fresh != Registers::EMPTY,
          true,
        )?;
        pending &= !fresh;
        scope.locals |= fresh;
      }
    }
    let test = self.condition(test, n, &scope, id, level + 1)?;
    self.line(level + 1, &format!("if {test} then"));
    self.statement(exit, n, &scope, id, level + 2, false)?;
    self.line(level + 1, "end");
    self.line(level, "end");
    Ok(true)
  }
  fn local_bindings<'a>(
    &mut self,
    slots: Registers,
    body: &'a [Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<(Scope, &'a [Stmt])> {
    let mut inner = s.clone();
    inner.locals |= slots;
    let mut names = Vec::new();
    for (r, name) in s.regs.iter().enumerate() {
      if slots.contains(r) {
        names.push(name.as_str());
        inner.cells.remove(&r);
      }
    }
    if let Some((first, rest)) = body.split_first() {
      if first.local_initializer() == Some(slots) && n.can_initialize(first, slots) {
        self.statement(first, n, &inner, id, level, true)?;
        return Ok((inner, rest));
      }
      if self.choices.is_some() {
        if let Some(initializers) = lifetime::sequential_call_initializers(body, slots) {
          if self
            .choose(first, LayoutChoice::SequentialCallInitializers, id)
            .is_some()
          {
            for stmt in initializers {
              self.statement(stmt, n, &inner, id, level, true)?;
            }
            return Ok((inner, &body[initializers.len()..]));
          }
        }
      }
    }
    if !names.is_empty() {
      self.line(level, &format!("local {}", names.join(", ")));
    }
    Ok((inner, body))
  }
  fn block(&mut self, b: &[Stmt], n: &Node, s: &Scope, id: &str, level: usize) -> Result<()> {
    if let [Stmt::Locals(slots, body, end)] = b {
      if self.choices.is_some() {
        if let Some((earlier, nested, start)) = lifetime::earlier_nested_locals(body, *slots) {
          if self
            .choose(&b[0], LayoutChoice::NestedDeclarationOrder, id)
            .is_some()
          {
            let (scope, prefix) =
              self.local_bindings(earlier, &nested[..start], n, s, id, level)?;
            let scope = self.block_statements(prefix, n, &scope, id, level, true)?;
            let (scope, suffix) =
              self.local_bindings(*slots, &nested[start..], n, &scope, id, level)?;
            return self.branch(suffix, n, &scope, id, level);
          }
        }
        if let Some((first, rest)) = body.split_first() {
          let mut inner = s.clone();
          if self.render_initialized_guard(first, *slots, n, &mut inner, id, level)? {
            return self.branch(rest, n, &inner, id, level);
          }
        }
        let steps = lifetime::block_steps(b, s.locals | n.cells | n.captured);
        if self.render_scope_exits(&steps, n, s, id, level)? {
          return Ok(());
        }
      }
      let deferred;
      let mut scope = s;
      let mut body = body.as_slice();
      if self.choices.is_some() {
        if let Some(index) = lifetime::deferred_initializer(body, *slots, n) {
          if self.choose(&b[0], LayoutChoice::DeferLocals, id).is_some() {
            deferred = self.block_statements(&body[..index], n, s, id, level, true)?;
            scope = &deferred;
            body = &body[index..];
          }
        }
      }
      let (inner, rest) = self.local_bindings(*slots, body, n, scope, id, level)?;
      if rest.len() != body.len() {
        // Suffix locals share the same end unless the original compiler
        // emitted distinct closes for nested captures.
        if *end == crate::ir::LocalScopeEnd::Shared
          || !s.consecutive_closes
          || n.captured & *slots == Registers::EMPTY
        {
          return self.branch(rest, n, &inner, id, level);
        }
        if let [nested @ Stmt::Locals(..)] = rest {
          return self.statement(nested, n, &inner, id, level, false);
        }
      }
      return self.block(rest, n, &inner, id, level);
    }
    self.block_statements(b, n, s, id, level, false)?;
    Ok(())
  }
  fn render_scope_exits(
    &mut self,
    steps: &[lifetime::Step<'_>],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let mut exits = Vec::new();
    let mut last_end = 0;
    for exit in lifetime::exits(steps, s.locals | n.cells, n) {
      let anchor = steps[exit.body.end]
        .statement
        .context("scope exit without a following statement")?;
      if self
        .choose(anchor, LayoutChoice::ShortenScope(exit.base), id)
        .is_some()
        && last_end <= exit.body.start
      {
        last_end = exit.body.end;
        exits.push(exit);
      }
    }
    if exits.is_empty() {
      return Ok(false);
    }
    let mut scope = s.clone();
    let mut retired = Registers::EMPTY;
    let mut start = 0;
    for exit in exits {
      self.write_scope_steps(
        &steps[start..exit.body.start],
        n,
        &mut scope,
        &mut retired,
        id,
        level,
        true,
      )?;
      self.line(level, "do");
      let mut inner = scope.clone();
      let mut inner_retired = retired;
      self.write_scope_steps(
        &steps[exit.body.clone()],
        n,
        &mut inner,
        &mut inner_retired,
        id,
        level + 1,
        false,
      )?;
      self.line(level, "end");
      start = exit.body.end;
      retired |= exit.released;
    }
    self.write_scope_steps(
      &steps[start..],
      n,
      &mut scope,
      &mut retired,
      id,
      level,
      false,
    )?;
    Ok(true)
  }

  fn write_scope_steps(
    &mut self,
    steps: &[lifetime::Step<'_>],
    n: &Node,
    s: &mut Scope,
    retired: &mut Registers,
    id: &str,
    level: usize,
    following: bool,
  ) -> Result<()> {
    for (index, step) in steps.iter().enumerate() {
      let bindings = step.bindings
        | step
          .statement
          .map_or(Registers::EMPTY, |stmt| stmt.free_registers() & *retired);
      if let Some(stmt) = step.statement {
        if self.render_initialized_guard(stmt, bindings, n, s, id, level)? {
          *retired &= !bindings;
          continue;
        }
      }
      let inline = step
        .statement
        .is_some_and(|stmt| n.can_initialize(stmt, bindings));
      if !inline {
        self.declare_locals(s, bindings, level);
        s.locals |= bindings;
      }
      if let Some(stmt) = step.statement {
        self.statement_in_block(
          stmt,
          n,
          s,
          id,
          level,
          inline,
          following || index + 1 < steps.len(),
        )?;
      }
      s.locals |= bindings;
      *retired &= !bindings;
    }
    Ok(())
  }

  fn block_statements(
    &mut self,
    body: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    following: bool,
  ) -> Result<Scope> {
    let mut scope = s.clone();
    let mut statements = body.iter().enumerate();
    while let Some((index, stmt)) = statements.next() {
      if self.choices.is_some() {
        if let Some(rendered) =
          self.render_continuing_guard(&body[index..], n, &mut scope, id, level)?
        {
          if matches!(rendered, RenderedGuard::GuardAndLoop) {
            statements.next();
          }
          continue;
        }
      }
      if self.choices.is_some() && self.render_stored_operand(stmt, n, &mut scope, id, level)? {
        continue;
      }
      if self.choices.is_some()
        && self.render_retained_operand(&body[index..], n, &scope, id, level)?
      {
        statements.next();
        continue;
      }
      if self.returning_loop(&body[index..], Registers::EMPTY, n, &scope, id, level)? {
        break;
      }
      self.statement_in_block(
        stmt,
        n,
        &scope,
        id,
        level,
        false,
        following || index + 1 < body.len(),
      )?;
      if self.scoped_initializers.contains(&std::ptr::from_ref(stmt)) {
        scope.locals |= stmt.local_initializer().unwrap_or_default();
      }
    }
    Ok(scope)
  }
  fn statement_in_block(
    &mut self,
    stmt: &Stmt,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    local: bool,
    following: bool,
  ) -> Result<()> {
    if following && matches!(stmt, Stmt::Return { .. } | Stmt::Break) {
      // Lua only accepts a return or break at the end of its block.
      self.line(level, "do");
      self.statement(stmt, n, s, id, level + 1, false)?;
      self.line(level, "end");
      Ok(())
    } else {
      self.statement(stmt, n, s, id, level, local)
    }
  }
  fn branch(&mut self, b: &[Stmt], n: &Node, s: &Scope, id: &str, level: usize) -> Result<()> {
    // A local introduced in the branch's suffix goes out of scope at the
    // end of the branch, so it needs no separate do block.
    let Some((scope @ Stmt::Locals(..), prefix)) = b.split_last() else {
      return self.block(b, n, s, id, level);
    };
    let outer = self.block_statements(prefix, n, s, id, level, true)?;
    self.block(std::slice::from_ref(scope), n, &outer, id, level)
  }

  fn branch_before_else(
    &mut self,
    b: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<()> {
    if let Some((last, prefix)) = b.split_last().filter(|_| self.choices.is_some()) {
      if let Some((dst, op, value, explicit_guard)) = guarded_assignment(last) {
        if !s.cells.contains_key(&dst)
          && self
            .choose(last, LayoutChoice::GuardedAssignment, id)
            .is_some()
        {
          // The jump over the else arm can absorb the guard's pending
          // jumps. A completed value expression still targets its own end.
          self.block_statements(prefix, n, s, id, level, true)?;
          let name = s.register(dst)?.read();
          if explicit_guard {
            let test = if op == "or" { "not " } else { "" };
            self.line(level, &format!("if {test}{name} then"));
            let rhs = self.expr(value, n, s, id, level + 1)?;
            self.line(level + 1, &format!("{name} = {rhs}"));
            self.line(level, "end");
          } else {
            let expression = binary(op, Expr::Reg(dst), value.clone());
            let rhs = self.expr(&expression, n, s, id, level)?;
            self.line(level, &format!("{name} = {rhs}"));
          }
          return Ok(());
        }
      }
    }
    self.branch(b, n, s, id, level)
  }

  fn repeat_body(
    &mut self,
    body: &[Stmt],
    cond: &Expr,
    test_base: usize,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<String> {
    if let Some((Stmt::Locals(slots, inner, end), prefix)) = body.split_last() {
      if crate::ir::bindings_reach_repeat_test(*slots, end, test_base) {
        // The test allocates above these bindings, so their source
        // scope includes the until condition.
        let scope = self.block_statements(prefix, n, s, id, level, true)?;
        let (scope, rest) = self.local_bindings(*slots, inner, n, &scope, id, level)?;
        return self.repeat_body(rest, cond, test_base, n, &scope, id, level);
      }
    }
    let scope = self.block_statements(body, n, s, id, level, false)?;
    self.condition(cond, n, &scope, id, level - 1)
  }
  fn captured_repeat_condition(body: &[Stmt], base: usize, has_locals: bool) -> bool {
    match body.last() {
      Some(Stmt::Locals(slots, body, ..)) => {
        Self::captured_repeat_condition(body, base, has_locals || slots.contains(base))
      }
      Some(Stmt::If(_, yes, no)) if has_locals && no.is_empty() => {
        matches!(yes.as_slice(), [prefix @ .., Stmt::Break] if prefix.iter().all(|stmt|
          matches!(stmt, Stmt::Close { slots, .. } if *slots == Registers::EMPTY)))
      }
      _ => false,
    }
  }
  fn captured_repeat(
    &mut self,
    body: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<String> {
    let (last, prefix) = body.split_last().unwrap();
    let scope = self.block_statements(prefix, n, s, id, level, matches!(last, Stmt::Locals(..)))?;
    match last {
      Stmt::Locals(slots, body, ..) => {
        let (inner, rest) = self.local_bindings(*slots, body, n, &scope, id, level)?;
        self.captured_repeat(rest, n, &inner, id, level)
      }
      Stmt::If(test, ..) => self.condition(test, n, &scope, id, level - 1),
      _ => unreachable!(),
    }
  }
  fn condition(&mut self, e: &Expr, n: &Node, s: &Scope, id: &str, d: usize) -> Result<String> {
    self.condition_with_jump(e, n, s, id, d, false)
  }
  fn condition_with_jump(
    &mut self,
    e: &Expr,
    n: &Node,
    s: &Scope,
    id: &str,
    d: usize,
    jump_on_truth: bool,
  ) -> Result<String> {
    if let Expr::Unary(UnaryOp::MaterializedNot, value) = e {
      // Lua's conditional emitter absorbs the last NOT into TEST. Give it
      // a second NOT, then invert the test's jump list with a neutral operand
      // so the expression still has the truth value of the original NOT.
      let value = operand(value, self.expr(value, n, s, id, d)?, 7, false);
      let neutral = if jump_on_truth {
        "and true"
      } else {
        "or false"
      };
      return Ok(format!("not (not not {value} {neutral})"));
    }
    let Expr::Binary(op @ ("and" | "or"), _, _, _) = e else {
      return self.expr(e, n, s, id, d);
    };
    let mut operands = Vec::new();
    logical_terms(e, op, &mut operands);
    let last = operands.len() - 1;
    let parts = operands
      .into_iter()
      .enumerate()
      .map(|(index, term)| {
        let jump = if index == last {
          jump_on_truth
        } else {
          *op == "or"
        };
        Ok(operand(
          term,
          self.condition_with_jump(term, n, s, id, d + 2, jump)?,
          precedence(e),
          false,
        ))
      })
      .collect::<Result<Vec<_>>>()?;
    let width =
      2 * d + 8 + parts.iter().map(String::len).sum::<usize>() + (parts.len() - 1) * (op.len() + 2);
    let separator = if width > 100 {
      format!("\n{}{op} ", "  ".repeat(d + 2))
    } else {
      format!(" {op} ")
    };
    Ok(parts.join(&separator))
  }
  fn render_guarded_negation(
    &mut self,
    stmt: &Stmt,
    dst: usize,
    operator: &'static str,
    terms: &[&Expr],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let scratch = dst + 1;
    if scratch >= s.regs.len() || (s.locals | n.cells).contains(scratch) {
      return Ok(false);
    }
    let Some((cut, guard::GuardedNegation { negation, update })) =
      (1..terms.len()).find_map(|cut| {
        let candidate = guard::guarded_negation(operator, &terms[cut..], dst, &n.f.code)?;
        self
          .choose(stmt, LayoutChoice::StageGuardNegation(cut), id)
          .map(|_| (cut, candidate))
      })
    else {
      return Ok(false);
    };
    let name = s.register(dst)?.read();
    let temporary = s.register(scratch)?.read();
    let initial = terms[1..cut].iter().fold(terms[0].clone(), |left, right| {
      binary(operator, left, (*right).clone())
    });
    let initial = self.expr(&initial, n, s, id, level)?;
    self.line(level, &format!("local {name} = {initial}"));
    let test = if operator == "and" {
      name.clone()
    } else {
      format!("not {name}")
    };
    self.line(level, &format!("if {test} then"));
    let negation = self.expr(negation, n, s, id, level + 1)?;
    self.line(level + 1, &format!("local {temporary} = {negation}"));
    let update = self.expr(&update, n, s, id, level + 1)?;
    self.line(level + 1, &format!("{name} = {update}"));
    self.line(level, "end");
    Ok(true)
  }

  fn render_logical_value_branches(
    &mut self,
    stmt: &Stmt,
    dst: usize,
    value: &Expr,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    local: bool,
  ) -> Result<bool> {
    if self.choices.is_none() || s.cells.contains_key(&dst) {
      return Ok(false);
    }
    let mut selected = None;
    for (index, (test, yes, no)) in logical_value_branches(value, n.f, dst)
      .into_iter()
      .enumerate()
    {
      let forward = self
        .choose(stmt, LayoutChoice::LogicalValueBranches(index, false), id)
        .is_some();
      let swapped = self
        .choose(stmt, LayoutChoice::LogicalValueBranches(index, true), id)
        .is_some();
      if forward || swapped {
        selected = Some(if swapped {
          (invert_guard(test), no, yes)
        } else {
          (test, yes, no)
        });
      }
    }
    let Some((test, yes, no)) = selected else {
      return Ok(false);
    };
    if local {
      // Branches that write a fresh local share a declaration outside
      // the condition. Each arm still assigns the selected value once.
      self.declare_locals(s, slot(dst), level);
    }
    let name = s.register(dst)?.read();
    let test = self.condition(&test, n, s, id, level)?;
    self.line(level, &format!("if {test} then"));
    let yes = self.expr(&yes, n, s, id, level + 1)?;
    self.line(level + 1, &format!("{name} = {yes}"));
    self.line(level, "else");
    let no = self.expr(&no, n, s, id, level + 1)?;
    self.line(level + 1, &format!("{name} = {no}"));
    self.line(level, "end");
    Ok(true)
  }

  fn render_arithmetic_assignment(
    &mut self,
    stmt: &Stmt,
    targets: &[Expr],
    value: &Expr,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    local: bool,
  ) -> Result<bool> {
    use Expr::*;
    let Binary(operator, left, right, _) = value else {
      return Ok(false);
    };
    let Some(opcode) = arithmetic_opcode(operator) else {
      return Ok(false);
    };
    let private_locals = s.locals & !n.captured & !n.cells;
    if local {
      let ([Reg(dst)], Some(input @ 0..=255), Some(other)) = (
        targets,
        register_or_constant(left),
        register_or_constant(right),
      ) else {
        return Ok(false);
      };
      // Lua can snapshot a local before using it as the left arithmetic
      // operand. With both inputs already available, this adds no reads
      // between the snapshot and the original operation.
      if !n.captured.contains(*dst)
        && n.f.code.windows(2).any(|pair| {
          matches!(fields(pair[0]), (0, a, b, ..) if a == *dst && b == input)
            && matches!(fields(pair[1]), (op, a, b, c, _) if op == opcode && a == *dst && b == *dst && c == other)
        })
        && self.choose(stmt, LayoutChoice::StageArithmeticLocal, id).is_some()
      {
        let name = s.register(*dst)?.read();
        let initial = self.expr(left, n, s, id, level)?;
        let arithmetic = binary(operator, Reg(*dst), right.as_ref().clone());
        let value = self.expr(&arithmetic, n, s, id, level)?;
        self.line(level, &format!("local {name} = {initial}"));
        self.line(level, &format!("{name} = {value}"));
        return Ok(true);
      }
      return Ok(false);
    }
    match targets {
      [Field(table, key)] => {
        let (Reg(receiver), Some(key)) = (table.as_ref(), register_or_constant(key)) else {
          return Ok(false);
        };
        if !private_locals.contains(*receiver) || (key < 256 && !private_locals.contains(key)) {
          return Ok(false);
        }
        let mut seen = Registers::EMPTY;
        // The final arithmetic instruction can write the local that SETTABLE reads.
        for words in n.f.code.windows(2) {
          let (op, dst, ..) = fields(words[0]);
          if op != opcode
            || !private_locals.contains(dst)
            || dst == *receiver
            || dst == key
            || seen.contains(dst)
            || !matches!(fields(words[1]), (9, a, b, c, _) if a == *receiver && b == key && c == dst)
          {
            continue;
          }
          seen |= slot(dst);
          if self
            .choose(stmt, LayoutChoice::FieldResult(dst), id)
            .is_none()
          {
            continue;
          }
          let name = s.register(dst)?.read();
          let rhs = self.expr(value, n, s, id, level)?;
          let lhs = self.expr(&targets[0], n, s, id, level)?;
          self.line(level, &format!("{name} = {rhs}"));
          self.line(level, &format!("{lhs} = {name}"));
          return Ok(true);
        }
      }
      [Reg(target)] if private_locals.contains(*target) => {
        // A block-local result releases its slot before the following statement.
        if let Some(temporary) = n.f.code.windows(2).find_map(|words| {
          let (op, temporary, ..) = fields(words[0]);
          (op == opcode
            && temporary > *target
            && temporary < s.regs.len()
            && !s.locals.contains(temporary)
            && matches!(fields(words[1]), (0, dst, src, ..) if dst == *target && src == temporary))
          .then_some(temporary)
        }) {
          if self
            .choose(stmt, LayoutChoice::StagedArithmetic, id)
            .is_some()
          {
            let rhs = self.expr(value, n, s, id, level + 1)?;
            let name = &s.regs[temporary];
            let target = s.register(*target)?.read();
            self.line(level, "do");
            self.line(level + 1, &format!("local {name} = {rhs}"));
            self.line(level + 1, &format!("{target} = {name}"));
            self.line(level, "end");
            return Ok(true);
          }
        }
        if let Binary(prefix, ..) = left.as_ref() {
          if let Some(prefix) = arithmetic_opcode(prefix) {
            let mut seen = Registers::EMPTY;
            // A left subexpression may write its result into an existing local
            // before the right operand allocates any temporaries.
            for (pc, word) in n.f.code.iter().copied().enumerate() {
              let (op, dst, intermediate, operand, _) = fields(word);
              if op != opcode
                || dst != *target
                || !private_locals.contains(intermediate)
                || seen.contains(intermediate)
                || right.reads().contains(intermediate)
                || register_or_constant(right).is_some_and(|rk| rk != operand)
                || !n.f.code[..pc]
                  .iter()
                  .rev()
                  .copied()
                  .map(fields)
                  .take_while(|(op, ..)| (12..=17).contains(op))
                  .find(|(_, a, ..)| *a == intermediate)
                  .is_some_and(|(op, ..)| op == prefix)
              {
                continue;
              }
              seen |= slot(intermediate);
              if self
                .choose(stmt, LayoutChoice::ArithmeticPrefix(intermediate), id)
                .is_none()
              {
                continue;
              }
              let name = s.register(intermediate)?.read();
              let initial = self.expr(left, n, s, id, level)?;
              let remaining = binary(operator, Reg(intermediate), right.as_ref().clone());
              let final_value = self.expr(&remaining, n, s, id, level)?;
              let target = s.register(*target)?.read();
              self.line(level, &format!("{name} = {initial}"));
              self.line(level, &format!("{target} = {final_value}"));
              return Ok(true);
            }
          }
        }
      }
      _ => {}
    }
    Ok(false)
  }

  fn render_guard_local(
    &mut self,
    stmt: &Stmt,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let (arms, tail) = branch_arms(stmt);
    let occupied = s.locals | n.cells | n.captured | stmt.free_registers();
    let private = s.locals & !(n.cells | n.captured);
    for (arm_index, &(condition, yes)) in arms.iter().enumerate() {
      let (next_arms, no) = match (arm_index, stmt) {
        // Keep the renderer's existing distinction between an else block
        // and an elseif ladder when changing the first condition.
        (0, Stmt::If(_, _, no)) => (&[][..], no.as_slice()),
        _ => (&arms[arm_index + 1..], tail),
      };
      let has_alternate = !next_arms.is_empty() || !no.is_empty();
      let [yes_slot, no_slot] =
        [first_call_slot(yes), first_call_slot(no)].map(|base| base?.checked_sub(1));
      let call_slots = [yes_slot, no_slot.filter(|_| no_slot != yes_slot)];
      let mut terms = Vec::new();
      logical_terms(condition, "and", &mut terms);
      for (index, term) in terms.iter().enumerate() {
        if index != 0 && has_alternate {
          break;
        }
        let prepared = call_slots
          .into_iter()
          .flatten()
          .filter(|&dst| !occupied.contains(dst))
          .find_map(|dst| {
            [false, true].into_iter().find_map(|right| {
              let prepared = guard::materialize(term, right, dst, n, true)?;
              self
                .choose(
                  stmt,
                  LayoutChoice::RetainGuardOperand(arm_index, index, right, dst),
                  id,
                )
                .map(|_| prepared)
            })
          })
          .or_else(|| {
            let prepared = fallback::materialize(term, &n.f.code, private, occupied)?;
            if terms[index + 1..]
              .iter()
              .any(|term| term.reads().contains(prepared.slot))
            {
              return None;
            }
            self
              .choose(stmt, LayoutChoice::GuardFallback(arm_index, index), id)
              .map(|_| prepared)
          })
          .or_else(|| {
            let Expr::Binary(_, left, right, _) = term else {
              return None;
            };
            for (value, from_right) in [(left, false), (right, true)] {
              let mut seen = Registers::EMPTY;
              for dst in operand::stored_field_slots(value, &n.f.code) {
                if seen.contains(dst)
                  || !private.contains(dst)
                  || term.reads().contains(dst)
                  || terms[index + 1..]
                    .iter()
                    .any(|term| term.reads().contains(dst))
                {
                  continue;
                }
                seen |= slot(dst);
                if let Some(prepared) = guard::materialize(term, from_right, dst, n, false) {
                  if self
                    .choose(
                      stmt,
                      LayoutChoice::StoreGuardField(arm_index, index, from_right, dst),
                      id,
                    )
                    .is_some()
                  {
                    return Some(prepared);
                  }
                }
              }
            }
            None
          })
          .or_else(|| {
            let call_slots = call_slots
              .into_iter()
              .flatten()
              .fold(Registers::EMPTY, |slots, dst| slots | slot(dst));
            [false, true].into_iter().find_map(|right| {
              let operand = guard::Operand::from_test(term, right, n)?;
              let slots = operand.retained_slots(&n.f.code, occupied | call_slots);
              (0..s.regs.len())
                .filter(|&dst| slots.contains(dst))
                .find_map(|dst| {
                  self
                    .choose(
                      stmt,
                      LayoutChoice::RetainGuardOperand(arm_index, index, right, dst),
                      id,
                    )
                    .map(|_| operand.prepare(dst, true))
                })
            })
          });
        let Some(prepared) = prepared else { continue };
        let chain = |first: Expr, tail: &[&Expr]| {
          tail
            .iter()
            .fold(first, |left, right| binary("and", left, (*right).clone()))
        };
        let level = if arm_index > 0 {
          self.write_if_arms(arms[..arm_index].iter().copied(), true, n, s, id, level)?;
          self.line(level, "else");
          level + 1
        } else {
          level
        };
        let scoped_block = arm_index == 0 || index != 0;
        if index != 0 {
          let prefix = chain(terms[0].clone(), &terms[1..index]);
          let prefix = self.condition(&prefix, n, s, id, level)?;
          self.line(level, &format!("if {prefix} then"));
        } else if scoped_block {
          self.line(level, "do");
        }
        let inner = level + usize::from(scoped_block);
        self.write_materialized_value(&prepared, n, s, id, inner)?;
        let dst = prepared.slot;
        let test = chain(prepared.result, &terms[index + 1..]);
        let mut scope = s.clone();
        scope.locals |= slot(dst);
        let remaining = std::iter::once((&test, yes)).chain(next_arms.iter().copied());
        self.write_if(remaining, no, n, &scope, id, inner)?;
        if scoped_block {
          self.line(level, "end");
        }
        if arm_index > 0 {
          self.line(level - 1, "end");
        }
        return Ok(true);
      }
    }
    Ok(false)
  }

  // A selected guard renders this statement, and can also render the
  // immediately following loop with the same local binding.
  fn render_continuing_guard(
    &mut self,
    tail: &[Stmt],
    n: &Node,
    s: &mut Scope,
    id: &str,
    level: usize,
  ) -> Result<Option<RenderedGuard>> {
    let [stmt @ Stmt::If(test, yes, no), following @ ..] = tail else {
      return Ok(None);
    };
    let declared = s.locals | n.cells;
    let pending = stmt.free_registers() & !declared;
    if pending != Registers::EMPTY {
      return self
        .render_initialized_guard(stmt, pending, n, s, id, level)
        .map(|rendered| rendered.then_some(RenderedGuard::Guard));
    }
    let [next, ..] = following else {
      return Ok(None);
    };
    let excluded = declared | n.captured;
    for right in [false, true] {
      let Some(operand) = guard::Operand::from_test(test, right, n) else {
        continue;
      };
      let slots = operand.retained_slots(&n.f.code, excluded);
      for dst in (0..s.regs.len()).filter(|&dst| slots.contains(dst)) {
        if following
          .iter()
          .any(|stmt| stmt.free_registers().contains(dst))
        {
          continue;
        }
        let loop_assignment = lifetime::while_assignment(next, dst, &n.f.code);
        let render_loop = loop_assignment.is_some()
          && self
            .choose(stmt, LayoutChoice::ContinueGuardThroughLoop(right, dst), id)
            .is_some();
        if !render_loop
          && self
            .choose(stmt, LayoutChoice::ContinueGuard(right, dst), id)
            .is_none()
        {
          continue;
        }
        let prepared = operand.prepare(dst, true);
        self.write_materialized_value(&prepared, n, s, id, level)?;
        s.locals |= slot(dst);
        self.write_if(
          std::iter::once((&prepared.result, yes.as_slice())),
          no,
          n,
          s,
          id,
          level,
        )?;
        if let Some((condition, body)) = loop_assignment.filter(|_| render_loop) {
          let condition = self.condition(condition, n, s, id, level)?;
          self.line(level, &format!("while {condition} do"));
          self.branch(body, n, s, id, level + 1)?;
          self.line(level, "end");
          return Ok(Some(RenderedGuard::GuardAndLoop));
        }
        return Ok(Some(RenderedGuard::Guard));
      }
    }
    Ok(None)
  }

  fn render_initialized_guard(
    &mut self,
    stmt: &Stmt,
    bindings: Registers,
    n: &Node,
    s: &mut Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let Stmt::If(test, yes, no) = stmt else {
      return Ok(false);
    };
    let declared = s.locals | n.cells;
    if bindings.count() != 1
      || bindings & (declared | test.reads()) != Registers::EMPTY
      || stmt.free_registers() & !(declared | bindings) != Registers::EMPTY
      || [yes, no]
        .into_iter()
        .any(|arm| arm.first().and_then(Stmt::local_initializer) != Some(bindings))
    {
      return Ok(false);
    }
    let Some(dst) = (0..s.regs.len()).find(|&dst| bindings.contains(dst)) else {
      return Ok(false);
    };
    // Both arms overwrite the slot before reading it. It can already hold
    // the operand tested by the original instructions at the branch entry.
    for right in [false, true] {
      let Some(prepared) = guard::materialize(test, right, dst, n, true) else {
        continue;
      };
      if self
        .choose(stmt, LayoutChoice::InitializeGuardResult(right, dst), id)
        .is_none()
      {
        continue;
      }
      self.write_materialized_value(&prepared, n, s, id, level)?;
      s.locals |= bindings;
      self.write_if(
        std::iter::once((&prepared.result, yes.as_slice())),
        no,
        n,
        s,
        id,
        level,
      )?;
      return Ok(true);
    }
    Ok(false)
  }

  fn write_if_arms<'s>(
    &mut self,
    arms: impl Iterator<Item = (&'s Expr, &'s [Stmt])>,
    alternate: bool,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<()> {
    let mut arms = arms.enumerate().peekable();
    while let Some((index, (test, branch))) = arms.next() {
      let keyword = if index == 0 { "if" } else { "elseif" };
      let condition = self.condition(test, n, s, id, level)?;
      self.line(level, &format!("{keyword} {condition} then"));
      if arms.peek().is_some() || alternate {
        self.branch_before_else(branch, n, s, id, level + 1)?;
      } else {
        self.branch(branch, n, s, id, level + 1)?;
      }
    }
    Ok(())
  }

  fn write_if<'s>(
    &mut self,
    arms: impl Iterator<Item = (&'s Expr, &'s [Stmt])>,
    tail: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<()> {
    self.write_if_arms(arms, !tail.is_empty(), n, s, id, level)?;
    if !tail.is_empty() {
      self.line(level, "else");
      self.branch(tail, n, s, id, level + 1)?;
    }
    self.line(level, "end");
    Ok(())
  }

  fn write_exiting_branch(
    &mut self,
    branch: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
    exit: bool,
  ) -> Result<()> {
    self.branch(branch, n, s, id, level)?;
    if exit && !continuation::terminal_return(branch) {
      self.line(level, "break");
    }
    Ok(())
  }

  fn write_continuation_setup(
    &mut self,
    body: &[Stmt],
    guards: usize,
    local_tail: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<()> {
    let (last, prefix) = body
      .split_last()
      .context("empty shared continuation setup")?;
    let scope = self.block_statements(prefix, n, s, id, level, true)?;
    if let Stmt::Locals(slots, nested, _) = last {
      let (inner, rest) = self.local_bindings(*slots, nested, n, &scope, id, level)?;
      return self.write_continuation_setup(rest, guards, local_tail, n, &inner, id, level);
    }
    for (test, branch) in branch_arms(last).0.into_iter().take(guards) {
      let condition = self.condition(test, n, &scope, id, level)?;
      self.line(level, &format!("if {condition} then"));
      self.write_exiting_branch(branch, n, &scope, id, level + 1, true)?;
      self.line(level, "end");
    }
    self.branch(local_tail, n, &scope, id, level)
  }

  fn render_shared_continuation(
    &mut self,
    stmt: &Stmt,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let Some(shared) = continuation::find(stmt, n.captured) else {
      return Ok(false);
    };
    if shared.local_guards == 1 && shared.local_tail.is_empty() {
      let (guard, setup) = shared.arms[shared.setup_arm];
      if let [nested] = setup {
        if let Some(&(test, branch)) = branch_arms(nested).0.first() {
          if self
            .choose(stmt, LayoutChoice::SharedContinuationGuard, id)
            .is_some()
          {
            let condition = binary("and", guard.clone(), test.clone());
            let arms = shared.arms.into_iter().enumerate().map(|(index, arm)| {
              if index == shared.setup_arm {
                (&condition, branch)
              } else {
                arm
              }
            });
            self.write_if(arms, shared.otherwise, n, s, id, level)?;
            return Ok(true);
          }
        }
      }
    }
    let explicit_exit = self
      .choose(stmt, LayoutChoice::SharedContinuation(true), id)
      .is_some();
    let implicit_exit = continuation::empty(shared.otherwise)
      && self
        .choose(stmt, LayoutChoice::SharedContinuation(false), id)
        .is_some();
    if !explicit_exit && !implicit_exit {
      return Ok(false);
    }
    // Each successful arm skips the rest of the tests. Branch-local setup
    // can still fall through to the single copy of the shared continuation.
    self.line(level, "repeat");
    let inner = level + 1;
    let count = shared.arms.len();
    for (index, (test, branch)) in shared.arms.into_iter().enumerate() {
      let condition = self.condition(test, n, s, id, inner)?;
      self.line(inner, &format!("if {condition} then"));
      if index == shared.setup_arm {
        self.write_continuation_setup(
          branch,
          shared.local_guards,
          shared.local_tail,
          n,
          s,
          id,
          inner + 1,
        )?;
      } else {
        self.write_exiting_branch(
          branch,
          n,
          s,
          id,
          inner + 1,
          explicit_exit || index + 1 < count,
        )?;
      }
      self.line(inner, "end");
    }
    self.branch(shared.otherwise, n, s, id, inner)?;
    self.line(level, "until true");
    Ok(true)
  }

  fn render_stored_operand(
    &mut self,
    stmt: &Stmt,
    n: &Node,
    s: &mut Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let Stmt::Set(targets, values) = stmt else {
      return Ok(false);
    };
    let ([target], [value]) = (targets.as_slice(), values.as_slice()) else {
      return Ok(false);
    };
    let declared = s.locals | n.cells;
    if stmt.free_registers() & !declared != Registers::EMPTY {
      return Ok(false);
    }
    if let Some((receiver, key, base)) = operand::stored_table_receiver(target, value, &n.f.code) {
      let slots = range(base, base + 2);
      if base + 1 < s.regs.len()
        && slots & (declared | n.captured) == Registers::EMPTY
        && self
          .choose(stmt, LayoutChoice::RetainTableStore, id)
          .is_some()
      {
        let receiver_name = s.register(base)?.read();
        let value_name = s.register(base + 1)?.read();
        let receiver = self.expr(receiver, n, s, id, level)?;
        let value = self.expr(value, n, s, id, level)?;
        let lhs = Expr::Field(Box::new(Expr::Reg(base)), Box::new(key.clone()));
        let lhs = self.expr(&lhs, n, s, id, level)?;
        self.line(level, &format!("local {receiver_name} = {receiver}"));
        self.line(level, &format!("local {value_name} = {value}"));
        self.line(level, &format!("{lhs} = {value_name}"));
        s.locals |= slots;
        return Ok(true);
      }
    }
    let Some(saved) = operand::stored_value_slot(target, value, &n.f.code) else {
      return Ok(false);
    };
    if saved >= s.regs.len()
      || (declared | n.captured).contains(saved)
      || self
        .choose(stmt, LayoutChoice::RetainStoredOperand(saved), id)
        .is_none()
    {
      return Ok(false);
    }
    let name = s.register(saved)?.read();
    let initial = self.expr(value, n, s, id, level)?;
    self.line(level, &format!("local {name} = {initial}"));
    s.locals |= slot(saved);
    let lhs = self.expr(target, n, s, id, level)?;
    self.line(level, &format!("{lhs} = {name}"));
    Ok(true)
  }

  fn render_retained_operand(
    &mut self,
    tail: &[Stmt],
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let [stmt @ Stmt::Set(targets, values), next, ..] = tail else {
      return Ok(false);
    };
    let ([Expr::Reg(target)], [value]) = (targets.as_slice(), values.as_slice()) else {
      return Ok(false);
    };
    let in_scope = s.locals | n.cells;
    let used = stmt.free_registers() | next.free_registers();
    if !s.locals.contains(*target) || used & !in_scope != Registers::EMPTY {
      return Ok(false);
    }
    let Some(prepared) = operand::retained_value(value, *target, next, &n.f.code) else {
      return Ok(false);
    };
    if prepared.slot >= s.regs.len()
      || (in_scope | n.captured).contains(prepared.slot)
      || self
        .choose(stmt, LayoutChoice::RetainOperand(prepared.slot), id)
        .is_none()
    {
      return Ok(false);
    }
    self.line(level, "do");
    self.write_materialized_value(&prepared, n, s, id, level + 1)?;
    let target = s.register(*target)?.read();
    let result = self.expr(&prepared.result, n, s, id, level + 1)?;
    self.line(level + 1, &format!("{target} = {result}"));
    let mut scope = s.clone();
    scope.locals |= slot(prepared.slot);
    self.statement(next, n, &scope, id, level + 1, false)?;
    self.line(level, "end");
    Ok(true)
  }

  fn write_materialized_value(
    &mut self,
    prepared: &Materialization<'_>,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<()> {
    let name = s.register(prepared.slot)?.read();
    let value = self.expr(prepared.initializer, n, s, id, level)?;
    let local = if prepared.local { "local " } else { "" };
    self.line(level, &format!("{local}{name} = {value}"));
    Ok(())
  }

  fn render_returned_array(
    &mut self,
    stmt: &Stmt,
    dst: usize,
    value: &Expr,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let Expr::Table { base, fields, .. } = value else {
      return Ok(false);
    };
    if *base != dst || fields.is_empty() {
      return Ok(false);
    }
    let Some(first) = operand::returned_array_base(&n.f.code, dst, fields.len()) else {
      return Ok(false);
    };
    let locals = s.locals | n.cells;
    let staged = range(first, dst);
    if locals != Registers::below(first)
      || n.captured & staged != Registers::EMPTY
      || fields.iter().any(|(key, item)| {
        key.is_some()
          || matches!(item, Expr::Spread(_))
          || item.reads() & !locals != Registers::EMPTY
      })
      || self.choose(stmt, LayoutChoice::ReturnedArray, id).is_none()
    {
      return Ok(false);
    }
    let mut names = Vec::with_capacity(fields.len());
    for (slot, (_, item)) in (first..dst).zip(fields) {
      let name = s.register(slot)?.read();
      let initializer = self.expr(item, n, s, id, level)?;
      self.line(level, &format!("local {name} = {initializer}"));
      names.push(name);
    }
    self.line(level, &format!("return {{ {} }}", names.join(", ")));
    Ok(true)
  }

  fn render_fallback_consumer(
    &mut self,
    stmt: &Stmt,
    value: &Expr,
    target: Option<&Expr>,
    n: &Node,
    s: &Scope,
    id: &str,
    level: usize,
  ) -> Result<bool> {
    let occupied = s.locals | n.cells | n.captured | stmt.free_registers();
    let private = s.locals & !(n.cells | n.captured);
    if let Some(Expr::Field(receiver, key)) = target {
      // Materialization precedes the store. Its receiver and key must
      // still have the values that would have been read before the RHS.
      if !matches!(receiver.as_ref(), Expr::Reg(r) | Expr::RetainedLocal(r) if private.contains(*r))
        || !register_or_constant(key).is_some_and(|key| key >= 256 || private.contains(key))
      {
        return Ok(false);
      }
    }
    let Some(prepared) = fallback::materialize(value, &n.f.code, private, occupied) else {
      return Ok(false);
    };
    if self
      .choose(stmt, LayoutChoice::MaterializeFallback(0), id)
      .is_none()
    {
      return Ok(false);
    }
    let block = prepared.local && target.is_some();
    let inner = level + usize::from(block);
    if block {
      self.line(level, "do");
    }
    self.write_materialized_value(&prepared, n, s, id, inner)?;
    let value = self.expr(&prepared.result, n, s, id, inner)?;
    if let Some(target) = target {
      let target = self.expr(target, n, s, id, inner)?;
      self.line(inner, &format!("{target} = {value}"));
    } else {
      self.line(inner, &format!("return {value}"));
    }
    if block {
      self.line(level, "end");
    }
    Ok(true)
  }

  fn false_fallback_values(&mut self, stmt: &Stmt, values: &[Expr], id: &str) -> Option<Vec<Expr>> {
    self.choices.as_ref()?;
    let mut alternatives = None;
    for (index, value) in values.iter().enumerate() {
      if let Some(value) = guard::false_fallback(value) {
        if self
          .choose(stmt, LayoutChoice::FalseFallback(index), id)
          .is_some()
        {
          alternatives.get_or_insert_with(|| values.to_vec())[index] = value;
        }
      }
    }
    alternatives
  }

  fn statement(
    &mut self,
    stmt: &Stmt,
    n: &Node,
    s: &Scope,
    id: &str,
    d: usize,
    local: bool,
  ) -> Result<()> {
    use Expr::*;
    let text = match stmt {
      Stmt::Set(lhs, rhs) => {
        let local = local || self.scoped_initializers.contains(&std::ptr::from_ref(stmt));
        if self.choices.is_some() {
          if let ([target @ (Reg(_) | Up(_) | Global(_) | Field(..))], [value]) =
            (lhs.as_slice(), rhs.as_slice())
          {
            if !local && self.render_fallback_consumer(stmt, value, Some(target), n, s, id, d)? {
              return Ok(());
            }
          }
          if let [value] = rhs.as_slice() {
            if self.render_arithmetic_assignment(stmt, lhs, value, n, s, id, d, local)? {
              return Ok(());
            }
          }
          if let ([Reg(dst)], [value @ Binary(op @ ("or" | "and"), ..)]) =
            (lhs.as_slice(), rhs.as_slice())
          {
            let mut terms = Vec::new();
            logical_terms(value, op, &mut terms);
            if local && self.render_guarded_negation(stmt, *dst, op, &terms, n, s, id, d)? {
              return Ok(());
            }
            let cuts = if local
              && terms.len() > 2
              && has_logical_initializer_boundary(&n.f.code, *dst, op)
            {
              2..terms.len()
            } else if !local
              && matches!(terms.first(), Some(Field(..)))
              && !n.captured.contains(*dst)
              && !s.cells.contains_key(dst)
              && terms[1..].iter().all(|term| !term.reads().contains(*dst))
              && has_field_assignment_boundary(&n.f.code, *dst, op)
            {
              1..2
            } else {
              0..0
            };
            let cuts: Vec<_> = cuts
              .filter(|&cut| {
                self
                  .choose(stmt, LayoutChoice::LogicalAssignmentSplit(cut), id)
                  .is_some()
              })
              .collect();
            if !cuts.is_empty() {
              let name = s.register(*dst)?.read();
              let mut first = 0;
              for end in cuts.into_iter().chain([terms.len()]) {
                let (initial, rest) = if first == 0 {
                  (terms[0].clone(), &terms[1..end])
                } else {
                  (Reg(*dst), &terms[first..end])
                };
                let value = rest
                  .iter()
                  .fold(initial, |left, right| binary(op, left, (*right).clone()));
                let value = self.expr(&value, n, s, id, d)?;
                let declaration = if first == 0 && local { "local " } else { "" };
                self.line(d, &format!("{declaration}{name} = {value}"));
                first = end;
              }
              return Ok(());
            }
            if self.render_logical_value_branches(stmt, *dst, value, n, s, id, d, local)? {
              return Ok(());
            }
          }
        }
        if let ([Field(receiver, key)], [_]) = (lhs.as_slice(), rhs.as_slice()) {
          if matches!(receiver.as_ref(), Call(..) | Method(..) | Table { .. }) {
            if let Some(index) = self.choose(stmt, LayoutChoice::Receiver, id) {
              let mut used = reserved_names(n);
              used.extend(s.regs.iter().chain(s.cells.values()).cloned());
              used.extend(s.up.iter().map(|b| b.name().to_owned()));
              let name = allocate(format!("receiver{}", index + 1), &mut used);
              let receiver = self.expr(receiver, n, s, id, d)?;
              self.line(d, &format!("local {name} = {receiver}"));
              let field = if let Some(name) = self::key(n, key) {
                format!(".{name}")
              } else {
                format!("[{}]", self.expr(key, n, s, id, d)?)
              };
              let value = self.expr(&rhs[0], n, s, id, d)?;
              self.line(d, &format!("{name}{field} = {value}"));
              return Ok(());
            }
          }
        }
        // Lua 5.1 coalesces consecutive ascending local clears into LOADNIL.
        // A parallel assignment clears temporary slots before copying them.
        if !local
          && matches!(rhs.as_slice(), [Nil])
          && matches!(lhs.as_slice(), [Reg(first), _, ..] if lhs.iter().enumerate().all(
            |(offset, target)| matches!(target, Reg(r) if *r == *first + offset && !s.cells.contains_key(r))
          ))
        {
          for target in self.values(lhs, n, s, id, d, true)? {
            self.line(d, &format!("{target} = nil"));
          }
          return Ok(());
        }
        let lhs_text = self.values(lhs, n, s, id, d, true)?.join(", ");
        if let [Closure {
          prototype: i,
          captures: up,
          ..
        }] = &rhs[..]
        {
          // Lua's function declaration grammar accepts only a name or a
          // dotted name. Dynamic keys and cell accesses stay assignments.
          if n.children[*i].can_declare(up, |r| s.cells.contains_key(&r))
            && lhs_text.split('.').all(crate::source::valid_identifier)
          {
            let function =
              self.closure(&n.children[*i], s, &id_for(id, *i), up, d, Some(&lhs_text))?;
            if !self.out.is_empty() && !self.out.ends_with("\n\n") {
              self.out.push('\n')
            }
            if local {
              self.line(d, &format!("local {function}"));
            } else {
              self.line(d, &function);
            }
            return Ok(());
          }
        }
        let alternatives = self.false_fallback_values(stmt, rhs, id);
        let values = alternatives.as_deref().unwrap_or(rhs);
        let rhs_text = self.values(values, n, s, id, d, true)?.join(", ");
        format!(
          "{}{lhs_text} = {rhs_text}",
          if local { "local " } else { "" }
        )
      }
      Stmt::Call { expression, .. } => {
        if self.choices.is_some() {
          if let Some(call) = boolean_call_argument(expression, &n.f.code) {
            if self
              .choose(stmt, LayoutChoice::BooleanCallArgument, id)
              .is_some()
            {
              let result = self.expr(&call, n, s, id, d)?;
              self.line(d, &result);
              return Ok(());
            }
          }
        }
        self.expr(expression, n, s, id, d)?
      }
      Stmt::Break => "break".into(),
      Stmt::Empty => return Ok(()),
      Stmt::Locals(..) => {
        self.line(d, "do");
        self.block(std::slice::from_ref(stmt), n, s, id, d + 1)?;
        "end".into()
      }
      Stmt::Close { slots, .. } => {
        for (r, name) in s.regs.iter().enumerate() {
          if !slots.contains(r) {
            continue;
          }
          if let Some(cell) = s.cells.get(&r) {
            self.line(d, &format!("{cell} = {{{cell}[1]}}"));
          } else {
            self.line(d, &format!("local {name} = {name}"));
          }
        }
        return Ok(());
      }
      Stmt::Return { base, values: v } => {
        if let [value] = v.as_slice() {
          if self.choices.is_some()
            && self.render_fallback_consumer(stmt, value, None, n, s, id, d)?
          {
            return Ok(());
          }
        }
        if let (Some(dst), [value]) = (base, v.as_slice()) {
          if self.choices.is_some() {
            if self.render_returned_array(stmt, *dst, value, n, s, id, d)? {
              return Ok(());
            }
            if let Some(coerced) = whole_boolean(
              value,
              *dst,
              &n.f.code,
              |word| matches!(fields(word), (30, result, 2, ..) if result == *dst),
            ) {
              if self.choose(stmt, LayoutChoice::BooleanReturn, id).is_some() {
                let result = self.expr(&coerced, n, s, id, d)?;
                self.line(d, &format!("return {result}"));
                return Ok(());
              }
            }
          }
          let bound = s.locals.contains(*dst);
          if self.choices.is_some()
            && (bound || matches!(value, Reg(_) | RetainedLocal(_)))
            && !n.captured.contains(*dst)
            && !s.cells.contains_key(dst)
            && return_local_write(&n.f.code, *dst, value)
            && self.choose(stmt, LayoutChoice::ReturnLocal, id).is_some()
          {
            let declaration = if bound { "" } else { "local " };
            let name = s.register(*dst)?.read();
            let value = self.expr(value, n, s, id, d)?;
            self.line(d, &format!("{declaration}{name} = {value}"));
            self.line(d, &format!("return {name}"));
            return Ok(());
          }
        }
        if v.is_empty() {
          "return".into()
        } else {
          let alternatives = self.false_fallback_values(stmt, v, id);
          let values = alternatives.as_deref().unwrap_or(v);
          format!(
            "return {}",
            self.values(values, n, s, id, d, false)?.join(", ")
          )
        }
      }
      Stmt::List(r, offset, v) => {
        self.setlist = true;
        let args = self.values(v, n, s, id, d, false)?.join(", ");
        format!(
          "__lua_setlist({}, {offset}, {args})",
          s.register(*r)?.read()
        )
      }
      Stmt::If(..) | Stmt::ElseIf(..) => {
        if self.choices.is_some() {
          if self.render_guard_local(stmt, n, s, id, d)? {
            return Ok(());
          }
          if self.render_shared_continuation(stmt, n, s, id, d)? {
            return Ok(());
          }
          if let Some((dst, value)) = shared_branch_value(stmt) {
            if self
              .choose(stmt, LayoutChoice::ShortcutAssignment, id)
              .is_some()
            {
              let value = self.expr(&value, n, s, id, d)?;
              let target = s.register(dst)?.read();
              self.line(d, &format!("{target} = {value}"));
              return Ok(());
            }
          }
        }
        let shared = self
          .choices
          .is_some()
          .then(|| shared_guard(stmt))
          .flatten()
          .and_then(|(test, yes, no)| {
            let forward = self.choose(stmt, LayoutChoice::SharedGuard, id).is_some();
            if !no.is_empty()
              && self
                .choose(stmt, LayoutChoice::SharedGuardSwapped, id)
                .is_some()
            {
              Some((invert_guard(test), no, yes))
            } else {
              forward.then_some((test, yes, no))
            }
          });
        let returned = self
          .choices
          .is_some()
          .then(|| guard::shared_return(stmt))
          .flatten()
          .filter(|_| self.choose(stmt, LayoutChoice::SharedReturn, id).is_some());
        let shared = returned.map(|(test, yes)| (test, yes, &[][..])).or(shared);
        let (mut arms, tail) = match &shared {
          Some((test, yes, no)) => (vec![(test, *yes)], *no),
          None => branch_arms(stmt),
        };
        if self.choices.is_some() && shared.is_none() {
          if let Some((test, continuation, exit)) = guard::terminal_break_arm(tail, &n.f.code) {
            if self
              .choose(stmt, LayoutChoice::TerminalBreakElse, id)
              .is_some()
            {
              arms.push((&test, continuation));
              self.write_if(arms.into_iter(), exit, n, s, id, d)?;
              return Ok(());
            }
          }
        }
        self.write_if(arms.into_iter(), tail, n, s, id, d)?;
        return Ok(());
      }
      Stmt::For(r, bounds, body, captures) => {
        let mut vals = self.values(bounds, n, s, id, d, false)?;
        if vals.last().is_some_and(|x| x == "1") {
          vals.pop();
        }
        self.line(d, &format!("for {} = {} do", s.regs[*r], vals.join(", ")));
        let mut inner = s.clone();
        inner.locals |= slot(*r);
        inner.cells.retain(|r, _| !captures.lexical.contains(*r));
        if let Some(cell) = inner.cells.get(r) {
          self.line(d + 1, &format!("{cell}[1] = {}", s.regs[*r]));
        }
        self.block(body, n, &inner, id, d + 1)?;
        "end".into()
      }
      Stmt::Each(r, count, iter, body, captures) => {
        let (vars, mut inner) = s.iterator_bindings(n, *r..r + count, iter, body)?;
        let vals = self.values(iter, n, s, id, d, true)?.join(", ");
        self.line(d, &format!("for {vars} in {vals} do"));
        inner.cells.retain(|r, _| !captures.lexical.contains(*r));
        for i in *r..r + count {
          if let Some(cell) = inner.cells.get(&i) {
            self.line(d + 1, &format!("{cell}[1] = {}", inner.regs[i]));
          }
        }
        self.block(body, n, &inner, id, d + 1)?;
        "end".into()
      }
      Stmt::Repeat(b, cond, _, test_base) => {
        self.line(d, "repeat");
        let test = if let Some(base) = test_base {
          self.repeat_body(b, cond, *base, n, s, id, d + 1)?
        } else {
          self.block(b, n, s, id, d + 1)?;
          self.condition(cond, n, s, id, d)?
        };
        format!("until {test}")
      }
      Stmt::While(setup, Expr::Bool(true), b, Some(scope))
        if setup.is_empty()
          && scope.closes_after_test
          && Self::captured_repeat_condition(b, scope.first_local, false) =>
      {
        self.line(d, "repeat");
        format!("until {}", self.captured_repeat(b, n, s, id, d + 1)?)
      }
      Stmt::While(setup, cond, b, ..) => {
        let mut body = b.as_slice();
        let combined = body.split_first().and_then(|(first, rest)| {
          self.choices.as_ref()?;
          let test = guard::break_condition(first)?;
          let used = cond.reads() | test.reads();
          let (condition, choice) = if setup.is_empty() {
            (
              binary("and", cond.clone(), invert_guard(test)),
              LayoutChoice::LoopHeaderGuard,
            )
          } else {
            (
              binary("or", invert_guard(cond.clone()), test),
              LayoutChoice::SharedLoopBreak,
            )
          };
          // The leading break guard has no intervening statements or
          // bindings. Both source forms short-circuit the same tests.
          (used & !(s.locals | n.cells) == Registers::EMPTY
            && fits_expression(&condition)
            && self.choose(stmt, choice, id).is_some())
          .then_some((condition, rest))
        });
        if setup.is_empty() {
          let condition = if let Some((condition, rest)) = &combined {
            body = rest;
            condition
          } else {
            cond
          };
          let c = self.condition(condition, n, s, id, d)?;
          self.line(d, &format!("while {c} do"));
        } else {
          self.line(d, "while true do");
          self.block(setup, n, s, id, d + 1)?;
          if let Some((test, rest)) = combined {
            let test = self.condition(&test, n, s, id, d + 1)?;
            self.line(d + 1, &format!("if {test} then break end"));
            body = rest;
          } else {
            let c = self.condition(cond, n, s, id, d + 1)?;
            self.line(d + 1, &format!("if not ({c}) then break end"));
          }
        }
        self.block(body, n, s, id, d + 1)?;
        "end".into()
      }
    };
    if text.starts_with('(') {
      self.line(d, &format!("do {text} end"))
    } else {
      self.line(d, &text)
    }
    Ok(())
  }
  fn factories(&mut self, n: &Node, id: &str, parent_uses_blocks: bool) -> Result<()> {
    if n.body.is_none() {
      self.helpers = true;
      let mut bytes = Vec::new();
      prototype(
        n.f,
        id,
        "basic blocks",
        self.layout,
        self.encoding,
        &mut bytes,
      )?;
      self.out.push_str(std::str::from_utf8(&bytes)?);
    } else if parent_uses_blocks {
      let up = (0..n.f.signature[0])
        .map(|i| Binding::Value(format!("__lua_up[{i}][1][__lua_up[{i}][2]]")))
        .collect();
      let scope = self.scope(n, up);
      self.line(0, &format!("functions[\"{id}\"] = function(__lua_up)"));
      self.line(1, &format!("return function({})", params(n, &scope)));
      self.body(n, &scope, id, 2)?;
      self.line(1, "end");
      self.line(0, "end");
    }
    for (i, child) in n.children.iter().enumerate() {
      self.factories(child, &id_for(id, i), n.body.is_none())?
    }
    Ok(())
  }
}
const RESERVED: &[&str] = &[
  "H",
  "functions",
  "__lua_env",
  "__lua_setlist",
  "__lua_select",
  "__lua_up",
  "__captured",
  "__lua_main",
  "arg",
];
fn reserved_names(n: &Node) -> HashSet<String> {
  RESERVED
    .iter()
    .chain(&n.globals)
    .map(|s| (*s).to_owned())
    .collect()
}
fn params(n: &Node, s: &Scope) -> String {
  let mut params = s.regs[..n.f.signature[1] as usize].to_vec();
  if n.f.signature[2] & 2 != 0 {
    params.push("...".into())
  }
  params.join(", ")
}
fn key<'a>(n: &'a Node, k: &Expr) -> Option<&'a str> {
  let Expr::K(i) = k else { return None };
  let Constant::String(s) = n.f.constants.get(*i)? else {
    return None;
  };
  identifier(s)
}
fn precedence(e: &Expr) -> u8 {
  match e {
    Expr::Binary(op, _, _, _) => match *op {
      "or" => 1,
      "and" => 2,
      "==" | "~=" | "<" | "<=" | ">" | ">=" => 3,
      ".." => 4,
      "+" | "-" => 5,
      "*" | "/" | "%" => 6,
      "^" => 8,
      _ => unreachable!(),
    },
    Expr::Unary(..) => 7,
    _ => 9,
  }
}
fn binary_operands(op: &str, prec: u8) -> ((u8, bool), (u8, bool)) {
  let right_assoc = matches!(op, ".." | "^");
  (
    (prec, right_assoc || prec == 3),
    (
      if op == "^" { 7 } else { prec },
      !right_assoc && !matches!(op, "and" | "or"),
    ),
  )
}

fn groups_operand(child: u8, level: u8, group_equal: bool) -> bool {
  child < level || (group_equal && child == level)
}

fn operand(e: &Expr, text: String, level: u8, group_equal: bool) -> String {
  // The VM stores negative numbers as constants. In source the minus is
  // a unary operator, so e.g. a negative base must be grouped before '^'.
  let child = if matches!(e, Expr::K(_)) && text.starts_with('-') {
    7
  } else {
    precedence(e)
  };
  if groups_operand(child, level, group_equal) {
    format!("({text})")
  } else {
    text
  }
}

pub(super) const MAX_EXPRESSION_HEIGHT: usize = 256;

pub(super) fn fits_expression(value: &Expr) -> bool {
  // Lua's subexpr parses a left-associative chain in a loop. Charge only
  // for recursive operands and parentheses, while separately bounding
  // the recursive walks over the IR itself.
  fn fits(value: &Expr, nesting: usize, height: usize) -> bool {
    if nesting > 32 || height == MAX_EXPRESSION_HEIGHT {
      return false;
    }
    let child = |value: &Expr, extra| fits(value, nesting + extra, height + 1);
    let grouped = |value: &Expr, (level, same)| {
      // A negative numeric constant can render as a unary expression.
      let prec = if matches!(value, Expr::K(_)) {
        7
      } else {
        precedence(value)
      };
      usize::from(groups_operand(prec, level, same))
    };
    match value {
      Expr::Binary(op, left, right, _) => {
        let (l, r) = binary_operands(op, precedence(value));
        child(left, grouped(left, l)) && child(right, 1 + grouped(right, r))
      }
      Expr::Unary(_, value) => child(value, 1 + grouped(value, (7, false))),
      Expr::Field(receiver, key) => {
        child(receiver, usize::from(!is_prefix(receiver))) && child(key, 1)
      }
      Expr::Call(receiver, args, _) | Expr::Method(receiver, _, args, _) => {
        child(receiver, usize::from(!is_prefix(receiver)))
          && args.iter().enumerate().all(|(i, arg)| {
            let grouped = i + 1 == args.len()
              && matches!(arg, Expr::Call(..) | Expr::Method(..) | Expr::Varargs);
            child(arg, 1 + usize::from(grouped))
          })
      }
      Expr::Table { fields, .. } => fields.iter().all(|(key, value)| {
        let grouped =
          key.is_none() && matches!(value, Expr::Call(..) | Expr::Method(..) | Expr::Varargs);
        key.as_ref().is_none_or(|key| child(key, 1)) && child(value, 1 + usize::from(grouped))
      }),
      Expr::SingleResult(value) => child(value, 1),
      Expr::Spread(value) | Expr::RetainedLiteral(value) => child(value, 0),
      _ => true,
    }
  }
  fits(value, 1, 0)
}
fn call_result_name(name: &str) -> Option<String> {
  // Keep the verb for predicates, including package APIs such as UI_IsDrawerOpen.
  let (namespace, predicate) = name.split_once('_').unwrap_or(("", name));
  if namespace.bytes().all(|b| b.is_ascii_uppercase())
    && !name.starts_with('_')
    && ["Is", "Has", "Can"].iter().any(|verb| {
      predicate
        .strip_prefix(verb)
        .and_then(|s| s.as_bytes().first())
        .is_some_and(u8::is_ascii_uppercase)
    })
  {
    return Some(if namespace.is_empty() {
      format!("{}{}", predicate[..1].to_ascii_lowercase(), &predicate[1..])
    } else {
      format!("{}{predicate}", namespace.to_ascii_lowercase())
    });
  }
  let suffix = name.strip_prefix("Get")?;
  let capitals = suffix.bytes().take_while(u8::is_ascii_uppercase).count();
  if capitals == 0 {
    return None;
  }
  // Lowercase the initial word or acronym: GetName, GetID, GetUIScale.
  let word = if capitals > 1
    && suffix
      .as_bytes()
      .get(capitals)
      .is_some_and(u8::is_ascii_lowercase)
  {
    capitals - 1
  } else {
    capitals
  };
  Some(format!(
    "{}{}",
    suffix[..word].to_ascii_lowercase(),
    &suffix[word..]
  ))
}
// Use a call or field as a hint only when every surviving assignment to
// this slot agrees. Reused VM slots otherwise keep a neutral name.
fn infer_names(n: &Node, body: &[Stmt], hints: &mut HashMap<usize, Option<String>>) {
  fn record(hints: &mut HashMap<usize, Option<String>>, r: usize, hint: Option<String>) {
    hints
      .entry(r)
      .and_modify(|old| {
        if *old != hint {
          *old = None
        }
      })
      .or_insert(hint);
  }
  for stmt in body {
    match stmt {
      Stmt::Set(to, v) => {
        for (i, lhs) in to.iter().enumerate() {
          if let Expr::Reg(r) = lhs {
            let hint = match v.get(i) {
              Some(Expr::Call(f, _, _)) => match f.as_ref() {
                Expr::Global(k) => global_name(n.f, *k).and_then(call_result_name),
                Expr::Field(_, k) => key(n, k).and_then(call_result_name),
                _ => None,
              },
              Some(Expr::Method(_, name, _, _)) => call_result_name(name),
              Some(Expr::Field(_, k)) => key(n, k).map(str::to_owned),
              _ => None,
            };
            record(hints, *r, hint);
          }
        }
      }
      Stmt::For(r, _, b, _) => {
        record(hints, *r, Some("index".into()));
        infer_names(n, b, hints)
      }
      Stmt::Each(r, count, _, b, _) => {
        for i in *r..r + count {
          record(hints, i, None);
        }
        infer_names(n, b, hints)
      }
      Stmt::Repeat(b, _, ..) | Stmt::Locals(_, b, ..) => infer_names(n, b, hints),
      Stmt::If(_, a, b) | Stmt::While(a, _, b, ..) => {
        infer_names(n, a, hints);
        infer_names(n, b, hints)
      }
      Stmt::ElseIf(arms, tail) => {
        for (_, b) in arms {
          infer_names(n, b, hints);
        }
        infer_names(n, tail, hints);
      }
      _ => {}
    }
  }
}
fn is_prefix(e: &Expr) -> bool {
  matches!(
    e,
    Expr::Global(_)
      | Expr::Reg(_)
      | Expr::RetainedLocal(_)
      | Expr::Up(_)
      | Expr::Call(..)
      | Expr::Method(..)
      | Expr::Field(..)
  )
}
fn prefix(e: &Expr, s: String) -> String {
  if is_prefix(e) {
    s
  } else {
    format!("({s})")
  }
}
pub fn write_chunk(c: &Chunk, out: &mut impl Write, optimization: OptimizationLevel) -> Result<()> {
  let root = Node::lift(&c.main, optimization);
  write_node(c.layout, &root, out, None).map(|_| ())
}

pub(super) fn write_node(
  layout: Layout,
  root: &Node,
  out: &mut impl Write,
  selected: Option<&[RenderSite]>,
) -> Result<Vec<RenderChoice>> {
  let mut r = Render {
    layout,
    encoding: TextEncoding::infer(root.f),
    out: String::new(),
    helpers: false,
    env: false,
    setlist: false,
    legacy_args: false,
    choices: selected.map(|selected| RenderChoices {
      selected,
      sites: Vec::new(),
    }),
    scoped_initializers: Vec::new(),
  };
  r.factories(root, "0", false)?;
  let factories = std::mem::take(&mut r.out);
  if root.body.is_some() {
    let mut taken = reserved_names(root);
    let up = (0..root.f.signature[0])
      .map(|i| allocate(format!("upvalue{}", i + 1), &mut taken))
      .collect::<Vec<_>>();
    let scope = r.scope(root, up.iter().cloned().map(Binding::Value).collect());
    if !up.is_empty() {
      r.line(0, &format!("local {}", up.join(", ")))
    }
    if r.helpers || root.f.signature[1] > 0 {
      r.line(
        0,
        &format!("local function __lua_main({})", params(root, &scope)),
      );
      r.body(root, &scope, "0", 1)?;
      r.line(0, "end");
      if !r.helpers {
        r.line(0, "return __lua_main(...)")
      }
    } else {
      r.body(root, &scope, "0", 0)?;
    }
  } else {
    r.env = true;
    let cells = (0..root.f.signature[0])
      .map(|i| format!("[{i}] = {{{{}}, 1}}"))
      .collect::<Vec<_>>()
      .join(", ");
    r.line(
      0,
      &format!("return H.closure(\"0\", {{{cells}}}, __lua_env(1))(...)"),
    );
  }
  writeln!(out, "-- Reconstructed Lua 5.1 source.")?;
  if r.legacy_args {
    writeln!(out, "local __lua_select = select")?;
  }
  if r.env || r.helpers {
    writeln!(out, "local __lua_env = getfenv")?
  }
  if r.setlist {
    out.write_all(
      br##"local __lua_setlist
do
  local rawset, select = rawset, select
  function __lua_setlist(t, offset, ...)
    for i = select("#", ...), 1, -1 do rawset(t, offset + i, (select(i, ...))) end
  end
end
"##,
    )?;
  }
  if r.helpers {
    writeln!(out, "local functions, H = {{}}, {{}}")?;
    if root.body.is_some() {
      out.write_all(r.out.as_bytes())?;
      r.out.clear();
      r.line(0, "return __lua_main(...)");
    }
    out.write_all(factories.as_bytes())?;
    // Isolate helper locals from package globals such as 'type' and 'unpack'.
    writeln!(out, "do")?;
    out.write_all(include_bytes!("source_runtime.lua"))?;
    writeln!(out, "end\n")?;
  }
  out.write_all(r.out.as_bytes())?;
  Ok(r.choices.map_or_else(Vec::new, |choices| choices.sites))
}

//! Plan lexical scope exits where the bytecode reuses the released slots.

mod iteration_scopes;

use super::{
  block, branch_arms, guard, loop_scopes, register_or_constant, LayoutChoice, RegisterFrame,
};
use crate::bytecode::fields;
use crate::ir::{Expr, LocalScopeEnd, Node, Stmt};
use crate::pass::Plan;
use crate::registers::{range, slot, Registers};
use anyhow::{Context, Result};
use std::ops::Range;

pub(super) struct ScopeExits<'a> {
  pub steps: Vec<Step<'a>>,
  pub exits: Vec<Exit>,
}

pub(super) enum LocalBlock<'a> {
  Reordered {
    earlier: Registers,
    prefix: &'a [Stmt],
    suffix: &'a [Stmt],
  },
  InitializedGuard {
    guard: block::Guard<'a>,
    rest: &'a [Stmt],
  },
  Shortened(ScopeExits<'a>),
  Deferred(usize),
}

pub(super) struct PlanLocalBlock<'stmt, 'context, 'code> {
  pub statement: &'stmt Stmt,
  pub node: &'context Node<'code>,
  pub frame: &'context RegisterFrame,
}

impl<'stmt, Choose: FnMut(&Stmt, LayoutChoice) -> bool> Plan<Choose>
  for PlanLocalBlock<'stmt, '_, '_>
{
  type Output = Result<Option<LocalBlock<'stmt>>>;

  fn plan(&self, mut choose: Choose) -> Self::Output {
    let Self {
      statement,
      node: n,
      frame,
    } = *self;
    let Stmt::Locals(bindings, body, _) = statement else {
      return Ok(None);
    };
    if let Some((earlier, nested, start)) = earlier_nested_locals(body, *bindings) {
      if choose(statement, LayoutChoice::NestedDeclarationOrder) {
        let (prefix, suffix) = nested.split_at(start);
        return Ok(Some(LocalBlock::Reordered {
          earlier,
          prefix,
          suffix,
        }));
      }
    }
    if let Some((first, rest)) = body.split_first() {
      if let Some(guard) =
        block::initialized_guard(first, *bindings, n, frame, |choice| choose(first, choice))
      {
        return Ok(Some(LocalBlock::InitializedGuard { guard, rest }));
      }
    }
    let outer = frame.locals | n.cells;
    let steps = block_steps(std::slice::from_ref(statement), outer | n.captured);
    if let Some(plan) = select_exits(steps, n, outer, LayoutChoice::ShortenScope, &mut choose)? {
      return Ok(Some(LocalBlock::Shortened(plan)));
    }
    Ok(
      deferred_initializer(body, *bindings, n)
        .filter(|_| choose(statement, LayoutChoice::DeferLocals))
        .map(LocalBlock::Deferred),
    )
  }
}

pub(super) struct PlanPrototypeEntry<'stmt, 'context, 'code> {
  pub body: &'stmt [Stmt],
  pub node: &'context Node<'code>,
  pub locals: Registers,
  pub iteration_scopes: bool,
}

impl<'stmt, Choose: FnMut(&Stmt, LayoutChoice) -> bool> Plan<Choose>
  for PlanPrototypeEntry<'stmt, '_, '_>
{
  type Output = Result<(Registers, Option<ScopeExits<'stmt>>)>;

  fn plan(&self, mut choose: Choose) -> Self::Output {
    let Self {
      body,
      node: n,
      locals,
      iteration_scopes,
    } = *self;
    let mut entry = n.entry_locals;
    if let Some(slots) = entry_return_locals(body, n, locals | entry) {
      if choose(&body[0], LayoutChoice::EntryReturnLocals) {
        entry |= slots;
      }
    }
    let outer = locals | n.cells;
    if iteration_scopes {
      if let Some(steps) =
        (iteration_scopes::PlanIterationScopes { entry, outer }).plan((body, &mut choose))
      {
        let plan = select_exits(
          steps,
          n,
          outer,
          LayoutChoice::ShortenIterationScope,
          &mut choose,
        )?;
        if plan.is_some() {
          return Ok((entry, plan));
        }
      }
    }
    let steps = prototype_steps(body, entry, outer, |_, needed| DeclarationPlan::new(needed));
    let plan = select_exits(steps, n, outer, LayoutChoice::ShortenScope, choose)?;
    Ok((entry, plan))
  }
}

fn select_exits<'a>(
  steps: Vec<Step<'a>>,
  n: &Node,
  outer: Registers,
  layout: impl Fn(usize) -> LayoutChoice,
  mut choose: impl FnMut(&Stmt, LayoutChoice) -> bool,
) -> Result<Option<ScopeExits<'a>>> {
  let mut selected = Vec::new();
  let mut last_end = 0;
  for exit in exits(&steps, outer, n) {
    let anchor = steps[exit.body.end]
      .statement
      .context("scope exit without a following statement")?;
    if choose(anchor, layout(exit.base)) && last_end <= exit.body.start {
      last_end = exit.body.end;
      selected.push(exit);
    }
  }
  Ok((!selected.is_empty()).then_some(ScopeExits {
    steps,
    exits: selected,
  }))
}

pub(super) fn local_initializers(
  body: &[Stmt],
  slots: Registers,
  n: &Node,
  choose: impl FnOnce(&Stmt, LayoutChoice) -> bool,
) -> usize {
  let Some(first) = body.first() else { return 0 };
  if first.local_initializer() == Some(slots) && n.can_initialize(first, slots) {
    return 1;
  }
  if let Some(initializers) = sequential_literal_initializers(body, slots) {
    return initializers;
  }
  sequential_call_initializers(body, slots)
    .filter(|_| choose(first, LayoutChoice::SequentialCallInitializers))
    .map_or(0, <[Stmt]>::len)
}

fn sequential_literal_initializers(body: &[Stmt], bindings: Registers) -> Option<usize> {
  let count = bindings.count();
  let initializers = body.get(..count)?;
  let first = bindings.iter().next()?;
  (bindings == range(first, first + count)
    && initializers
      .iter()
      .zip(first..first + count)
      .all(|(stmt, slot)| stmt.literal_initializer() == Some(slot)))
  .then_some(count)
}

pub(super) enum ScopeStep<'a> {
  Guard(block::Guard<'a>),
  Statement {
    statement: Option<&'a Stmt>,
    inline: bool,
  },
}

impl Step<'_> {
  pub fn plan<'a>(
    &'a self,
    n: &Node,
    frame: &RegisterFrame,
    retired: Registers,
    choose: impl FnMut(&Stmt, LayoutChoice) -> bool,
  ) -> (Registers, ScopeStep<'a>) {
    let bindings = self.bindings
      | self
        .statement
        .map_or(Registers::EMPTY, |stmt| stmt.free_registers() & retired);
    let mut choose = choose;
    if let Some(stmt) = self.statement {
      if let Some(guard) =
        block::initialized_guard(stmt, bindings, n, frame, |choice| choose(stmt, choice))
      {
        return (bindings, ScopeStep::Guard(guard));
      }
    }
    let inline = self
      .statement
      .is_some_and(|stmt| n.can_initialize(stmt, bindings));
    (
      bindings,
      ScopeStep::Statement {
        statement: self.statement,
        inline,
      },
    )
  }
}

/// The declarations in this statement's enclosing block and the
/// initializers that introduce their own nested bindings.
pub(super) struct DeclarationPlan {
  pub slots: Registers,
  pub initializers: Vec<*const Stmt>,
}

impl DeclarationPlan {
  pub fn new(slots: Registers) -> Self {
    Self {
      slots,
      initializers: Vec::new(),
    }
  }

  fn place(&mut self, slots: Registers, initializers: Vec<*const Stmt>) {
    self.slots &= !slots;
    self.initializers.extend(initializers);
  }
}

/// Later branches may continue a register's lifetime in distinct bindings.
#[derive(Default)]
pub(super) struct PendingDeclarations {
  rebindings: Vec<BranchRebinding>,
}

pub(super) struct PlanDeclarations<'stmt> {
  pub statement: &'stmt Stmt,
  pub following: &'stmt [Stmt],
  pub index: usize,
  pub needed: Registers,
  pub register_count: usize,
}

impl<Choose: FnMut(LayoutChoice) -> bool> Plan<(&mut PendingDeclarations, Choose)>
  for PlanDeclarations<'_>
{
  type Output = DeclarationPlan;

  fn plan(&self, (pending, mut select): (&mut PendingDeclarations, Choose)) -> Self::Output {
    let Self {
      statement,
      following,
      index,
      needed,
      register_count,
    } = *self;
    let mut plan = DeclarationPlan::new(needed);
    pending.rebindings.retain(|binding| {
      if binding.index == index {
        plan.slots &= !binding.slots;
        plan.initializers.extend(&binding.initializers);
        false
      } else {
        true
      }
    });
    for (find, choice) in [
      (
        reused_locals as fn(&Stmt, &[Stmt], Registers) -> _,
        LayoutChoice::ReuseLocals,
      ),
      (branch_locals, LayoutChoice::BranchLocals),
      (iteration_locals, LayoutChoice::IterationLocals),
    ] {
      if let Some((slots, initializers)) = find(statement, following, plan.slots) {
        if select(choice) {
          plan.place(slots, initializers);
        }
      }
    }
    let candidates = plan.slots;
    for dst in (0..register_count).filter(|&dst| candidates.contains(dst)) {
      let binding = slot(dst);
      if let Some((initializers, mut later)) = branch_rebindings(statement, following, binding) {
        if select(LayoutChoice::RebindBranchLocal(dst)) {
          plan.place(binding, initializers);
          for binding in &mut later {
            binding.index += index + 1;
          }
          pending.rebindings.extend(later);
        }
      }
    }
    plan
  }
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
    return scope_rebindings(body, rebound);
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
  let available = needed & !used_outside;
  scoped_initializers(
    arms.into_iter().map(|(_, arm)| arm).chain([tail]),
    available,
  )
  // An arm can already contain a scope for its earlier declarations.
  // Follow those scopes to find initializers for the remaining slots.
  .or_else(|| scope_rebindings(std::slice::from_ref(stmt), available))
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

pub(super) struct Step<'a> {
  pub bindings: Registers,
  pub statement: Option<&'a Stmt>,
  pub initializers: Vec<*const Stmt>,
}

fn entry_return_locals(body: &[Stmt], n: &Node, declared: Registers) -> Option<Registers> {
  let first_free = declared.count();
  if n.f.signature[2] != 0
    || n.cells != Registers::EMPTY
    || declared != Registers::below(first_free)
    || !matches!(body.first(), Some(Stmt::If(..)))
  {
    return None;
  }

  let base = body
    .iter()
    .take_while(|stmt| stmt.free_registers() & !declared == Registers::EMPTY)
    .find_map(|stmt| {
      let Stmt::If(_, yes, no) = stmt else {
        return None;
      };
      [(yes, no), (no, yes)].into_iter().find_map(|(arm, other)| {
        let [Stmt::Return {
          base: Some(base),
          values,
        }] = arm.as_slice()
        else {
          return None;
        };
        (other.is_empty()
          && matches!(
            values.as_slice(),
            [Expr::Binary("+" | "-" | "*" | "/" | "%" | "^", ..)]
          ))
        .then_some(*base)
      })
    })?;
  let slots = range(first_free, base);
  if slots == Registers::EMPTY || slots & n.captured != Registers::EMPTY {
    return None;
  }
  let first_use = body
    .iter()
    .find(|stmt| stmt.free_registers() & !declared != Registers::EMPTY)?;
  let needed = first_use.free_registers() & !declared;
  // The guarded return already computes into a higher temporary. A later
  // assignment into both existing and new locals would otherwise trigger
  // a nil declaration at that point, after the original slot reservation.
  matches!(first_use, Stmt::Set(targets, _)
    if slots == needed && targets.iter().any(|target| matches!(target,
      Expr::Reg(r) | Expr::RetainedLocal(r) if declared.contains(*r))))
  .then_some(slots)
}

fn prototype_steps(
  body: &[Stmt],
  entry: Registers,
  outer: Registers,
  mut plan: impl FnMut(usize, Registers) -> DeclarationPlan,
) -> Vec<Step<'_>> {
  let mut bound = outer | entry;
  let entry = (entry != Registers::EMPTY).then_some(Step {
    bindings: entry,
    statement: None,
    initializers: Vec::new(),
  });
  entry
    .into_iter()
    .chain(body.iter().enumerate().map(|(index, stmt)| {
      let declaration = plan(index, stmt.free_registers() & !bound);
      bound |= declaration.slots;
      Step {
        bindings: declaration.slots,
        statement: Some(stmt),
        initializers: declaration.initializers,
      }
    }))
    .collect()
}

fn block_steps(body: &[Stmt], outer: Registers) -> Vec<Step<'_>> {
  let mut steps = Vec::new();
  for (slots, mut body) in loop_scopes(body, outer) {
    if slots != Registers::EMPTY {
      let mut statement = None;
      if let Some((first, rest)) = body.split_first() {
        if first.local_initializer() == Some(slots) {
          statement = Some(first);
          body = rest;
        }
      }
      steps.push(Step {
        bindings: slots,
        statement,
        initializers: Vec::new(),
      });
    }
    steps.extend(body.iter().map(|stmt| Step {
      bindings: Registers::EMPTY,
      statement: Some(stmt),
      initializers: Vec::new(),
    }));
  }
  steps
}

pub(super) struct Exit {
  pub body: Range<usize>,
  pub released: Registers,
  pub base: usize,
}

fn allocation(stmt: &Stmt) -> Option<usize> {
  match stmt {
    Stmt::Call { base, .. } => Some(*base),
    Stmt::For(first, ..) | Stmt::Each(first, ..) => first.checked_sub(3),
    Stmt::Set(to, from) => {
      if !matches!(
        to.as_slice(),
        [Expr::Reg(_)] | [Expr::Up(_)] | [Expr::Global(_)]
      ) {
        return None;
      }
      match from.as_slice() {
        [Expr::Call(_, _, base) | Expr::Method(_, _, _, base) | Expr::Table { base, .. }] => {
          Some(*base)
        }
        _ => None,
      }
    }
    Stmt::Return {
      base: Some(base),
      values,
    } if values.len() > 1
      || matches!(values.as_slice(), [Expr::Spread(_)])
      || matches!(values.as_slice(), [Expr::Call(_, _, call) | Expr::Method(_, _, _, call)]
        if call == base) =>
    {
      Some(*base)
    }
    _ => None,
  }
}

fn prepared_test(mut test: &Expr, n: &Node) -> Registers {
  while let Expr::Binary("and" | "or", first, ..) = test {
    test = first;
  }
  guard::Operand::from_test(test, false, n).map_or(Registers::EMPTY, |operand| {
    operand.prepared_slots(&n.f.code)
  })
}

fn loaded_from(word: u32, value: &Expr) -> Option<usize> {
  match (fields(word), value) {
    ((4, dst, b, ..), Expr::Up(up)) if b == *up => Some(dst),
    ((5, dst, _, _, k), Expr::Global(global)) if k == *global => Some(dst),
    _ => None,
  }
}

fn store_allocations(target: &Expr, value: &Expr, code: &[u32]) -> Registers {
  let Expr::Field(receiver, key) = target else {
    return Registers::EMPTY;
  };
  let Some(key) = register_or_constant(key) else {
    return Registers::EMPTY;
  };
  // The compiler loads a field store's receiver before its closure, and
  // closure capture descriptors appear between CLOSURE and SETTABLE.
  match (receiver.as_ref(), value) {
    (Expr::Reg(receiver), Expr::Up(_) | Expr::Global(_)) => code
      .windows(2)
      .filter_map(|pair| {
        let dst = loaded_from(pair[0], value)?;
        matches!(fields(pair[1]), (9, a, b, c, _) if a == *receiver && b == key && c == dst)
          .then_some(dst)
      })
      .fold(Registers::EMPTY, |found, dst| found | slot(dst)),
    (
      Expr::Up(_) | Expr::Global(_),
      Expr::Closure {
        prototype,
        captures,
        ..
      },
    ) => code
      .windows(captures.len() + 3)
      .filter_map(|words| {
        let dst = loaded_from(words[0], receiver)?;
        (matches!(fields(words[1]), (36, a, _, _, bx) if a == dst + 1 && bx == *prototype)
          && matches!(fields(words[words.len() - 1]), (9, a, b, c, _) if a == dst && b == key && c == dst + 1))
          .then_some(dst)
      })
      .fold(Registers::EMPTY, |found, dst| found | slot(dst)),
    _ => Registers::EMPTY,
  }
}

fn allocations(stmt: &Stmt, n: &Node) -> Registers {
  if let Some(base) = allocation(stmt) {
    return slot(base);
  }
  match stmt {
    Stmt::If(test, ..) => prepared_test(test, n),
    Stmt::Set(to, from) => match (to.as_slice(), from.as_slice()) {
      ([Expr::Reg(_) | Expr::Up(_) | Expr::Global(_)], [test @ Expr::Binary("and" | "or", ..)]) => {
        prepared_test(test, n)
      }
      ([target], [value]) => store_allocations(target, value, &n.f.code),
      _ => Registers::EMPTY,
    },
    _ => Registers::EMPTY,
  }
}

fn deferred_initializer(body: &[Stmt], bindings: Registers, n: &Node) -> Option<usize> {
  let first_use = body
    .iter()
    .position(|stmt| stmt.free_registers() & bindings != Registers::EMPTY)?;
  if body[first_use].local_initializer() != Some(bindings) {
    return None;
  }
  // At least one earlier expression actually uses a slot this declaration
  // would reserve. Its original allocation is evidence of a later binding.
  body[..first_use]
    .iter()
    .any(|stmt| allocations(stmt, n) & bindings != Registers::EMPTY)
    .then_some(first_use)
}

fn sequential_call_initializers(body: &[Stmt], bindings: Registers) -> Option<&[Stmt]> {
  let count = bindings.count();
  if count < 2 {
    return None;
  }
  let initializers = body.get(..count)?;
  let first = (0..256).find(|&slot| bindings.contains(slot))?;
  // Each call uses the next free slot as its result and only reads
  // bindings already available when that declaration begins.
  (bindings == range(first, first + count)
    && initializers.iter().zip(first..first + count).all(|(stmt, slot)| {
      matches!(stmt, Stmt::Set(to, from)
        if to.as_slice() == [Expr::Reg(slot)]
          && matches!(from.as_slice(), [value @ (Expr::Call(_, _, base) | Expr::Method(_, _, _, base))]
            if *base == slot && value.reads() & !Registers::below(slot) == Registers::EMPTY))
    }))
  .then_some(initializers)
}

fn earlier_nested_locals(
  body: &[Stmt],
  bindings: Registers,
) -> Option<(Registers, &[Stmt], usize)> {
  let [Stmt::Locals(earlier, nested, _)] = body else {
    return None;
  };
  let first = (0..256).find(|&reg| bindings.contains(reg))?;
  if *earlier & !Registers::below(first) != Registers::EMPTY
    || nested.first()?.local_initializer() != Some(*earlier)
  {
    return None;
  }
  // The two scopes end together. The inner declaration can supply the
  // lower slots before the outer binding is initialized or captured.
  let start = nested
    .iter()
    .position(|stmt| stmt.free_registers() & bindings != Registers::EMPTY)?;
  (start > 0 && nested[start].local_initializer() == Some(bindings))
    .then_some((*earlier, nested, start))
}

struct BranchRebinding {
  pub index: usize,
  pub slots: Registers,
  pub initializers: Vec<*const Stmt>,
}

fn branch_initializer_sites(stmt: &Stmt, binding: Registers, sites: &mut Vec<*const Stmt>) -> bool {
  let (arms, tail) = branch_arms(stmt);
  !arms.is_empty()
    && arms
      .iter()
      .all(|(test, _)| test.reads() & binding == Registers::EMPTY)
    && arms
      .into_iter()
      .map(|(_, arm)| arm)
      .chain([tail])
      .all(|arm| lexical_initializer_sites(arm, binding, sites))
}

fn lexical_initializer_sites(
  body: &[Stmt],
  binding: Registers,
  sites: &mut Vec<*const Stmt>,
) -> bool {
  for stmt in body {
    if stmt.free_registers() & binding == Registers::EMPTY {
      continue;
    }
    if stmt.local_initializer() == Some(binding) {
      sites.push(std::ptr::from_ref(stmt));
      return true;
    }
    // A conditional can use its own local. Another use after that
    // conditional must initialize a new binding before reading it.
    let initialized = match stmt {
      Stmt::Locals(_, body, _) => lexical_initializer_sites(body, binding, sites),
      _ => branch_initializer_sites(stmt, binding, sites),
    };
    if !initialized {
      return false;
    }
  }
  true
}

fn branch_rebindings(
  stmt: &Stmt,
  following: &[Stmt],
  binding: Registers,
) -> Option<(Vec<*const Stmt>, Vec<BranchRebinding>)> {
  let mut initializers = Vec::new();
  if !branch_initializer_sites(stmt, binding, &mut initializers) {
    return None;
  }
  let mut later = Vec::new();
  for (index, branch) in following.iter().enumerate() {
    if branch.free_registers() & binding == Registers::EMPTY {
      continue;
    }
    // A direct initializer introduces a local for the rest of the
    // enclosing block through the renderer's ordinary declaration path.
    if branch.local_initializer() == Some(binding) {
      return (!initializers.is_empty()).then_some((initializers, later));
    }
    let mut sites = Vec::new();
    if !branch_initializer_sites(branch, binding, &mut sites) {
      return None;
    }
    later.push(BranchRebinding {
      index,
      slots: binding,
      initializers: sites,
    });
  }
  (!later.is_empty()).then_some((initializers, later))
}

fn scope_rebindings(body: &[Stmt], candidates: Registers) -> Option<(Registers, Vec<*const Stmt>)> {
  let mut bindings = Registers::EMPTY;
  let mut initializers = Vec::new();
  for register in (0..256).filter(|&register| candidates.contains(register)) {
    let binding = slot(register);
    let start = initializers.len();
    if lexical_initializer_sites(body, binding, &mut initializers) && initializers.len() > start {
      bindings |= binding;
    } else {
      initializers.truncate(start);
    }
  }
  (!initializers.is_empty()).then_some((bindings, initializers))
}

fn iteration_locals(
  stmt: &Stmt,
  following: &[Stmt],
  needed: Registers,
) -> Option<(Registers, Vec<*const Stmt>)> {
  if needed == Registers::EMPTY {
    return None;
  }
  let (body, occupied) = iteration_body(stmt)?;
  let occupied = following
    .iter()
    .fold(occupied, |used, stmt| used | stmt.free_registers());
  // Every use must follow an initializer inside the iteration or one
  // of its own branches.
  scope_rebindings(body, needed & !occupied)
}

fn iteration_body(stmt: &Stmt) -> Option<(&[Stmt], Registers)> {
  let (first_free, bounds, body) = match stmt {
    Stmt::For(first, bounds, body, _) => (first + 1, bounds, body),
    Stmt::Each(first, count, bounds, body, _) => (first + count, bounds, body),
    _ => return None,
  };
  let occupied = bounds
    .iter()
    .fold(Registers::below(first_free), |used, value| {
      used | value.reads()
    });
  Some((body, occupied))
}

pub(super) fn while_assignment<'a>(
  stmt: &'a Stmt,
  register: usize,
  code: &[u32],
) -> Option<(&'a Expr, &'a [Stmt])> {
  let Stmt::While(setup, condition, body, None) = stmt else {
    return None;
  };
  let [Stmt::Locals(slots, body, LocalScopeEnd::Inferred)] = body.as_slice() else {
    return None;
  };
  let Some(Stmt::Set(to, from)) = body.first() else {
    return None;
  };
  let ([Expr::Reg(dst)], [call @ (Expr::Call(_, _, base) | Expr::Method(_, _, _, base))]) =
    (to.as_slice(), from.as_slice())
  else {
    return None;
  };
  if !setup.is_empty()
    || *slots != slot(register)
    || condition.reads().contains(register)
    || *dst != register
    || *base != register + 1
    || call.reads().contains(register)
  {
    return None;
  }
  // The call produces a result above the tested local, then assigns
  // back to it. A new iteration local would use the lower call base.
  code
    .windows(2)
    .any(|pair| {
      matches!(fields(pair[0]), (28, base, _, 2, _) if base == register + 1)
        && matches!(fields(pair[1]), (0, dst, src, ..) if dst == register && src == register + 1)
    })
    .then_some((condition, body))
}

fn rebound_before_read(body: &[Step<'_>], mut released: Registers) -> bool {
  for step in body {
    released &= !step.bindings;
    let Some(stmt) = step.statement else { continue };
    let used = stmt.free_registers() & released;
    if used != Registers::EMPTY {
      // A fresh declaration can reuse a released slot. Only an entire
      // initializer can become local, since Lua cannot declare part of
      // a parallel assignment.
      if step.bindings != Registers::EMPTY || stmt.local_initializer() != Some(used) {
        return false;
      }
      released &= !used;
    }
    if released == Registers::EMPTY {
      break;
    }
  }
  true
}

fn exits<'a>(
  steps: &'a [Step<'_>],
  outer: Registers,
  n: &'a Node<'_>,
) -> impl Iterator<Item = Exit> + 'a {
  let mut bound = outer;
  let mut last_declaration = 0;
  steps.iter().enumerate().flat_map(move |(end, step)| {
    let before = bound;
    bound |= step.bindings;
    if step.bindings != Registers::EMPTY {
      last_declaration = end + 1;
    }
    let candidates = step
      .statement
      .filter(|_| before & !outer != Registers::EMPTY)
      .map_or(Registers::EMPTY, |stmt| allocations(stmt, n) & before);
    let latest = last_declaration.min(end);
    (0..usize::from(n.f.signature[3])).filter_map(move |base| {
      if !candidates.contains(base) {
        return None;
      }
      let released = before & !Registers::below(base);
      if released & outer != Registers::EMPTY {
        return None;
      }
      let start = steps[..latest]
        .iter()
        .position(|step| step.bindings & released != Registers::EMPTY)?;
      if steps[start..end].iter().any(|step| {
        step.bindings & !released != Registers::EMPTY
          || step.statement.is_some_and(|stmt| {
            // A new binding may reuse a slot that a later closure captures.
            // Only captures made during this binding's lifetime keep it live.
            crate::simplify::captures(std::slice::from_ref(stmt)) & released != Registers::EMPTY
          })
      }) || !rebound_before_read(&steps[end..], released)
      {
        return None;
      }
      Some(Exit {
        body: start..end,
        released,
        base,
      })
    })
  })
}

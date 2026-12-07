//! Lift a function and its children, then recover lexical scope and entry locals.

use super::{closed_slots, global_name, names, Expr, Lift, Node, Stmt};
use crate::bytecode::fields;
use crate::bytecode::InstructionGraph;
use crate::func::Function;
use crate::registers::{range, slot, Registers};
use crate::source::OptimizationLevel;
use crate::structure::{recover_loop_regions, ControlFlowGraph};
use std::collections::HashSet;
use Expr::Reg;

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
      if let Some(blocks) = ControlFlowGraph::for_regions(&lift.graph) {
        lift.loop_regions = recover_loop_regions(&blocks);
        lift.blocks = Some(blocks);
      }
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

pub(super) fn entry_local_slots(f: &Function, optimization: OptimizationLevel) -> Registers {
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
    && InstructionGraph::new(f).stays_in_prefix(f.code.len() - 1);
  if !explicit {
    body.pop();
  }
}

pub(super) fn entry_method_setup(f: &Function, incoming: usize) -> Option<usize> {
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

//! Reconstruct short-circuit expressions that return the selected Lua value.
use super::guards::invert_guard;
use super::{
  binary, boolean, entry_method_setup, negate, regs, retain_local_operand, Expr, Lift,
  LocalScopeEnd, OptimizationLevel, Stmt,
};
use crate::bytecode::fields;
use crate::func::boolean::literal_boolean_tail;
use crate::registers::{range, slot, Registers};

pub(super) fn value_instruction(word: u32) -> bool {
  let (op, _, b, c, _) = fields(word);
  matches!(op, 0 | 1 | 3..=6 | 10..=21)
    || op == 2 && c == 0
    || op == 28 && matches!(c, 0 | 2)
    || op == 37 && matches!(b, 0 | 2)
}

// A false fallback can normalize nil or false. Every truthy result must
// already be true, since the original bytecode writes a boolean literal.
fn truthy_result_is_true(value: &Expr) -> bool {
  match value {
    Expr::Binary("and", _, right, _) => truthy_result_is_true(right),
    Expr::Binary("or", left, right, _) => {
      truthy_result_is_true(left) && truthy_result_is_true(right)
    }
    _ => value.is_boolean(),
  }
}

impl Lift<'_> {
  pub(super) fn scoped_field_assignment(
    &self,
    pc: usize,
    end: usize,
    first: usize,
    last: usize,
  ) -> Option<(usize, [Stmt; 2])> {
    let count = last.checked_sub(first)? + 1;
    let receiver = last + 1;
    let limit = usize::from(self.f.signature[3]);
    let (op, loaded, index, _, constant) = self.ins(pc + 1)?;
    let source = match op {
      4 if index < usize::from(self.f.signature[0]) => Expr::Up(index),
      5 if constant < self.f.constants.len() => Expr::Global(constant),
      _ => return None,
    };
    let copies = pc + 2 + count;
    let after = copies + count - 1;
    if count < 2 || loaded != receiver || receiver + count > limit || after > end {
      return None;
    }

    // Each field is evaluated into a temporary above the receiver, except
    // the last field, which can write directly into its destination.
    let values = (0..count)
      .map(|offset| {
        let (6, dst, table, key, _) = self.ins(pc + 2 + offset)? else {
          return None;
        };
        let expected = if offset + 1 == count {
          last
        } else {
          receiver + 1 + offset
        };
        let constant = key.checked_sub(256)?;
        (dst == expected && table == receiver && constant < self.f.constants.len()).then(|| {
          Expr::Field(
            Box::new(Expr::RetainedLocal(receiver)),
            Box::new(Expr::K(constant)),
          )
        })
      })
      .collect::<Option<Vec<_>>>()?;
    if !(first..last).rev().enumerate().all(|(offset, dst)| {
      matches!(self.ins(copies + offset), Some((0, to, from, ..))
        if to == dst && from == receiver + 1 + dst - first)
    }) || self.live_at(after).contains(receiver)
      || self.captured_at(pc) & range(first, receiver + count) != Registers::EMPTY
      || self.has_external_entry(pc, after)
    {
      return None;
    }

    let reserve = Stmt::Set(
      regs(first, count),
      vec![Expr::RetainedLiteral(Box::new(Expr::Nil))],
    );
    let statements = vec![
      Stmt::Set(vec![Expr::Reg(receiver)], vec![source]),
      Stmt::Set((first..=last).map(Expr::RetainedLocal).collect(), values),
    ];
    Some((
      after,
      [
        reserve,
        Stmt::Locals(slot(receiver), statements, LocalScopeEnd::BeforeReuse),
      ],
    ))
  }

  pub(super) fn method_before_capture(
    &mut self,
    start: usize,
    end: usize,
    depth: usize,
    body: &mut Vec<Stmt>,
  ) -> Option<(usize, Stmt)> {
    let (11, base, receiver, key, _) = self.ins(start)? else {
      return None;
    };
    let slots = range(base, base + 2);
    if receiver > base || self.all_captures == Registers::EMPTY {
      return None;
    }
    // Keep the entry setup available to the pass that scopes explicit
    // CLOSE instructions before folding its method call.
    if start < 2
      && self.all_captures.contains(base + 1)
      && entry_method_setup(self.f, usize::from(self.f.signature[1])).is_some()
    {
      return None;
    }
    let super::Constant::String(name) = self.f.constants.get(key.checked_sub(256)?)? else {
      return None;
    };
    let name = crate::source::identifier(name)?.to_owned();
    let call = (start + 1..end.min(start + 32))
      .find(|&pc| !value_instruction(self.f.code[pc]) || fields(self.f.code[pc]).1 < base + 2)?;
    let (28, function, arity @ 2.., results @ 1.., _) = self.ins(call)? else {
      return None;
    };
    let limit = usize::from(self.f.signature[3]);
    let call_slots = range(base, base + arity.max(results - 1));
    if function != base
      || base + arity > limit
      || base + results - 1 > limit
      || call_slots & self.all_captures == Registers::EMPTY
      || self.enters_span_after_start(start, call)
    {
      return None;
    }
    let method = Expr::Method(
      Box::new(retain_local_operand(receiver, base)),
      name,
      regs(base + 2, arity - 2),
      base,
    );
    let (mut method, written) = self.inline_operand(start + 1, call, method, depth)?;
    let temporary = slots | written;
    let outputs = range(base, base + results - 1);
    let Expr::Method(object, _, arguments, _) = &mut method else {
      return None;
    };
    // The receiver and callee occupy scratch slots until the call. A
    // closure bound later to either slot does not see those scratch writes.
    if temporary & (self.captured_at(start) | self.captured_at(call)) != Registers::EMPTY
      || arguments
        .iter()
        .any(|arg| arg.reads() & temporary != Registers::EMPTY)
      || !self.dead_from(vec![(call + 1, temporary & !outputs)])
    {
      return None;
    }
    if receiver == base && start > 0 && !self.enters_span_after_start(start - 1, start) {
      if let Some(Stmt::Set(to, from)) = body.last() {
        if let ([Expr::Reg(dst)], [value]) = (to.as_slice(), from.as_slice()) {
          if *dst == base {
            **object = value.clone();
            body.pop();
          }
        }
      }
    }
    let statement = if results == 1 {
      Stmt::Call {
        base,
        expression: method,
      }
    } else {
      Stmt::Set(regs(base, results - 1), vec![method])
    };
    Some((call + 1, statement))
  }

  // Different edges can reach a boolean literal through forwarding jumps.
  // LOADBOOL can itself skip the literal for the opposite result.
  fn bool_arm(&self, start: usize, end: usize) -> Option<(usize, bool, usize, bool)> {
    let forward = |mut pc: usize| -> Option<usize> {
      for _ in 0..8 {
        if pc >= end || self.ins(pc)?.0 != 22 {
          return Some(pc);
        }
        let next = self.target(pc)?;
        if next <= pc || next > end {
          return Some(pc);
        }
        pc = next;
      }
      None
    };
    let pc = forward(start)?;
    if pc >= end {
      return None;
    }
    let (op, reg, value, skip, _) = self.ins(pc)?;
    if op != 2 || reg >= self.f.signature[3] as usize {
      return None;
    }
    let join = forward(pc + 1 + usize::from(skip != 0))?;
    (join <= end).then_some((reg, value != 0, join, pc == start && skip == 0))
  }

  pub(super) fn boolean_value(
    &self,
    first: usize,
    fall: usize,
    jump: usize,
    end: usize,
    cond: &Expr,
  ) -> Option<(usize, Stmt)> {
    if first + 2 < fall {
      if let Some(value) = self.literal_boolean_value(first, fall - 2, end, Some(cond)) {
        return Some(value);
      }
    }
    if let Some(value) = self.boolean_with_local_fallback(first, fall, jump, end, cond) {
      return Some(value);
    }
    let (reg, on_fall, join, direct_fall) = self.bool_arm(fall, end)?;
    let (other, on_jump, exit, direct_jump) = self.bool_arm(jump, end)?;
    if reg != other || join != exit || on_fall == on_jump {
      return None;
    }
    // A separate result slot can sit above locals used by a single test.
    let cond = if first + 2 == fall {
      self.predicate_with_base(first, reg)?
    } else {
      cond.clone()
    };
    if self.optimization == OptimizationLevel::Roundtrip && direct_fall && direct_jump {
      // Explicit arms also use two direct writes. An "or false" expression
      // leaves a second false load that skips the true load at the join.
      if on_fall
        || jump != fall + 3
        || join != fall + 4
        || self.ins(fall + 1)?.0 != 22
        || self.target(fall + 1)? != join
        || !matches!(self.ins(fall + 2), Some((2, dst, 0, 1, _)) if dst == reg)
      {
        return None;
      }
      let choice = invert_guard(cond);
      if !truthy_result_is_true(&choice) {
        return None;
      }
      let value = binary("or", choice, Expr::Bool(false));
      return Some((join, Stmt::Set(vec![Expr::Reg(reg)], vec![value])));
    }
    let value = if on_fall { cond } else { negate(cond) };
    Some((join, Stmt::Set(vec![Expr::Reg(reg)], vec![boolean(value)])))
  }

  pub(super) fn literal_boolean_value(
    &self,
    first: usize,
    test: usize,
    end: usize,
    grouped: Option<&Expr>,
  ) -> Option<(usize, Stmt)> {
    let (result, join) = literal_boolean_tail(&self.f.code, test)?;
    if join > end || result >= self.f.signature[3] as usize || self.has_external_entry(first, join)
    {
      return None;
    }
    let predicate = if let Some(grouped) = grouped {
      grouped.clone()
    } else {
      match self.ins(test)? {
        (26, input, 0, sense @ 0..=1, _) if input < self.f.signature[3] as usize => {
          let input = retain_local_operand(input, result);
          if sense == 0 {
            input
          } else {
            negate(input)
          }
        }
        (23..=25, ..) => self.predicate_with_base(test, result)?,
        _ => return None,
      }
    };
    let value = if self.optimization == OptimizationLevel::Roundtrip {
      binary(
        "or",
        binary("and", predicate, Expr::Bool(true)),
        Expr::Bool(false),
      )
    } else {
      boolean(predicate)
    };
    Some((join, Stmt::Set(vec![Expr::Reg(result)], vec![value])))
  }

  fn boolean_with_local_fallback(
    &self,
    first: usize,
    fall: usize,
    jump: usize,
    end: usize,
    cond: &Expr,
  ) -> Option<(usize, Stmt)> {
    let join = fall + 3;
    if join > end || !(fall + 1..=fall + 2).contains(&jump) {
      return None;
    }
    let (2, reg, 0, 1, _) = self.ins(fall + 1)? else {
      return None;
    };
    // An assignment such as `x = not test() or x` jumps over both boolean
    // loads when it keeps x. The other edge selects one load in the pair.
    if reg >= usize::from(self.f.signature[3])
      || !matches!(self.ins(fall + 2), Some((2, dst, 1, 0, _)) if dst == reg)
      || self.ins(fall)?.0 != 22
      || self.target(fall)? != join
      || self.has_external_entry(first, join)
    {
      return None;
    }
    let cond = if first + 2 == fall {
      self.predicate_with_base(first, reg)?
    } else {
      cond.clone()
    };
    let (operator, tested) = if jump == fall + 2 {
      ("or", invert_guard(cond))
    } else {
      ("and", cond)
    };
    let value = binary(operator, boolean(tested), Expr::RetainedLocal(reg));
    Some((join, Stmt::Set(vec![Expr::Reg(reg)], vec![value])))
  }

  pub(super) fn retained_testset_source(&self, test: usize, join: usize) -> Option<usize> {
    let copy = self.test_set_for_lift(test)?.copy;
    let (dst, source) = (copy.destination, copy.source);
    let reads_choice = match self.ins(join) {
      Some((30, register, 2, ..)) => register == dst,
      // CONCAT starts its operand window above the source of the short
      // circuit. That earlier binding was already reserved before Lua
      // evaluated the concatenation's first operand.
      Some((21, _, first, last, _)) => source < first && first < dst && dst <= last,
      // The tested local sits between the table and the RHS result. The
      // compiler copies its false value into the RHS instead of testing
      // the same temporary that will supply the store.
      Some((9, table, _, value, _)) => table < source && value == dst,
      _ => false,
    };
    (self.optimization == OptimizationLevel::Roundtrip
      && source < dst
      && join > test + 2
      && reads_choice)
      .then_some(source)
  }

  fn argument_choice_call(&self, test: usize, end: usize) -> Option<usize> {
    let (26 | 27, argument, ..) = self.ins(test)? else {
      return None;
    };
    let mut pc = test;
    let mut join = test;
    while pc < end {
      let (op, dst, inputs, results, _) = self.ins(pc)?;
      match op {
        26 | 27 if dst == argument && self.ins(pc + 1)?.0 == 22 => {
          let target = self.target(pc + 1)?;
          if target <= pc + 2 || target >= end {
            return None;
          }
          join = join.max(target);
          pc += 2;
        }
        28 if dst < argument && argument < dst + inputs && results == 2 && pc >= join => {
          return Some(pc);
        }
        _ if dst >= argument && value_instruction(self.f.code[pc]) => pc += 1,
        _ => return None,
      }
    }
    None
  }

  // Recover a value expression from the true and false successors of each
  // operand. Edges to the common join must carry that operand's exact value.
  pub(super) fn logical_value(
    &mut self,
    first: usize,
    end: usize,
    depth: usize,
  ) -> Option<(usize, Stmt)> {
    let mut tests = Vec::new();
    let (mut start, mut test, mut join) = (first, first, first);
    let tail = loop {
      if tests.len() >= 24 || self.ins(test + 1)?.0 != 22 {
        return None;
      }
      let target = self.target(test + 1)?;
      if target <= test + 2 || target > end || target - first > 192 {
        return None;
      }
      join = join.max(target);
      tests.push((start, test, target));
      start = test + 2;
      let mut setup = start;
      loop {
        test = (setup..join)
          .find(|&pc| !value_instruction(self.f.code[pc]))
          .unwrap_or(join);
        // Branches that only compute a call argument stay inside this
        // operand. A closure's capture words are also part of its value.
        // The ordinary operand lifter checks the whole setup.
        if let Some(call) = self.argument_choice_call(test, join) {
          setup = call + 1;
        } else if let Some((36, _, _, _, child)) = self.ins(test).filter(|_| test < join) {
          setup = test + 1 + usize::from(self.f.children.get(child)?.signature[0]);
          if setup > join {
            return None;
          }
        } else {
          break;
        }
      }
      if test == join {
        break None;
      }
      if let Some((dst, exit)) = self.logical_boolean_tail(test, end) {
        if join > exit {
          return None;
        }
        join = exit;
        break Some((dst, test));
      }
      if !matches!(self.ins(test)?.0, 23..=27) {
        return None;
      }
    };
    let (dst, fallback_end) = if let Some(tail) = tail {
      tail
    } else {
      let join_test = tests.iter().find(|(_, _, to)| *to == join)?.1;
      let (op, dst, ..) = self.ins(join_test)?;
      if !matches!(op, 26 | 27) {
        return None;
      }
      (dst, join)
    };
    let stored_test = matches!(self.ins(join), Some((26, test, ..)) if test == dst);
    let argument = matches!(self.ins(join), Some((28 | 29, base, count, ..))
      if base < dst && dst < base + count);
    let single_test = tests.len() == 1;
    let single_test_in_place = single_test && self.ins(first)?.0 == 26;
    // A fallback result can be unread and still reserve a local. The next
    // operand frame starts above it when the declaration remains in scope.
    let reserved_result = single_test_in_place
      && !stored_test
      && self.optimization == OptimizationLevel::Roundtrip
      && join < end
      && (!self.live_at(join).contains(dst) && self.fallback_reserves_slot(join, end, dst)
        || self.all_captures.contains(dst)
          && matches!(self.ins(join), Some((36, base, ..)) if base == dst + 1));
    if dst >= self.f.signature[3] as usize
      || self.crosses_loop_header(first, join)
      || (tail.is_none() && single_test_in_place && !stored_test && !reserved_result && !argument)
      || ((tail.is_some() || single_test_in_place) && self.has_external_entry(first, join))
    {
      return None;
    }
    let retained = self.retained_testset_source(first, join);
    let result = slot(dst);
    let keeps_old_value = tests.iter().any(|&(_, test, target)| {
      target == join && matches!(self.ins(test), Some((26, local, ..)) if local == dst)
    });
    let mut work = Vec::new();
    let mut groups = Vec::new();
    let mut uses_boolean_tail = false;
    for (start, test, target) in tests {
      let (op, a, _, sense, _) = self.ins(test)?;
      let test_set = if op == 27 {
        Some(self.test_set_for_lift(test)?)
      } else {
        None
      };
      let copy = test_set.map(|test| test.copy);
      let literal = tail
        .filter(|&(_, skip)| target == skip + 1 || target == skip + 2)
        .map(|(_, skip)| target == skip + 2);
      uses_boolean_tail |= literal.is_some();
      let (operand, jump_on_true) = if matches!(op, 26 | 27) {
        let r = copy.map_or(a, |copy| copy.source);
        let assigned = copy.map_or(a, |copy| copy.destination);
        let jump_on_true = match test_set {
          Some(test_set) => test_set.jump_on_truthy()?,
          None => sense != 0,
        };
        if literal.is_some_and(|value| copy.is_some() || value == jump_on_true)
          || (target == join && assigned != dst)
          || r >= self.f.signature[3] as usize
          || (copy.is_some() && assigned >= self.f.signature[3] as usize)
        {
          return None;
        }
        // jumponcond turns a negated operand into TEST with the opposite
        // sense. On that edge exp2reg supplies the literal instead of
        // copying the tested value.
        if let Some(value) = literal {
          (negate(retain_local_operand(r, dst)), value)
        } else {
          let operand = if test == first && retained == Some(r) {
            Expr::RetainedLocal(r)
          } else {
            Expr::Reg(r)
          };
          (operand, jump_on_true)
        }
      } else {
        let base = if tail.is_some() && self.optimization == OptimizationLevel::Roundtrip {
          dst
        } else {
          0
        };
        let predicate = self.predicate_with_base(test, base)?;
        match literal {
          Some(true) => (invert_guard(predicate), true),
          Some(false) => (predicate, false),
          None if target < fallback_end => (predicate, false),
          None => return None,
        }
      };
      let (value, writes) = self.inline_operand(start, test, operand, depth)?;
      let on_jump = writes | copy.map_or(Registers::EMPTY, |copy| slot(copy.destination));
      if on_jump & self.captured_at(first) != Registers::EMPTY {
        return None;
      }
      work.push((test + 2, writes));
      work.push((
        target,
        if target == join {
          on_jump & !result
        } else {
          on_jump
        },
      ));
      let target = if literal.is_some() { join } else { target };
      let (yes, no) = if jump_on_true {
        (target, test + 2)
      } else {
        (test + 2, target)
      };
      ValueGroup {
        start,
        yes,
        no,
        value,
      }
      .merge(&mut groups);
    }
    if tail.is_some() && !uses_boolean_tail {
      return None;
    }
    let (value, writes) = self.inline_operand(start, fallback_end, Expr::Reg(dst), depth)?;
    if writes & result == Registers::EMPTY || writes & self.captured_at(first) != Registers::EMPTY {
      return None;
    }
    if keeps_old_value
      && self.write_inputs_above(fallback_end - 1, dst) & writes != Registers::EMPTY
      && !matches!(value, Expr::Call(..) | Expr::Method(..)
        if matches!(self.ins(start), Some((0 | 4..=6 | 11, callee, ..)) if callee == dst)
          && matches!(self.ins(fallback_end - 1), Some((28, callee, _, 2, _)) if callee == dst))
    {
      // The fallback was evaluated above the slot that holds the old
      // value. Keep its conditional update separate from that initializer.
      return None;
    }
    ValueGroup {
      start,
      yes: join,
      no: join,
      value,
    }
    .merge(&mut groups);
    let group = groups.pop()?;
    work.push((join, writes & !result));
    if !groups.is_empty() || group.yes != join || group.no != join || !self.dead_from(work) {
      return None;
    }
    Some((join, Stmt::Set(vec![Expr::Reg(dst)], vec![group.value])))
  }

  fn fallback_reserves_slot(&self, join: usize, end: usize, dst: usize) -> bool {
    let base = dst + 1;
    let (start, _, _) = self.assignment_successor(join, end);
    if start >= end {
      return false;
    }
    if self.assignment_reuse_base(start, end, false) == Some(base)
      || self.prepared_value_base(start, end) == Some(base)
    {
      return true;
    }
    // A numeric for also reserves its three hidden registers immediately
    // above the locals. Its control values can require operand setup.
    matches!(self.ins(start), Some((0..=2 | 4..=6 | 11..=21, first, ..)) if first == base)
      && (start + 1..end.min(start + 32))
        .find(|&pc| !value_instruction(self.f.code[pc]) || fields(self.f.code[pc]).1 < base)
        .is_some_and(|prep| {
          matches!(self.ins(prep), Some((32, first, ..)) if first == base)
            && self.target(prep).is_some_and(|latch| {
              (prep + 1..end).contains(&latch)
                && matches!(self.ins(latch), Some((31, first, ..)) if first == base)
                && self.target(latch) == Some(prep + 1)
            })
        })
  }

  // Lua's exp2reg emits this tail when some short-circuit edges carry a
  // value in a register and others need to materialize a truth value.
  fn logical_boolean_tail(&self, skip: usize, end: usize) -> Option<(usize, usize)> {
    let join = skip + 3;
    if join > end || self.ins(skip)?.0 != 22 {
      return None;
    }
    // luaK_jump can append the pending exit to a following jump, such as
    // a loop break. The literal still falls through to that instruction.
    let target = self.target(skip)?;
    if target != join
      && !(matches!(self.ins(join), Some((22, 0, ..))) && self.target(join) == Some(target))
    {
      return None;
    }
    let (2, dst, 0, 1, _) = self.ins(skip + 1)? else {
      return None;
    };
    matches!(self.ins(skip + 2), Some((2, reg, 1, 0, _)) if reg == dst).then_some((dst, join))
  }

  // Both the guard's skip and TESTSET's rejected edge keep the old value.
  // Lua can omit the fallback MOVE when the expression assigns to itself.
  pub(super) fn guarded_update(
    &mut self,
    first: usize,
    test: usize,
    join: usize,
    depth: usize,
    guard: &Expr,
  ) -> Option<Stmt> {
    if join < test + 4 || join - test > 36 || self.target(test + 1)? != join {
      return None;
    }
    let test_set = self.test_set_for_lift(join - 2)?;
    let (dst, src) = (test_set.copy.destination, test_set.copy.source);
    let jump_on_true = test_set.jump_on_truthy()?;
    let registers = usize::from(self.f.signature[3]);
    if dst >= registers
      || src >= registers
      || self.ins(join - 1)?.0 != 22
      || self.target(join - 1)? != join
      || self.has_external_entry(first, join)
      || !self.f.code[test + 2..join - 2]
        .iter()
        .copied()
        .all(value_instruction)
    {
      return None;
    }
    let (value, written) = self.inline_operand(test + 2, join - 2, Expr::Reg(src), depth)?;
    if written & (slot(dst) | self.captured_at(test)) != Registers::EMPTY
      || !self.dead_from(vec![(join, written)])
    {
      return None;
    }
    let fallback = Expr::RetainedLocal(dst);
    let expression = if jump_on_true {
      binary("or", binary("and", guard.clone(), value), fallback)
    } else {
      binary(
        "and",
        binary("or", invert_guard(guard.clone()), value),
        fallback,
      )
    };
    Some(Stmt::Set(vec![Expr::Reg(dst)], vec![expression]))
  }

  // In "guard and value or default", the failed guard jumps straight
  // to the default. The value's own test jumps past it, carrying the
  // selected value in the result register. The dual form ends in "and".
  pub(super) fn guarded_value(
    &mut self,
    pc: usize,
    default: usize,
    end: usize,
    depth: usize,
    loop_exit: Option<usize>,
    guard: &Expr,
  ) -> Option<(usize, [Stmt; 2])> {
    if default < pc + 4 || default >= end || self.target(pc + 1)? != default {
      return None;
    }
    if self.ins(default - 1)?.0 != 22 {
      return None;
    }
    let test_pc = default - 2;
    let (dst, tested, jump_on_true) = match self.ins(test_pc)? {
      (27, ..) => {
        let test = self.test_set_for_lift(test_pc)?;
        (
          test.copy.destination,
          test.copy.source,
          test.jump_on_truthy()?,
        )
      }
      (26, operand, _, sense, _) => (operand, operand, sense != 0),
      _ => return None,
    };
    let join = self.target(default - 1)?;
    let registers = self.f.signature[3] as usize;
    if join <= default
      || join > end
      || dst >= registers
      || tested >= registers
      || self.crosses_loop_header(pc, default)
    {
      return None;
    }
    // Restrict the candidate to a straight-line calculation of one value.
    // The default can be another choice, a table constructor or a call.
    if default - pc > 36
      || !self.f.code[pc + 2..default - 2]
        .iter()
        .copied()
        .all(value_instruction)
    {
      return None;
    }
    let (value, written) = self.inline_operand(pc + 2, default - 2, Expr::Reg(tested), depth)?;
    // On the skipped path the VM has not written dst. Materializing the
    // choice there is safe only if the default cannot observe its old value.
    if (written | slot(dst)) & self.captured_at(pc) != Registers::EMPTY
      || !self.dead_from(vec![
        (default, written | slot(dst)),
        (join, written & !slot(dst)),
      ])
    {
      return None;
    }
    let fallback = self.region(default, join, depth + 1, loop_exit)?;
    let (selected, use_default) = if jump_on_true {
      (binary("and", guard.clone(), value), negate(Expr::Reg(dst)))
    } else {
      (
        binary("or", invert_guard(guard.clone()), value),
        Expr::Reg(dst),
      )
    };
    Some((
      join,
      [
        Stmt::Set(vec![Expr::Reg(dst)], vec![selected]),
        Stmt::If(use_default, fallback, Vec::new()),
      ],
    ))
  }
}

struct ValueGroup {
  start: usize,
  yes: usize,
  no: usize,
  value: Expr,
}
impl ValueGroup {
  fn merge(mut self, groups: &mut Vec<Self>) {
    while let Some(left) = groups.last() {
      let op = if left.yes == self.start && left.no == self.no {
        "and"
      } else if left.no == self.start && left.yes == self.yes {
        "or"
      } else {
        break;
      };
      let left = groups.pop().unwrap();
      self.start = left.start;
      self.value = binary(op, left.value, self.value);
    }
    groups.push(self);
  }
}

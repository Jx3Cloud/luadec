//! Lift verified branch boundaries while preserving lexical arm scopes.
use super::guards::loop_break::PlanLoopBreakGuard;
use super::lowering::{LowerRegion, LowerRetainedRange, RegionBounds, RegionInput, RegionOutput};
use super::value_group::{
  AnalyzeTestSetBinding, LiftValueGroup, LiftedValueGroup, PlanValueGroup, ValueGroupInput,
};
use super::{binary, has_free_break, negate, retained_repeat_test_base, Expr, Lift, Stmt, UnaryOp};
use crate::bytecode::{BlockInstruction, Comparison, Operation, RegisterCopy, Test, TestSet};
use crate::func::Constant;
use crate::pass::{Analyze, Plan, Transform};
use crate::source::OptimizationLevel;
use crate::structure::{AnalyzeBranchRegion, AnalyzeValueRegion, BranchElse, BranchRegion};
use std::collections::BTreeMap;
use std::ops::RangeInclusive;

pub(super) struct BranchStep {
  pub continuation: usize,
  pub output: BranchOutput,
}

pub(super) enum BranchOutput {
  Statement(Stmt),
  Scoped(Stmt),
  OperandValue(Stmt),
  GroupedValue(LiftedValueGroup),
  Pair([Stmt; 2]),
}

pub(super) enum JumpStep {
  End,
  Forward(usize),
  Arm {
    statement: Stmt,
    continuation: usize,
  },
  Break,
}

impl BranchStep {
  fn plain(continuation: usize, statement: Stmt) -> Self {
    Self {
      continuation,
      output: BranchOutput::Statement(statement),
    }
  }

  fn scoped(continuation: usize, statement: Stmt) -> Self {
    Self {
      continuation,
      output: BranchOutput::Scoped(statement),
    }
  }

  fn value(continuation: usize, statement: Stmt) -> Self {
    Self {
      continuation,
      output: BranchOutput::OperandValue(statement),
    }
  }

  fn pair(continuation: usize, statements: [Stmt; 2]) -> Self {
    Self {
      continuation,
      output: BranchOutput::Pair(statements),
    }
  }
}

struct LiftedTest {
  first: usize,
  last: usize,
  raw_jump: usize,
  jump: usize,
  predicate: Expr,
}

impl LiftedTest {
  fn fallthrough(&self) -> usize {
    self.last + 2
  }

  fn is_single(&self) -> bool {
    self.first == self.last
  }
}

impl Lift<'_> {
  pub(super) fn lift_jump(
    &mut self,
    instruction: BlockInstruction<'_>,
    bounds: &RegionBounds,
    body: &mut Vec<Stmt>,
    offsets: &mut BTreeMap<usize, usize>,
  ) -> Option<JumpStep> {
    let pc = instruction.pc;
    let jump = instruction.exit.jump()?;
    let target = bounds.target(jump);
    if Some(target) == bounds.loop_exit {
      return Some(JumpStep::Break);
    }
    if self.optimization == OptimizationLevel::Roundtrip {
      if let Some((statement, continuation)) = self
        .lift_skipped_literal_elseif(pc, bounds)
        .or_else(|| self.lift_threaded_arm(pc, bounds, body, offsets))
      {
        return Some(JumpStep::Arm {
          statement,
          continuation,
        });
      }
    }
    if target == bounds.end {
      if self.optimization == OptimizationLevel::Roundtrip
        && pc + 1 == bounds.end
        && jump > pc + 1
        && self.plain_jump_target(pc) == Some(jump)
        && (self.plain_jump_target(pc + 1) == Some(jump)
          || pc
            .checked_sub(1)
            .and_then(|previous| self.plain_jump_target(previous))
            == Some(jump))
      {
        // A nested arm can end with two jumps to the same join.
        // The single-iteration break emits the inner jump in both
        // Lua 5.1 compilers.
        return Some(JumpStep::Arm {
          statement: Stmt::Repeat(vec![Stmt::Break], Expr::Bool(true), None, None),
          continuation: bounds.end,
        });
      }
      return Some(JumpStep::End);
    }
    (self.graph_budget.is_some() && pc < target && target < bounds.end)
      .then_some(JumpStep::Forward(target))
  }

  fn lift_skipped_literal_elseif(
    &mut self,
    pc: usize,
    bounds: &RegionBounds,
  ) -> Option<(Stmt, usize)> {
    let otherwise = self.plain_jump_target(pc)?;
    if otherwise <= pc + 3 || otherwise >= bounds.end {
      return None;
    }
    let join = self.plain_jump_target(otherwise - 1)?;
    if join <= otherwise
      || join > bounds.end
      || self.cuts_loop(pc, join)
      || self.has_external_entry(pc, join)
    {
      return None;
    }
    // Lua threads each constant-false test directly to the else arm.
    // The skipped bodies still end in jumps to the common continuation.
    let mut heads = vec![pc];
    heads.extend((pc + 2..otherwise - 1).filter(|&head| {
      self.plain_jump_target(head) == Some(otherwise)
        && self.plain_jump_target(head - 1) == Some(join)
    }));
    if heads.len() < 2 {
      return None;
    }
    heads.push(otherwise);
    let budget = self.graph_budget;
    let depth = bounds.depth + 1;
    let loop_exit = bounds.loop_exit;
    let result = (|| {
      let arms = heads
        .windows(2)
        .map(|pair| {
          let statements = LowerRetainedRange.apply(RegionInput {
            lift: self,
            start: pair[0] + 1,
            end: pair[1] - 1,
            depth,
            loop_exit,
          })?;
          Some((Expr::Bool(false), statements))
        })
        .collect::<Option<Vec<_>>>()?;
      let tail = self.else_region(otherwise, join, depth, loop_exit)?;
      Some((Stmt::ElseIf(arms, tail), join))
    })();
    if result.is_none() {
      self.graph_budget = budget;
    }
    result
  }

  fn lift_threaded_arm(
    &mut self,
    pc: usize,
    bounds: &RegionBounds,
    body: &mut Vec<Stmt>,
    offsets: &mut BTreeMap<usize, usize>,
  ) -> Option<(Stmt, usize)> {
    let RegionBounds {
      start,
      end,
      depth,
      loop_exit,
      threaded_arm_join,
      ..
    } = *bounds;
    let arm_target = |target| {
      if Some(target) == threaded_arm_join {
        end
      } else {
        bounds.target(target)
      }
    };
    let after = self.skipped_arm_end(pc, end, arm_target).filter(|&after| {
      (after == end || !self.ins(after).is_some_and(|i| i.0 == 33)) && !self.cuts_loop(pc, after)
    })?;
    // Lua can thread a constant arm's skip through the enclosing join.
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
      let RegionOutput {
        statements: outer,
        continuation: split,
      } = LowerRegion.apply(RegionInput {
        lift: self,
        start,
        end: at,
        depth: depth + 1,
        loop_exit,
      })?;
      if split != at {
        return None;
      }
      let RegionOutput {
        statements: taken,
        continuation: finish,
      } = LowerRegion.apply(RegionInput {
        lift: self,
        start: at,
        end: pc,
        depth: depth + 1,
        loop_exit,
      })?;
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
      self.else_region(pc + 1, after, depth + 1, loop_exit)
    } else {
      LowerRetainedRange.apply(RegionInput {
        lift: self,
        start: pc + 1,
        end: after,
        depth: depth + 1,
        loop_exit,
      })
    };
    let Some(mut arm) = arm.filter(|arm| {
      // A lone loop exit can belong to a preceding guard.
      !arm.is_empty() && !matches!(arm.as_slice(), [Stmt::Break] if !body.is_empty())
    }) else {
      self.graph_budget = budget;
      return None;
    };
    if !owns_prefix && prefix_condition.is_none() {
      if let Some((test, else_arm, join)) = self.else_after_skipped_return(pc, after, bounds, &arm)
      {
        let Some(Stmt::If(_, yes, _)) = arm.pop() else {
          unreachable!();
        };
        // Lua 5.1.2 threads the false term past its own branch. Keep
        // the following predicate and common else join in the same if.
        let never = Expr::Unary(UnaryOp::Not, Box::new(Expr::Bool(true)));
        return Some((Stmt::If(binary("and", never, test), yes, else_arm), join));
      }
    }
    let (test, taken) = if let Some((at, outer, taken)) = split {
      *body = outer;
      offsets.retain(|&head, _| head <= at);
      if let Some(index) = offsets.get_mut(&at) {
        *index = body.len();
      }
      (prefix_condition.unwrap_or(Expr::Bool(true)), taken)
    } else if owns_prefix || prefix_condition.is_some() {
      (
        prefix_condition.unwrap_or(Expr::Bool(true)),
        std::mem::take(body),
      )
    } else {
      let literal = self.folded_string_condition(pc + 1..self.f.code.len());
      (literal.unwrap_or(Expr::Bool(true)), Vec::new())
    };
    Some((Stmt::If(test, taken, arm), after))
  }

  fn else_after_skipped_return(
    &mut self,
    jump: usize,
    start: usize,
    bounds: &RegionBounds,
    arm: &[Stmt],
  ) -> Option<(Expr, Vec<Stmt>, usize)> {
    let [setup @ .., Stmt::If(test, yes, no)] = arm else {
      return None;
    };
    let join = bounds.target(self.plain_jump_target(start.checked_sub(1)?)?);
    if !no.is_empty()
      || !matches!(yes.last(), Some(Stmt::Return { .. }))
      || !(start + 1..=bounds.end).contains(&join)
      || bounds.loop_exit == Some(join)
      || self.cuts_loop(start, join)
      || self.has_external_entry(start, join)
    {
      return None;
    }
    let budget = self.graph_budget;
    let lifted = (|| {
      let test = if setup.is_empty() {
        test.clone()
      } else {
        let guard = self.next_guard_test(jump + 1, start - 1)?;
        let (test, written) = self.inline_operand(jump + 1, guard, test.clone(), bounds.depth)?;
        if !self.dead_on_edges(guard, written) {
          return None;
        }
        test
      };
      let otherwise = self.else_region(start, join, bounds.depth + 1, bounds.loop_exit)?;
      (!otherwise.is_empty()).then_some((test, otherwise, join))
    })();
    if lifted.is_none() {
      self.graph_budget = budget;
    }
    lifted
  }

  pub(super) fn lift_conditional(
    &mut self,
    instruction: BlockInstruction<'_>,
    bounds: &RegionBounds,
    body: &mut Vec<Stmt>,
    offsets: &mut BTreeMap<usize, usize>,
  ) -> Option<BranchStep> {
    let first = instruction.pc;
    let RegionBounds {
      end,
      depth,
      loop_exit,
      ..
    } = *bounds;
    let local_target = |target| bounds.target(target);
    if first + 1 >= end || self.ins(first + 1)?.0 != 22 {
      return None;
    }
    if let Some((join, value)) = self.literal_boolean_value(first, first, end, None) {
      return Some(BranchStep::value(join, value));
    }
    if let Some((join, value)) = self.literal_true_with_local_fallback(first, end) {
      return Some(BranchStep::value(join, value));
    }
    if let Some(branch) = self.lift_literal_guard(first, bounds) {
      return Some(branch);
    }
    let is_test_set = matches!(instruction.operation, Operation::TestSet(_));
    if self.graph_budget.is_some() && !is_test_set {
      if let Some((join, chain)) = self.elseif_chain(first, end, depth, loop_exit) {
        return Some(BranchStep::plain(join, chain));
      }
    }
    let budget = self.graph_budget;
    if let Some((join, value)) = self.guarded_nil_value(first, end, depth) {
      return Some(BranchStep::value(join, value));
    }
    self.graph_budget = budget;
    let value_end = self
      .plain_jump_target(first + 1)
      .filter(|&target| {
        target < end
          && matches!(self.ins(first), Some((26, register, _, 0, _))
          if self.materialized_fallback_binding(target, end) == Some(register))
      })
      .unwrap_or(end);
    let region =
      AnalyzeValueRegion::new(&self.graph, self.blocks.as_ref()).analyze(first..value_end);
    if let Some(plan) = region.and_then(|region| {
      PlanValueGroup.plan(ValueGroupInput {
        lift: self,
        region,
        end,
        depth,
        operand_results: bounds.operand_results,
      })
    }) {
      let group = LiftValueGroup.apply(plan);
      return Some(BranchStep {
        continuation: group.instructions.end,
        output: BranchOutput::GroupedValue(group),
      });
    }
    if is_test_set {
      let (statement, continuation) = self.raise_test_set(first, bounds)?;
      return Some(BranchStep::scoped(continuation, statement));
    }

    if let Some((after, test)) = (PlanLoopBreakGuard {
      first,
      bounds,
      prefix: body,
    })
    .plan(self)
    {
      return Some(BranchStep::plain(
        after,
        Stmt::If(test, vec![Stmt::Break], Vec::new()),
      ));
    }
    let (last, predicate) = match self.compound_guard(first, end, depth, local_target, loop_exit) {
      Some(compound) => compound,
      None => (first, self.predicate(first)?),
    };
    let raw_jump = self.target(last + 1)?;
    let jump = local_target(raw_jump);
    let test = LiftedTest {
      first,
      last,
      raw_jump,
      jump,
      predicate,
    };
    let fall = test.fallthrough();
    // The failed test restarts the loop directly. The fallthrough break
    // still precedes the unconditional latch emitted by `while true`.
    if self.optimization == OptimizationLevel::Roundtrip
      && loop_exit == Some(fall + 2)
      && fall + 1 <= end
      && self.unconditional_back_edge(fall + 1) == Some(raw_jump)
      && matches!(self.ins(fall), Some((22, ..)))
      && self.target(fall) == loop_exit
    {
      return Some(BranchStep::plain(
        fall + 1,
        Stmt::If(test.predicate, vec![Stmt::Break], Vec::new()),
      ));
    }
    if jump > end {
      return self.lift_conditional_break(test, bounds);
    }
    if jump <= last {
      return self.lift_backward_test(test, body, offsets);
    }
    if jump < fall {
      return None;
    }
    if let Some(branch) = self.lift_skipped_literal_guard(&test, bounds) {
      return Some(branch);
    }

    // Lua can intern a truthy literal after an equality test even when
    // both edges reach the same instruction.
    let equality_constant = match instruction.operation {
      Operation::Test(Test::Compare {
        operator: Comparison::Equal,
        left,
        right,
        sense: 1,
      }) => left.constant().max(right.constant()),
      _ => None,
    };
    if let Some(index) = equality_constant.filter(|_| {
      self.optimization == OptimizationLevel::Roundtrip && test.is_single() && raw_jump == fall
    }) {
      let references = self.first_constant_references();
      let unused = index + 1;
      if references.get(index) == Some(&last)
        && references.get(unused) == Some(&usize::MAX)
        && matches!(self.f.constants.get(unused), Some(Constant::String(_)))
      {
        let condition = binary("or", negate(test.predicate), Expr::K(unused));
        return Some(BranchStep::plain(
          fall,
          Stmt::If(condition, Vec::new(), Vec::new()),
        ));
      }
    }
    if let Some(value) = self.guarded_update(first, last, jump, depth, &test.predicate) {
      return Some(BranchStep::plain(jump, value));
    }
    if let Some((join, value)) = self.boolean_value(first, fall, jump, end, &test.predicate) {
      return Some(BranchStep::value(join, value));
    }
    if let Some((join, value)) =
      self.guarded_value(last, jump, end, depth, loop_exit, &test.predicate)
    {
      return Some(BranchStep::pair(join, value));
    }
    self.lift_statement_branch(test, bounds, body, offsets)
  }

  fn lift_literal_guard(&mut self, test: usize, bounds: &RegionBounds) -> Option<BranchStep> {
    if self.optimization != OptimizationLevel::Roundtrip {
      return None;
    }
    let body_start = test + 4;
    let skip = self.plain_jump_target(test + 1)?;
    // Lua 5.1.2 can emit a jump over the false literal's jump for
    // `if value and true or false then`.
    if !(body_start..=bounds.end).contains(&skip)
      || self.plain_jump_target(test + 2) != Some(body_start)
      || self.plain_jump_target(test + 3) != Some(skip)
      || self.has_external_entry(test, body_start)
    {
      return None;
    }
    let mut region = self.analyze_branch(test..=test, bounds)?;
    if region.on_jump_copy.is_some() || !region.then_arm.contains(&body_start) {
      return None;
    }
    region.then_arm.start = body_start;
    let predicate = self.branch_predicate(test)?;
    let condition = binary(
      "or",
      binary("and", predicate, Expr::Bool(true)),
      Expr::Bool(false),
    );
    let budget = self.graph_budget;
    let lifted = LiftBranchRegion.apply(BranchInput {
      lift: self,
      region,
      depth: bounds.depth + 1,
      loop_exit: bounds.loop_exit,
      condition,
      retain_copy_source: false,
    });
    if lifted.is_none() {
      self.graph_budget = budget;
    }
    lifted.map(|(statement, join)| BranchStep::scoped(join, statement))
  }

  fn lift_skipped_literal_guard(
    &mut self,
    test: &LiftedTest,
    bounds: &RegionBounds,
  ) -> Option<BranchStep> {
    let guard_end = test.fallthrough();
    let body_start = guard_end + 1;
    // Lua 5.1.2 emits both the guard's jump and the trailing false
    // literal's jump. The original body follows the two skipped paths.
    if self.optimization != OptimizationLevel::Roundtrip
      || body_start >= test.jump
      || self
        .plain_jump_target(guard_end)
        .map(|target| bounds.target(target))
        != Some(test.jump)
      || self.has_external_entry(test.first, body_start)
      || self.has_external_entry(guard_end, test.jump)
    {
      return None;
    }
    let then_end = test.jump - 1;
    let join = bounds.target(self.plain_jump_target(then_end)?);
    if !matches!(self.ins(then_end.checked_sub(1)?), Some((30, ..)))
      || !(test.jump + 1..=bounds.end).contains(&join)
      || self.cuts_loop(body_start, join)
      || self.has_external_entry(test.jump, join)
    {
      return None;
    }
    let budget = self.graph_budget;
    let lifted = LiftBranchRegion.apply(BranchInput {
      lift: self,
      region: BranchRegion {
        then_arm: body_start..then_end,
        else_arm: Some(BranchElse::Lexical(test.jump..join)),
        on_jump_copy: None,
        continuation: join,
      },
      depth: bounds.depth + 1,
      loop_exit: bounds.loop_exit,
      condition: binary("and", test.predicate.clone(), Expr::Bool(false)),
      retain_copy_source: false,
    });
    if lifted.is_none() {
      self.graph_budget = budget;
    }
    lifted.map(|(statement, join)| BranchStep::scoped(join, statement))
  }

  fn lift_conditional_break(
    &mut self,
    test: LiftedTest,
    bounds: &RegionBounds,
  ) -> Option<BranchStep> {
    let exit = bounds.loop_exit.filter(|&exit| exit == test.jump)?;
    let (fall, end, depth) = (test.fallthrough(), bounds.end, bounds.depth + 1);
    let local_target = |target| bounds.target(target);
    if let Some((after, yes)) = self.terminal_else_break(fall, end, exit, depth, local_target) {
      let condition = if test.is_single() {
        self.branch_predicate(test.last)?
      } else {
        test.predicate
      };
      return Some(BranchStep::plain(
        after,
        Stmt::If(condition, yes, vec![Stmt::Break]),
      ));
    }
    if let Some(yes) = self.terminal_shared_break(fall, end, exit, depth, local_target) {
      let condition = if test.is_single() {
        self.branch_predicate(test.last)?
      } else {
        test.predicate
      };
      return Some(BranchStep::pair(
        end,
        [Stmt::If(condition, yes, Vec::new()), Stmt::Break],
      ));
    }
    Some(BranchStep::plain(
      fall,
      Stmt::If(negate(test.predicate), vec![Stmt::Break], Vec::new()),
    ))
  }

  fn lift_backward_test(
    &self,
    test: LiftedTest,
    body: &mut Vec<Stmt>,
    offsets: &mut BTreeMap<usize, usize>,
  ) -> Option<BranchStep> {
    let fall = test.fallthrough();
    let mut repeated = body.split_off(*offsets.get(&test.jump)?);
    offsets.retain(|&offset, _| offset < test.jump);
    if has_free_break(&repeated) {
      return None;
    }
    let scope = self.conditional_scope(&mut repeated, test.jump, test.last, fall);
    let base = retained_repeat_test_base(&test.predicate);
    Some(BranchStep::plain(
      fall,
      Stmt::Repeat(repeated, test.predicate, scope, base),
    ))
  }

  fn lift_statement_branch(
    &mut self,
    mut test: LiftedTest,
    bounds: &RegionBounds,
    body: &mut Vec<Stmt>,
    offsets: &mut BTreeMap<usize, usize>,
  ) -> Option<BranchStep> {
    let RegionBounds {
      start,
      end,
      depth,
      loop_exit,
      ..
    } = *bounds;
    let (fall, depth) = (test.fallthrough(), depth + 1);
    let local_target = |target| bounds.target(target);
    if test.is_single() {
      test.predicate = self.branch_predicate(test.last)?;
    }
    let budget = self.graph_budget;
    if self
      .inline_guard_before_capture(test.first, start, bounds.depth, body, &mut test.predicate)
      .is_none()
    {
      self.graph_budget = budget;
    }
    let allow_shared = self.graph_budget.is_some();
    if test.raw_jump == test.jump {
      if let Some(region) = self.analyze_branch(test.first..=test.last, bounds) {
        return LiftBranchRegion
          .apply(BranchInput {
            lift: self,
            region,
            depth,
            loop_exit,
            condition: test.predicate,
            retain_copy_source: false,
          })
          .map(|(statement, continuation)| BranchStep::scoped(continuation, statement));
      }
    }
    if allow_shared {
      if let Some(join) = self
        .forward_join(fall, test.jump, end, loop_exit, local_target)
        .filter(|&join| !self.cuts_loop(test.last, join))
      {
        let yes = self.region(fall, join, depth, loop_exit)?;
        let no = self.region(test.jump, join, depth, loop_exit)?;
        return Some(BranchStep::scoped(join, Stmt::If(test.predicate, yes, no)));
      }
    }
    self.lift_lexical_branch(test, bounds, body, offsets)
  }

  fn lift_lexical_branch(
    &mut self,
    test: LiftedTest,
    bounds: &RegionBounds,
    body: &mut Vec<Stmt>,
    offsets: &mut BTreeMap<usize, usize>,
  ) -> Option<BranchStep> {
    let (fall, dest, depth, loop_exit) = (
      test.fallthrough(),
      test.jump,
      bounds.depth + 1,
      bounds.loop_exit,
    );
    let arm_jump = if dest > fall && self.ins(dest - 1)?.0 == 22 {
      Some(bounds.target(self.target(dest - 1)?))
    } else {
      None
    };
    let mut continuation = dest;
    let statement = match arm_jump {
      Some(head) if head <= test.last => {
        let setup = body.split_off(*offsets.get(&head)?);
        offsets.retain(|&offset, _| offset < head);
        if has_free_break(&setup) {
          return None;
        }
        let mut inner = self.region(fall, dest - 1, depth, Some(dest))?;
        let scope = self.conditional_scope(&mut inner, head, dest - 1, dest);
        Stmt::While(setup, test.predicate, inner, scope)
      }
      Some(exit) if exit == dest && Some(exit) != loop_exit => {
        // A jump to the next instruction can encode an explicit empty else.
        let budget = self.graph_budget;
        if let Some((yes, no)) = self.else_arms(fall, dest, exit, depth, loop_exit) {
          Stmt::If(test.predicate, yes, no)
        } else {
          self.graph_budget = budget;
          Stmt::If(
            test.predicate,
            self.region(fall, dest, depth, loop_exit)?,
            Vec::new(),
          )
        }
      }
      Some(exit) if exit > dest && exit <= bounds.end && Some(exit) != loop_exit => {
        continuation = exit;
        let (yes, no) = self.else_arms(fall, dest, exit, depth, loop_exit)?;
        Stmt::If(test.predicate, yes, no)
      }
      _ => Stmt::If(
        test.predicate,
        self.region(fall, dest, depth, loop_exit)?,
        Vec::new(),
      ),
    };
    Some(BranchStep::scoped(continuation, statement))
  }

  fn analyze_branch(
    &self,
    tests: RangeInclusive<usize>,
    bounds: &RegionBounds,
  ) -> Option<BranchRegion> {
    AnalyzeBranchRegion {
      graph: self.blocks.as_ref()?,
      end: bounds.end,
      loop_exit: bounds.loop_exit,
      allow_shared: self.graph_budget.is_some(),
    }
    .analyze((tests, |target| bounds.target(target)))
  }

  fn raise_test_set(&mut self, pc: usize, bounds: &RegionBounds) -> Option<(Stmt, usize)> {
    let RegionBounds {
      end,
      depth,
      loop_exit,
      ..
    } = *bounds;
    let depth = depth + 1;
    let local_target = |target| bounds.target(target);
    let test = self.test_set_for_lift(pc)?;
    let fall = pc + 2;
    let raw_jump = self.target(pc + 1)?;
    let jump = local_target(raw_jump);
    let copy = test.copy;
    let retain = AnalyzeTestSetBinding.analyze((&*self, pc, jump)).is_some();
    let source = copy_operand(copy, retain);
    let sense = test.jump_on_truthy();
    if jump == fall {
      // A failed copy leaves the previous value in the lower slot.
      // Keep that assignment when a following store reads the slot.
      let destination = if self.optimization == OptimizationLevel::Roundtrip
        && sense.is_some()
        && copy.destination < copy.source
        && self
          .graph
          .lift(jump)
          .is_ok_and(|instruction| matches!(instruction.operation, Operation::Store(_)))
        && self
          .graph
          .at(jump)
          .is_some_and(|instruction| instruction.flow.reads.contains(copy.destination))
      {
        Expr::RetainedLocal(copy.destination)
      } else {
        Expr::Reg(copy.destination)
      };
      let value = match sense {
        Some(truthy) => binary(
          if truthy { "or" } else { "and" },
          source,
          Expr::Reg(copy.destination),
        ),
        None => source,
      };
      return Some((Stmt::Set(vec![destination], vec![value]), jump));
    }
    let condition = match sense {
      Some(true) => negate(source.clone()),
      Some(false) => source.clone(),
      None => Expr::Bool(false),
    };
    if jump > end && Some(jump) == loop_exit {
      let taken = vec![copy_statement(copy, source), Stmt::Break];
      return Some((Stmt::If(negate(condition), taken, Vec::new()), fall));
    }
    if jump < fall || jump > end {
      return None;
    }

    let allow_shared = self.graph_budget.is_some();
    if jump == raw_jump {
      if let Some(region) = self.analyze_branch(pc..=pc, bounds) {
        return LiftBranchRegion.apply(BranchInput {
          lift: self,
          region,
          depth,
          loop_exit,
          condition,
          retain_copy_source: retain,
        });
      }
    }

    // Some targets are threaded through an enclosing region. Use its
    // local join and keep the transfer on the edge that takes the jump.
    let join = if allow_shared {
      self
        .forward_join(fall, jump, end, loop_exit, local_target)
        .filter(|&join| !self.cuts_loop(pc, join))
        .unwrap_or(jump)
    } else {
      jump
    };
    let yes = self.region(fall, join, depth, loop_exit)?;
    let mut no = self.region(jump, join, depth, loop_exit)?;
    no.insert(0, copy_statement(copy, source));
    Some((Stmt::If(condition, yes, no), join))
  }

  pub(super) fn test_set_for_lift(&self, pc: usize) -> Option<TestSet> {
    let test = self.graph.test_set(pc)?;
    self
      .blocks
      .as_ref()
      .is_none_or(|blocks| blocks.has_private_test_set_jump(pc))
      .then_some(test)
  }
}

struct LiftBranchRegion;

struct BranchInput<'state, 'code> {
  lift: &'state mut Lift<'code>,
  region: BranchRegion,
  depth: usize,
  loop_exit: Option<usize>,
  condition: Expr,
  retain_copy_source: bool,
}

impl Transform<BranchInput<'_, '_>> for LiftBranchRegion {
  type Output = Option<(Stmt, usize)>;

  fn apply(&self, input: BranchInput<'_, '_>) -> Self::Output {
    let BranchInput {
      lift,
      region,
      depth,
      loop_exit,
      condition,
      retain_copy_source,
    } = input;
    let then_end = empty_else_jump_start(lift, &region).unwrap_or(region.then_arm.end);
    let then_arm = lift.region(region.then_arm.start, then_end, depth, loop_exit)?;
    let mut else_arm = match region.else_arm {
      Some(BranchElse::Lexical(_)) if then_end < region.then_arm.end => {
        let arms = (then_end..region.then_arm.end)
          .map(|_| (Expr::Bool(true), Vec::new()))
          .collect();
        vec![Stmt::ElseIf(arms, vec![Stmt::Empty])]
      }
      Some(BranchElse::Lexical(arm)) if arm.is_empty() => vec![Stmt::Empty],
      Some(BranchElse::Lexical(arm)) => lift.else_region(arm.start, arm.end, depth, loop_exit)?,
      Some(BranchElse::Shared(arm)) => lift.region(arm.start, arm.end, depth, loop_exit)?,
      None => Vec::new(),
    };
    if let Some(copy) = region.on_jump_copy {
      else_arm.insert(
        0,
        copy_statement(copy, copy_operand(copy, retain_copy_source)),
      );
    }
    Some((Stmt::If(condition, then_arm, else_arm), region.continuation))
  }
}

fn empty_else_jump_start(lift: &Lift<'_>, region: &BranchRegion) -> Option<usize> {
  let Some(BranchElse::Lexical(otherwise)) = &region.else_arm else {
    return None;
  };
  let end = region.then_arm.end;
  let join = region.continuation;
  if lift.optimization != OptimizationLevel::Roundtrip
    || region.on_jump_copy.is_some()
    || !otherwise.is_empty()
    || end + 1 != join
    || lift.plain_jump_target(end) != Some(join)
  {
    return None;
  }
  // The compiler threads the failed test past empty constant arms but
  // retains their unconditional jumps. Don't consume a jump paired with
  // a test or an iterator, which still controls the preceding arm.
  let first = (region.then_arm.start..end)
    .rev()
    .take_while(|&pc| {
      lift.plain_jump_target(pc) == Some(join)
        && !matches!(lift.ins(pc.saturating_sub(1)), Some((23..=27 | 33, ..)))
    })
    .last()?;
  ((first == region.then_arm.start || !lift.cuts_loop(region.then_arm.start, first))
    && !lift.has_external_entry(first, join))
  .then_some(first)
}

fn copy_operand(copy: RegisterCopy, retain: bool) -> Expr {
  if retain {
    Expr::RetainedLocal(copy.source)
  } else {
    Expr::Reg(copy.source)
  }
}

fn copy_statement(copy: RegisterCopy, value: Expr) -> Stmt {
  Stmt::Set(vec![Expr::Reg(copy.destination)], vec![value])
}

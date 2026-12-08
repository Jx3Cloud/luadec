//! Lift method operands and group a call when its scratch registers stay private.

mod arguments;

use super::linear::field;
use super::lowering::RegionBounds;
use super::{entry_method_setup, regs, retain_local_operand, rk, Expr, Lift, Stmt};
use crate::bytecode::{Arity, Operand, Operation, RegisterValue, Values};
use crate::func::Constant;
use crate::pass::{Plan, Transform};
use crate::registers::{range, Registers};
use Expr::Reg;

#[derive(Clone, Copy)]
pub(super) struct MethodSetup {
  pub destination: usize,
  pub receiver: usize,
  pub key: Operand,
}

impl MethodSetup {
  pub(super) fn loaded_name(self, lift: &Lift<'_>, pc: usize, previous: &Stmt) -> Option<usize> {
    let Operand::Register(key) = self.key else {
      return None;
    };
    let load = lift.graph.lift(pc.checked_sub(1)?).ok()?;
    let Operation::Load {
      destination,
      value: RegisterValue::Constant(name),
    } = load.operation
    else {
      return None;
    };
    let Constant::String(bytes) = lift.f.constants.get(name)? else {
      return None;
    };
    crate::source::identifier(bytes)?;
    // A method name outside the RK constant range is loaded immediately
    // above SELF's two reserved slots. The argument frame can reuse it.
    (name >= 256
      && key == self.destination + 2
      && key == destination
      && key != self.receiver
      && matches!(previous, Stmt::Set(to, from) if matches!((to.as_slice(), from.as_slice()),
        ([Reg(dst)], [Expr::K(constant)]) if *dst == key && *constant == name))
      && !(lift.live_at(pc + 1) | lift.captured_at(load.pc)).contains(key)
      && !lift.enters_span_after_start(load.pc, pc))
    .then_some(name)
  }
}

pub(super) struct LiftMethodOperands;

impl Transform<MethodSetup> for LiftMethodOperands {
  type Output = [Stmt; 2];

  fn apply(&self, setup: MethodSetup) -> Self::Output {
    let MethodSetup {
      destination,
      receiver,
      key,
    } = setup;
    let receiver = retain_local_operand(receiver, destination);
    [
      Stmt::Set(vec![Reg(destination + 1)], vec![receiver]),
      Stmt::Set(
        vec![Reg(destination)],
        vec![field(Reg(destination + 1), rk(key.encoded()))],
      ),
    ]
  }
}

pub(super) struct MethodCallInput<'state, 'code> {
  pub lift: &'state mut Lift<'code>,
  pub setup: MethodSetup,
  pub pc: usize,
  pub bounds: &'state RegionBounds,
  pub preceding: Option<&'state Stmt>,
}

pub(super) struct GroupedMethodCall {
  pub continuation: usize,
  pub statement: Stmt,
  pub consumes_receiver: bool,
}

pub(super) struct PlanMethodCall;

impl Plan<MethodCallInput<'_, '_>> for PlanMethodCall {
  type Output = Option<GroupedMethodCall>;

  fn plan(&self, mut input: MethodCallInput<'_, '_>) -> Self::Output {
    let budget = input.lift.graph_budget;
    let group = self.group_captured(&mut input).or_else(|| {
      input.lift.graph_budget = budget;
      arguments::PlanBranchedMethod.plan(&mut input)
    });
    if group.is_none() {
      input.lift.graph_budget = budget;
    }
    group
  }
}

impl PlanMethodCall {
  fn group_captured(&self, input: &mut MethodCallInput<'_, '_>) -> Option<GroupedMethodCall> {
    let lift = &mut *input.lift;
    let MethodSetup {
      destination: base,
      receiver,
      key,
    } = input.setup;
    let start = input.pc;
    let Operand::Constant(key) = key else {
      return None;
    };
    if receiver > base || lift.all_captures == Registers::EMPTY {
      return None;
    }
    // Leave entry setup available for scope recovery around explicit CLOSE.
    if start < 2
      && lift.all_captures.contains(base + 1)
      && entry_method_setup(lift.f, usize::from(lift.f.signature[1])).is_some()
    {
      return None;
    }
    let Constant::String(name) = lift.f.constants.get(key)? else {
      return None;
    };
    let name = crate::source::identifier(name)?.to_owned();
    let call_pc = (start + 1..input.bounds.end.min(start + 32)).find(|&pc| {
      lift
        .graph
        .value_destination(pc)
        .is_none_or(|slot| slot < base + 2)
    })?;
    let call = lift.graph.lift(call_pc).ok()?;
    let Operation::Call {
      callee,
      arguments: Values {
        count: Arity::Fixed(arguments @ 1..),
        ..
      },
      results: Arity::Fixed(results),
    } = call.operation
    else {
      return None;
    };
    let limit = usize::from(lift.f.signature[3]);
    let call_slots = range(base, base + (arguments + 1).max(results));
    if callee != base
      || base + arguments + 1 > limit
      || base + results > limit
      || call_slots & lift.all_captures == Registers::EMPTY
      || lift.enters_span_after_start(start, call_pc)
    {
      return None;
    }
    let method = Expr::Method(
      Box::new(retain_local_operand(receiver, base)),
      name,
      regs(base + 2, arguments - 1),
      base,
    );
    let (mut method, written) =
      lift.inline_operand(start + 1, call_pc, method, input.bounds.depth)?;
    let temporary = range(base, base + 2) | written;
    let outputs = range(base, base + results);
    let Expr::Method(object, _, args, _) = &mut method else {
      return None;
    };
    if temporary & (lift.captured_at(start) | lift.captured_at(call_pc)) != Registers::EMPTY
      || args
        .iter()
        .any(|arg| arg.reads() & temporary != Registers::EMPTY)
      || lift.live_subset(call.end, temporary & !outputs) != Registers::EMPTY
    {
      return None;
    }
    let preceding_receiver = preceding_receiver(lift, input.preceding, input.setup, start);
    if let Some(value) = preceding_receiver {
      **object = value.clone();
    }
    Some(finish_method(
      call.end,
      base,
      results,
      method,
      preceding_receiver.is_some(),
    ))
  }
}

fn preceding_receiver<'a>(
  lift: &Lift<'_>,
  preceding: Option<&'a Stmt>,
  setup: MethodSetup,
  start: usize,
) -> Option<&'a Expr> {
  preceding.and_then(|statement| match statement {
    Stmt::Set(to, from)
      if setup.receiver == setup.destination
        && start > 0
        && !lift.enters_span_after_start(start - 1, start) =>
    {
      match (to.as_slice(), from.as_slice()) {
        ([Reg(dst)], [value]) if *dst == setup.destination => Some(value),
        _ => None,
      }
    }
    _ => None,
  })
}

fn finish_method(
  continuation: usize,
  base: usize,
  results: usize,
  method: Expr,
  consumes_receiver: bool,
) -> GroupedMethodCall {
  let statement = if results == 0 {
    Stmt::Call {
      base,
      expression: method,
    }
  } else {
    Stmt::Set(regs(base, results), vec![method])
  };
  GroupedMethodCall {
    continuation,
    statement,
    consumes_receiver,
  }
}

//! Fold temporary operands before recovering declarations of captured locals.

use super::super::{before, captures, expression_captures, new_captures, simplify, Simplification};
use crate::func::Constant;
use crate::ir::{CloseKind, Stmt};
use crate::pass::{Analyze, Transform};
use crate::registers::Registers;
use crate::source::OptimizationLevel;

pub(super) struct AnalyzeTerminalCaptures;

impl Analyze<&[Stmt]> for AnalyzeTerminalCaptures {
  type Facts = Registers;

  fn analyze(&self, arm: &[Stmt]) -> Registers {
    arm.iter().fold(Registers::EMPTY, |captured, stmt| {
      let used = match stmt {
        Stmt::If(test, yes, no) => {
          expression_captures(test) | captures_from_parent(yes) | captures_from_parent(no)
        }
        _ => new_captures(stmt),
      };
      captured | used
    })
  }
}

fn captures_from_parent(arm: &[Stmt]) -> Registers {
  let captured = captures(arm);
  let Some((
    Stmt::Close {
      slots,
      live_after,
      kind: CloseKind::Scope(_),
      ..
    },
    body,
  )) = arm.split_last()
  else {
    return captured;
  };
  // A slot written before use and closed inside this arm can hold a
  // different binding from the one used to evaluate the outer guard.
  let private = *slots & !(*live_after | before(body, Registers::EMPTY, Registers::ALL));
  captured & !private
}

pub(super) struct FoldPrivateCaptureSetup<'a> {
  pub incoming: Registers,
  pub captured: Registers,
  pub constants: &'a [Constant],
  pub optimization: OptimizationLevel,
}

impl Transform<&mut Vec<Stmt>> for FoldPrivateCaptureSetup<'_> {
  type Output = ();

  fn apply(&self, arm: &mut Vec<Stmt>) {
    let Some((end, needed)) = (AnalyzePrivateCaptureSetup {
      captured: self.captured,
      allow_branches: self.optimization == OptimizationLevel::Roundtrip,
    })
    .analyze(arm.as_slice()) else {
      return;
    };
    let settings = Simplification::new(
      self.constants,
      Registers::EMPTY,
      self.incoming,
      self.optimization,
    );
    let mut tail = arm.split_off(end);
    simplify(arm, needed, Registers::ALL, self.incoming, &settings);
    arm.append(&mut tail);
  }
}

struct AnalyzePrivateCaptureSetup {
  captured: Registers,
  allow_branches: bool,
}

impl Analyze<&[Stmt]> for AnalyzePrivateCaptureSetup {
  type Facts = Option<(usize, Registers)>;

  fn analyze(&self, arm: &[Stmt]) -> Self::Facts {
    for (index, statement) in arm.iter().enumerate() {
      let opened = captures(std::slice::from_ref(statement));
      if opened & self.captured != Registers::EMPTY {
        // Retain every value the capture or the rest of the arm can read.
        return (index > 0).then(|| {
          (
            index,
            before(&arm[index..], Registers::EMPTY, Registers::ALL),
          )
        });
      }
      if !matches!(statement, Stmt::Set(..) | Stmt::Call { .. })
        && !(self.allow_branches
          && opened == Registers::EMPTY
          && matches!(statement, Stmt::If(..) | Stmt::ElseIf(..)))
      {
        break;
      }
    }
    None
  }
}

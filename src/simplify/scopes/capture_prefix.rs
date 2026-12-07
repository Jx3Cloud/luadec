//! Fold temporary operands before recovering declarations of captured locals.

use super::super::{before, captures, simplify, Simplification};
use crate::func::Constant;
use crate::ir::Stmt;
use crate::pass::{Analyze, Transform};
use crate::registers::Registers;
use crate::source::OptimizationLevel;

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
      if !matches!(statement, Stmt::Set(..) | Stmt::Call { .. }) {
        break;
      }
    }
    None
  }
}

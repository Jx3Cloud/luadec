//! Recognize a sequence of predicates with common true and false successors.
//! Operand preparation can move into a short-circuit expression only if its
//! temporary writes cannot be observed after either edge.
use super::{binary, negate, rk, Expr, Lift, Stmt};
use crate::source::fields;
use std::collections::HashMap;

fn slot(r: usize) -> u128 {
  1u128.checked_shl(r as u32).unwrap_or(0)
}
fn range(first: usize, end: usize) -> u128 {
  (first..end.min(128)).fold(0, |bits, r| bits | slot(r))
}

pub(super) fn captures(f: &crate::func::Function) -> u128 {
  captures_in(f, 0..f.code.len())
}
pub(super) fn captures_in(f: &crate::func::Function, pcs: std::ops::Range<usize>) -> u128 {
  let mut captures = 0;
  for pc in pcs {
    let (op, _, _, _, child) = fields(f.code[pc]);
    if op == 36 {
      if let Some(child) = f.children.get(child) {
        for w in f.code.iter().skip(pc + 1).take(child.signature[0] as usize) {
          let (op, _, b, _, _) = fields(*w);
          if op == 0 {
            captures |= slot(b);
          }
        }
      }
    }
  }
  captures
}

impl Lift<'_> {
  pub(super) fn predicate(&self, pc: usize) -> Option<Expr> {
    let (op, a, b, c, _) = self.ins(pc)?;
    let operand = |r: usize| {
      if r < 256 {
        r < self.f.signature[3] as usize
      } else {
        r - 256 < self.f.constants.len()
      }
    };
    let (test, inverted) = match op {
      24 | 25 if operand(b) && operand(c) && b > c => {
        // Lua encodes x > y as LT y x. At this instruction both operands
        // are already values. Try the lower register first, which matches
        // the compiler's usual order of temporary allocation. Substitution
        // separately checks whether each producer can move into that order.
        (binary([">", ">="][op - 24], rk(c), rk(b)), a != 0)
      }
      23..=25 if operand(b) && operand(c) => {
        (binary(["==", "<", "<="][op - 23], rk(b), rk(c)), a != 0)
      }
      26 | 27 => {
        let r = if op == 26 { a } else { b };
        if r >= self.f.signature[3] as usize {
          return None;
        }
        (Expr::Reg(r), c != 0)
      }
      _ => return None,
    };
    Some(if inverted { negate(test) } else { test })
  }

  // Prove each scratch slot is overwritten or the function returns before a
  // read. Unknown instructions and the work limit conservatively stop folding.
  fn dead_on_edges(&self, test: usize, slots: u128) -> bool {
    if slots == 0 {
      return true;
    }
    if slots & self.all_captures != 0 {
      return false;
    }
    let Some(dest) = self.target(test + 1) else {
      return false;
    };
    self.dead_from(vec![(test + 2, slots), (dest, slots)])
  }

  pub(super) fn dead_from(&self, mut work: Vec<(usize, u128)>) -> bool {
    let mut seen = HashMap::<usize, u128>::new();
    while let Some((pc, remaining)) = work.pop() {
      let visited = seen.entry(pc).or_default();
      let remaining = remaining & !*visited;
      if remaining == 0 {
        continue;
      }
      *visited |= remaining;
      if seen.len() > 128 {
        return false;
      }
      let Some((op, a, b, c, _)) = self.ins(pc) else {
        return false;
      };
      let mut next = pc + 1;
      let (reads, writes) = match op {
        0 | 18..=20 => (slot(b), slot(a)),
        1 | 4 | 5 | 10 => (0, slot(a)),
        2 => {
          if c != 0 {
            next += 1;
          }
          (0, slot(a))
        }
        3 => (0, range(a, b + 1)),
        6 => (slot(b) | slot(c), slot(a)),
        7 | 8 => (slot(a), 0),
        9 => (slot(a) | slot(b) | slot(c), 0),
        11 => (slot(b) | slot(c), slot(a) | slot(a + 1)),
        12..=17 => (slot(b) | slot(c), slot(a)),
        21 => (range(b, c + 1), slot(a)),
        22 => {
          let Some(target) = self.target(pc) else {
            return false;
          };
          next = target;
          (0, 0)
        }
        23..=27 => {
          work.push((pc + 2, remaining));
          (
            match op {
              26 => slot(a),
              27 => slot(b),
              _ => slot(b) | slot(c),
            },
            0,
          )
        }
        28 if b > 0 && c > 0 => (range(a, a + b), range(a, a + c - 1)),
        29 | 30 => {
          let end = if b == 0 {
            128
          } else if op == 29 {
            a + b
          } else {
            a + b - 1
          };
          if remaining & range(a, end) != 0 {
            return false;
          }
          continue;
        }
        _ => return false,
      };
      if remaining & reads != 0 {
        return false;
      }
      work.push((next, remaining & !writes));
    }
    true
  }

  // A predicate jumps over its fallthrough arm when it is false. Adjacent
  // groups with a common exit form a short-circuit expression. Reducing a
  // group keeps the two exits of its rightmost test, so an earlier jump can
  // skip an entire parenthesized operand.
  pub(super) fn compound_guard(
    &mut self,
    first: usize,
    end: usize,
    depth: usize,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<(usize, Expr)> {
    let first_jump = local_target(self.target(first + 1)?);
    if first_jump <= first + 2 || first_jump > end {
      return None;
    }
    let mut groups = vec![Guard {
      condition: self.predicate(first)?,
      jump: first_jump,
    }];
    let mut start = first + 2;
    let mut best = None;
    for _ in 1..24 {
      let Some(test) = self.next_guard_test(start, end) else {
        break;
      };
      let jump = local_target(self.target(test + 1)?);
      let fallthrough = test + 2;
      if jump <= fallthrough || jump > end {
        break;
      }
      let Some(mut condition) = self.guard_operand(start, test, depth) else {
        break;
      };
      while let Some(left) = groups.last() {
        if left.jump != fallthrough && left.jump != jump {
          break;
        }
        let left = groups.pop().unwrap();
        condition = if left.jump == jump {
          binary("and", left.condition, condition)
        } else {
          binary("or", invert_guard(left.condition), condition)
        };
      }
      if groups.is_empty() {
        best = Some((test, condition.clone()));
      }
      groups.push(Guard { condition, jump });
      start = fallthrough;
    }
    best
  }

  fn next_guard_test(&self, start: usize, end: usize) -> Option<usize> {
    for pc in start..end.saturating_sub(1).min(start + 32) {
      let (op, _, b, c, _) = self.ins(pc)?;
      if matches!(op, 23..=26) {
        return (self.ins(pc + 1)?.0 == 22).then_some(pc);
      }
      if !(matches!(op, 0|1|4..=6|11..=21) || op == 2 && c == 0 || op == 28 && b > 0 && c == 2) {
        break;
      }
    }
    None
  }

  fn guard_operand(&mut self, start: usize, test: usize, depth: usize) -> Option<Expr> {
    let setup = self.region(start, test, depth + 1, None)?;
    let mut predicate = Stmt::If(self.predicate(test)?, Vec::new(), Vec::new());
    let mut written = 0;
    for stmt in setup.into_iter().rev() {
      let Stmt::Set(lhs, rhs) = stmt else {
        return None;
      };
      let ([Expr::Reg(r)], [value]) = (&lhs[..], &rhs[..]) else {
        return None;
      };
      if !crate::simplify::substitute(&mut predicate, *r, value, self.all_captures) {
        return None;
      }
      written |= slot(*r);
    }
    let Stmt::If(cond, _, _) = predicate else {
      unreachable!()
    };
    self.dead_on_edges(test, written).then_some(cond)
  }
}

struct Guard {
  condition: Expr,
  jump: usize,
}

// Only used in truth tests. Push the inversion down to the leaves so a
// grouped pair of comparisons can render as e.g. "a == b and c == d".
fn invert_guard(e: Expr) -> Expr {
  match e {
    Expr::Binary("and", a, b) => binary("or", invert_guard(*a), invert_guard(*b)),
    Expr::Binary("or", a, b) => binary("and", invert_guard(*a), invert_guard(*b)),
    e => negate(e),
  }
}

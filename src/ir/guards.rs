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
  let mut captures = 0;
  for (pc, word) in f.code.iter().enumerate() {
    let (op, _, _, _, child) = fields(*word);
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
    let mut work = vec![(test + 2, slots), (dest, slots)];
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

  pub(super) fn compound_guard(
    &mut self,
    first: usize,
    end: usize,
    depth: usize,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<(usize, Expr)> {
    let mut tests = vec![(first, first, local_target(self.target(first + 1)?))];
    let mut limit = end.min(tests[0].2);
    let mut start = first + 2;
    let mut matched = 0;
    while tests.len() < 24 {
      let mut pc = start;
      while pc + 1 < limit && pc - start < 32 {
        let (op, _, b, c, _) = self.ins(pc)?;
        if matches!(op, 23..=26) {
          break;
        }
        if !(matches!(op, 0|1|4..=6|11..=21) || op == 2 && c == 0 || op == 28 && b > 0 && c == 2) {
          return finish_guard(self, &tests[..matched], depth);
        }
        pc += 1;
      }
      if pc + 1 >= limit || !matches!(self.ins(pc)?.0, 23..=26) || self.ins(pc + 1)?.0 != 22 {
        break;
      }
      let jump = local_target(self.target(pc + 1)?);
      if jump <= pc + 2 || jump > end {
        break;
      }
      let common = tests
        .iter()
        .all(|&(_, _, dest)| dest == pc + 2 || dest == jump);
      tests.push((start, pc, jump));
      if common {
        matched = tests.len();
      }
      start = pc + 2;
      limit = limit.min(jump);
    }
    finish_guard(self, &tests[..matched], depth)
  }
}

fn finish_guard(
  lift: &mut Lift<'_>,
  tests: &[(usize, usize, usize)],
  depth: usize,
) -> Option<(usize, Expr)> {
  let (_, last, _) = *tests.last()?;
  let mut result = None;
  for &(start, test, jump) in tests.iter().rev() {
    let setup = lift.region(start, test, depth + 1, None)?;
    let mut predicate = Stmt::If(lift.predicate(test)?, Vec::new(), Vec::new());
    let mut written = 0;
    for stmt in setup.into_iter().rev() {
      let Stmt::Set(lhs, rhs) = stmt else {
        return None;
      };
      let ([Expr::Reg(r)], [value]) = (&lhs[..], &rhs[..]) else {
        return None;
      };
      if !crate::simplify::substitute(&mut predicate, *r, value, lift.all_captures) {
        return None;
      }
      written |= slot(*r);
    }
    if !lift.dead_on_edges(test, written) {
      return None;
    }
    let Stmt::If(cond, _, _) = predicate else {
      unreachable!()
    };
    result = Some(match result {
      None => cond,
      Some(rhs) if jump == last + 2 => binary("or", negate(cond), rhs),
      Some(rhs) => binary("and", cond, rhs),
    });
  }
  Some((last, result?))
}

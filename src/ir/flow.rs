//! Register capture and liveness along Lua 5.1 control-flow edges.
use super::Lift;
use crate::source::fields;
use std::collections::HashMap;

pub(super) fn slot(r: usize) -> u128 {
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
  // Folding across a back-edge target would move a one-time guard into
  // the repeated condition, or remove the entry point of the loop.
  pub(super) fn crosses_loop_header(&self, start: usize, end: usize) -> bool {
    let headers = self.loop_headers.get_or_init(|| {
      let mut headers: Vec<_> = self
        .f
        .code
        .iter()
        .enumerate()
        .filter_map(|(pc, w)| {
          if !matches!(w & 63, 22 | 31 | 32) {
            return None;
          }
          self.target(pc).filter(|&to| to <= pc)
        })
        .collect();
      headers.sort_unstable();
      headers.dedup();
      headers
    });
    headers
      .get(headers.partition_point(|&pc| pc <= start))
      .is_some_and(|&pc| pc < end)
  }

  // Propagate each local capture from its CLOSURE until CLOSE or return.
  // A capture created later can already be open here on a loop back edge.
  pub(super) fn captured_at(&self, pc: usize) -> u128 {
    if self.all_captures == 0 {
      return 0;
    }
    let open = self.open_at.get_or_init(|| {
      let mut open = vec![0; self.f.code.len()];
      let mut work = Vec::new();
      for (pc, word) in self.f.code.iter().enumerate() {
        let (op, _, _, _, child) = fields(*word);
        if op == 36 {
          if let Some(child) = self.f.children.get(child) {
            work.push((
              pc + 1 + usize::from(child.signature[0]),
              captures_in(self.f, pc..pc + 1),
            ));
          }
        }
      }
      while let Some((pc, bits)) = work.pop() {
        let Some(seen) = open.get_mut(pc) else {
          continue;
        };
        let bits = bits & !*seen;
        if bits == 0 {
          continue;
        }
        *seen |= bits;
        let (op, a, _, c, bx) = fields(self.f.code[pc]);
        match op {
          29 | 30 => {}
          22 | 31 | 32 => {
            if let Some(target) = self.target(pc) {
              work.push((target, bits));
            }
            if op == 31 {
              work.push((pc + 1, bits));
            }
          }
          23..=27 | 33 => work.extend([(pc + 1, bits), (pc + 2, bits)]),
          2 if c != 0 => work.push((pc + 2, bits)),
          34 if c == 0 => work.push((pc + 2, bits)),
          35 => work.push((pc + 1, bits & !u128::MAX.checked_shl(a as u32).unwrap_or(0))),
          36 => {
            if let Some(child) = self.f.children.get(bx) {
              work.push((pc + 1 + usize::from(child.signature[0]), bits));
            }
          }
          _ => work.push((pc + 1, bits)),
        }
      }
      open
    });
    open[pc]
  }

  // Prove each scratch slot is overwritten or the function returns before a
  // read. Unknown instructions and the work limit conservatively stop folding.
  pub(super) fn dead_on_edges(&self, test: usize, slots: u128) -> bool {
    if slots == 0 {
      return true;
    }
    if slots & self.captured_at(test) != 0 {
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
      let Some((op, a, b, c, bx)) = self.ins(pc) else {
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
          // TESTSET only copies its operand on the edge that takes the JMP.
          work.push((pc + 2, remaining));
          (
            match op {
              26 => slot(a),
              27 => slot(b),
              _ => slot(b) | slot(c),
            },
            if op == 27 { slot(a) } else { 0 },
          )
        }
        28 => (
          range(a, if b == 0 { 128 } else { a + b }),
          range(a, a + c.saturating_sub(1)),
        ),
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
        31 | 32 => {
          let Some(target) = self.target(pc) else {
            return false;
          };
          if op == 31 {
            work.push((pc + 1, remaining));
          }
          next = target;
          (
            range(a, a + 3),
            if op == 31 {
              slot(a) | slot(a + 3)
            } else {
              range(a, a + 3)
            },
          )
        }
        33 => {
          let results = range(a + 3, a + 3 + c);
          work.push((pc + 2, remaining & !results));
          (range(a, a + 3), results | slot(a + 2))
        }
        34 => {
          next += usize::from(c == 0);
          (range(a, if b == 0 { 128 } else { a + b + 1 }), 0)
        }
        35 => (self.captured_at(pc) & range(a, 128), 0),
        36 => {
          let Some(child) = self.f.children.get(bx) else {
            return false;
          };
          next += child.signature[0] as usize;
          (captures_in(self.f, pc..pc + 1), slot(a))
        }
        37 => (0, range(a, a + b.saturating_sub(1))),
        _ => return false,
      };
      if remaining & reads != 0 {
        return false;
      }
      work.push((next, remaining & !writes));
    }
    true
  }
}

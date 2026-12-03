//! Register capture and liveness along Lua 5.1 control-flow edges.
use super::Lift;
use crate::registers::{range, slot, Registers};
use crate::source::fields;
use std::collections::{BTreeMap, BTreeSet, HashMap};

pub(super) fn captures(f: &crate::func::Function) -> Registers {
  captures_in(f, 0..f.code.len())
}
pub(super) fn captures_in(f: &crate::func::Function, pcs: std::ops::Range<usize>) -> Registers {
  let mut captures = Registers::EMPTY;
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
  // The lowest pending PC can only reach later instructions in a forward
  // region. Once a single PC remains, both arms meet there or have exited.
  pub(super) fn forward_join(
    &self,
    fall: usize,
    jump: usize,
    end: usize,
    loop_exit: Option<usize>,
    local_target: impl Fn(usize) -> usize,
  ) -> Option<usize> {
    let mut pending = BTreeSet::from([fall, jump]);
    for _ in 0..256 {
      let pc = pending.pop_first()?;
      if pending.is_empty() {
        return Some(pc);
      }
      let (op, _, _, c, bx) = self.ins(pc)?;
      let next = match op {
        2 if c != 0 => pc + 2,
        22 => local_target(self.target(pc)?),
        23..=27 => {
          if self.ins(pc + 1)?.0 != 22 {
            return None;
          }
          let target = local_target(self.target(pc + 1)?);
          if Some(target) != loop_exit {
            if target <= pc || target > end {
              return None;
            }
            pending.insert(target);
          }
          pc + 2
        }
        29 | 30 => continue, // A returning path cannot reach the continuation.
        31..=33 => return None,
        34 if c == 0 => pc + 2,
        36 => pc + 1 + usize::from(self.f.children.get(bx)?.signature[0]),
        0..=37 => pc + 1,
        _ => return None,
      };
      if Some(next) == loop_exit {
        continue;
      }
      if next <= pc || next > end {
        return None;
      }
      pending.insert(next);
    }
    None
  }

  pub(super) fn loop_headers(&self) -> &BTreeMap<usize, usize> {
    self.loop_headers.get_or_init(|| {
      self
        .f
        .code
        .iter()
        .enumerate()
        .filter_map(|(pc, w)| {
          if !matches!(w & 63, 22 | 31 | 32) {
            return None;
          }
          self
            .target(pc)
            .filter(|&to| to <= pc)
            .map(|head| (head, pc))
        })
        .collect()
    })
  }
  // Folding across a back-edge target would move a one-time guard into
  // the repeated condition, or remove the entry point of the loop.
  pub(super) fn crosses_loop_header(&self, start: usize, end: usize) -> bool {
    self
      .loop_headers()
      .range(..end)
      .next_back()
      .is_some_and(|(&head, _)| head > start)
  }

  pub(super) fn unconditional_back_edge(&self, pc: usize) -> Option<usize> {
    if self.ins(pc)?.0 != 22
      || pc
        .checked_sub(1)
        .and_then(|prev| self.ins(prev))
        .is_some_and(|i| matches!(i.0, 23..=27 | 33))
    {
      return None;
    }
    self.target(pc).filter(|&head| head <= pc)
  }

  // Propagate each local capture from its CLOSURE until CLOSE or return.
  // A capture created later can already be open here on a loop back edge.
  pub(super) fn captured_at(&self, pc: usize) -> Registers {
    if self.all_captures == Registers::EMPTY {
      return Registers::EMPTY;
    }
    let open = self.open_at.get_or_init(|| {
      let mut open = vec![Registers::EMPTY; self.f.code.len()];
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
        if bits == Registers::EMPTY {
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
          35 => work.push((pc + 1, bits & Registers::below(a))),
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
  pub(super) fn dead_on_edges(&self, test: usize, slots: Registers) -> bool {
    if slots == Registers::EMPTY {
      return true;
    }
    if slots & self.captured_at(test) != Registers::EMPTY {
      return false;
    }
    let Some(dest) = self.target(test + 1) else {
      return false;
    };
    self.dead_from(vec![(test + 2, slots), (dest, slots)])
  }

  pub(super) fn dead_from(&self, mut work: Vec<(usize, Registers)>) -> bool {
    let mut seen = HashMap::<usize, Registers>::new();
    while let Some((pc, remaining)) = work.pop() {
      let visited = seen.entry(pc).or_default();
      let remaining = remaining & !*visited;
      if remaining == Registers::EMPTY {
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
        1 | 4 | 5 | 10 => (Registers::EMPTY, slot(a)),
        2 => {
          if c != 0 {
            next += 1;
          }
          (Registers::EMPTY, slot(a))
        }
        3 => (Registers::EMPTY, range(a, b + 1)),
        6 => (slot(b) | slot(c), slot(a)),
        7 | 8 => (slot(a), Registers::EMPTY),
        9 => (slot(a) | slot(b) | slot(c), Registers::EMPTY),
        11 => (slot(b) | slot(c), slot(a) | slot(a + 1)),
        12..=17 => (slot(b) | slot(c), slot(a)),
        21 => (range(b, c + 1), slot(a)),
        22 => {
          let Some(target) = self.target(pc) else {
            return false;
          };
          next = target;
          (Registers::EMPTY, Registers::EMPTY)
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
            if op == 27 { slot(a) } else { Registers::EMPTY },
          )
        }
        28 => (
          range(a, if b == 0 { 256 } else { a + b }),
          range(a, a + c.saturating_sub(1)),
        ),
        29 | 30 => {
          let end = if b == 0 {
            256
          } else if op == 29 {
            a + b
          } else {
            a + b - 1
          };
          if remaining & range(a, end) != Registers::EMPTY {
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
          (
            range(a, if b == 0 { 256 } else { a + b + 1 }),
            Registers::EMPTY,
          )
        }
        35 => (self.captured_at(pc) & range(a, 256), Registers::EMPTY),
        36 => {
          let Some(child) = self.f.children.get(bx) else {
            return false;
          };
          next += child.signature[0] as usize;
          (captures_in(self.f, pc..pc + 1), slot(a))
        }
        37 => (Registers::EMPTY, range(a, a + b.saturating_sub(1))),
        _ => return false,
      };
      if remaining & reads != Registers::EMPTY {
        return false;
      }
      work.push((next, remaining & !writes));
    }
    true
  }
}

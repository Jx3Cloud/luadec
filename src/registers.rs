//! Lua 5.1 register operands are eight bits. RK operands above 255 are constants.
use std::ops::{BitAnd, BitAndAssign, BitOr, BitOrAssign, Not};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(crate) struct Registers(u128, u128);

impl Registers {
  pub const EMPTY: Self = Self(0, 0);
  pub const ALL: Self = Self(u128::MAX, u128::MAX);

  pub fn below(end: usize) -> Self {
    let mask = |n: usize| u128::MAX.checked_shr(128 - n.min(128) as u32).unwrap_or(0);
    Self(mask(end), mask(end.saturating_sub(128)))
  }
  pub fn count(self) -> usize {
    (self.0.count_ones() + self.1.count_ones()) as usize
  }
  pub fn contains(self, r: usize) -> bool {
    self & slot(r) != Self::EMPTY
  }

  pub fn iter(self) -> impl Iterator<Item = usize> {
    [self.0, self.1]
      .into_iter()
      .enumerate()
      .flat_map(|(word, mut bits)| {
        std::iter::from_fn(move || {
          if bits == 0 {
            return None;
          }
          let slot = bits.trailing_zeros() as usize;
          bits &= bits - 1;
          Some(word * 128 + slot)
        })
      })
  }
}

pub(crate) fn slot(r: usize) -> Registers {
  match r {
    0..128 => Registers(1 << r, 0),
    128..256 => Registers(0, 1 << (r - 128)),
    _ => Registers::EMPTY,
  }
}
pub(crate) fn range(start: usize, end: usize) -> Registers {
  Registers::below(end) & !Registers::below(start)
}
impl BitAnd for Registers {
  type Output = Self;
  fn bitand(self, rhs: Self) -> Self {
    Self(self.0 & rhs.0, self.1 & rhs.1)
  }
}
impl BitOr for Registers {
  type Output = Self;
  fn bitor(self, rhs: Self) -> Self {
    Self(self.0 | rhs.0, self.1 | rhs.1)
  }
}
impl Not for Registers {
  type Output = Self;
  fn not(self) -> Self {
    Self(!self.0, !self.1)
  }
}
impl BitAndAssign for Registers {
  fn bitand_assign(&mut self, rhs: Self) {
    *self = *self & rhs
  }
}
impl BitOrAssign for Registers {
  fn bitor_assign(&mut self, rhs: Self) {
    *self = *self | rhs
  }
}

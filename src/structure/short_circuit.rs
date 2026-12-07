//! Reduce forward test edges while leaving operand construction to the caller.

pub(crate) const MAX_GUARD_TERMS: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ShortCircuit {
  And,
  // The left operand uses its jump edge. The right uses its fallthrough edge.
  Or,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum GuardExpr {
  Test { start: usize, test: usize },
  Join(ShortCircuit, Box<GuardExpr>, Box<GuardExpr>),
}

impl GuardExpr {
  pub fn join(op: ShortCircuit, left: Self, right: Self) -> Self {
    Self::Join(op, Box::new(left), Box::new(right))
  }

  pub fn first_operand(&self) -> (usize, usize) {
    match self {
      Self::Test { start, test } => (*start, *test),
      Self::Join(_, left, _) => left.first_operand(),
    }
  }

  pub fn first_test(&self) -> usize {
    self.first_operand().1
  }
}

/// Each operand describes its fallthrough outcome. The other outcome jumps.
pub(crate) struct GuardReducer<T> {
  pending: Vec<(usize, T)>,
}

impl<T> GuardReducer<T> {
  pub fn new() -> Self {
    Self {
      pending: Vec::new(),
    }
  }

  pub fn push(
    &mut self,
    fallthrough: usize,
    jump: usize,
    mut term: T,
    join: impl Fn(ShortCircuit, T, T) -> T,
  ) {
    while let Some((left_jump, _)) = self.pending.last() {
      let op = if *left_jump == jump {
        ShortCircuit::And
      } else if *left_jump == fallthrough {
        ShortCircuit::Or
      } else {
        break;
      };
      let (_, left) = self.pending.pop().unwrap();
      term = join(op, left, term);
    }
    self.pending.push((jump, term));
  }

  pub fn reduced(&self) -> Option<(usize, &T)> {
    let [(jump, term)] = self.pending.as_slice() else {
      return None;
    };
    Some((*jump, term))
  }
}

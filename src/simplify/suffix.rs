//! Keep statement order and live-out facts together during a backward sweep.

use super::live_in;
use crate::ir::Stmt;
use crate::registers::Registers as Live;

pub(super) struct AnalyzedSuffix {
  entries: Vec<(Stmt, Live)>,
  pub live_in: Live,
  pub on_break: Live,
  pub pins: Live,
}

impl AnalyzedSuffix {
  pub fn new(capacity: usize, exit: Live, on_break: Live, pins: Live) -> Self {
    Self {
      entries: Vec::with_capacity(capacity),
      live_in: exit,
      on_break,
      pins,
    }
  }

  pub fn entries(&self) -> &[(Stmt, Live)] {
    &self.entries
  }

  pub fn prepend(&mut self, statement: Stmt) {
    let after = self.live_in;
    self.live_in = live_in(&statement, after, self.on_break) | self.pins;
    self.entries.push((statement, after));
  }

  // Entries are stored in reverse order. The edit reaches the consumer first.
  pub fn edit_consumer(&mut self) -> SuffixEdit<'_> {
    SuffixEdit {
      entries: &mut self.entries,
    }
  }

  pub fn refresh_entry(&mut self) {
    let (nearest, after) = self
      .entries
      .last()
      .expect("only an existing consumer can be edited");
    self.live_in = live_in(nearest, *after, self.on_break) | self.pins;
  }

  pub fn consume(&mut self, count: usize) -> impl Iterator<Item = Stmt> + '_ {
    let start = self.entries.len() - count;
    self.live_in = self.entries[start].1;
    self
      .entries
      .drain(start..)
      .rev()
      .map(|(statement, _)| statement)
  }

  pub fn into_statements(self) -> impl Iterator<Item = Stmt> {
    self
      .entries
      .into_iter()
      .rev()
      .map(|(statement, _)| statement)
  }
}

pub(super) struct SuffixEdit<'a> {
  entries: &'a mut [(Stmt, Live)],
}

pub(super) struct Consumer<'a> {
  pub statement: &'a mut Stmt,
  pub live_out: Live,
  pub later: &'a [(Stmt, Live)],
}

impl SuffixEdit<'_> {
  pub fn entries(&self) -> &[(Stmt, Live)] {
    self.entries
  }

  pub fn consumer(&mut self) -> Option<Consumer<'_>> {
    let ((statement, live_out), later) = self.entries.split_last_mut()?;
    Some(Consumer {
      statement,
      live_out: *live_out,
      later,
    })
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::ir::Expr;
  use crate::registers::slot;

  #[test]
  fn taking_ordered_operands_carries_their_live_out_to_the_remaining_suffix() {
    let assign = |to, from| Stmt::Set(vec![Expr::Reg(to)], vec![Expr::Reg(from)]);
    let returned = |r| Stmt::Return {
      base: Some(r),
      values: vec![Expr::Reg(r)],
    };
    let mut suffix = AnalyzedSuffix::new(3, Live::EMPTY, Live::EMPTY, Live::EMPTY);
    suffix.prepend(returned(2));
    suffix.prepend(assign(2, 1));
    suffix.prepend(assign(1, 0));
    assert_eq!(suffix.live_in, slot(0));
    assert_eq!(
      suffix.consume(2).collect::<Vec<_>>(),
      [assign(1, 0), assign(2, 1)]
    );
    assert_eq!(suffix.live_in, slot(2));
    *suffix.edit_consumer().consumer().unwrap().statement = returned(3);
    suffix.refresh_entry();
    assert_eq!(suffix.live_in, slot(3));
  }
}

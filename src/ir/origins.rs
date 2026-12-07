//! Track which bytecode instructions produced the current statement suffix.
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct StatementOrigin {
  pub statement: usize,
  pub instruction: usize,
}

#[derive(Clone, Copy)]
pub(super) struct OperandGroup {
  pub origin: StatementOrigin,
  pub continuation: usize,
}

pub(super) struct StatementOrigins {
  next: (usize, usize),
  operands: Vec<StatementOrigin>,
  constructors: BTreeMap<usize, StatementOrigin>,
}

impl StatementOrigins {
  pub fn new(start: usize) -> Self {
    Self {
      next: (start, 0),
      operands: Vec::new(),
      constructors: BTreeMap::new(),
    }
  }

  pub fn begin_instruction(&mut self, pc: usize, statement: usize, record_operand: bool) {
    // A lifted branch or loop can skip instructions or append statements.
    // Its predecessor's operand window cannot continue on this path.
    if self.next != (pc, statement) {
      self.operands.clear();
      self.constructors.clear();
    }
    if record_operand
      && self
        .operands
        .last()
        .is_none_or(|origin| origin.statement != statement)
    {
      self.operands.push(StatementOrigin {
        statement,
        instruction: pc,
      });
    }
  }

  pub fn advance(&mut self, pc: usize, statements: usize) {
    self.next = (pc, statements);
  }

  pub fn finish_instruction(
    &mut self,
    next: usize,
    statements: usize,
    keeps_operands: bool,
    keeps_constructors: bool,
  ) {
    if !keeps_operands {
      self.operands.clear();
    }
    if !keeps_constructors {
      self.constructors.clear();
    }
    self.advance(next, statements);
  }

  pub fn materialized_operand(&mut self, first: usize, join: usize, statement: usize) {
    self.operands.push(StatementOrigin {
      statement,
      instruction: first,
    });
    self.advance(join, statement + 1);
  }

  pub fn restart_operands(&mut self, statement: usize, instruction: usize) {
    self.operands.clear();
    self.operands.push(StatementOrigin {
      statement,
      instruction,
    });
  }

  pub fn operand_at(&self, statement: usize) -> Option<StatementOrigin> {
    let index = self
      .operands
      .binary_search_by_key(&statement, |origin| origin.statement)
      .ok()?;
    Some(self.operands[index])
  }

  pub fn starts_at_function_entry(&self) -> bool {
    self.operands.first()
      == Some(&StatementOrigin {
        statement: 0,
        instruction: 0,
      })
  }

  pub fn record_constructor(&mut self, register: usize, statement: usize, instruction: usize) {
    self.constructors.insert(
      register,
      StatementOrigin {
        statement,
        instruction,
      },
    );
  }

  pub fn constructor_at(&self, register: usize) -> Option<StatementOrigin> {
    self.constructors.get(&register).copied()
  }

  pub fn replace_suffix(&mut self, start: usize, continues_constructor: bool) {
    // The replacement retains the first instruction's origin. A folded
    // list batch can still receive another SETLIST for the same table.
    self.operands.retain(|origin| origin.statement <= start);
    self.constructors.retain(|_, origin| {
      origin.statement < start || continues_constructor && origin.statement == start
    });
  }

  pub fn complete_assignment(&mut self, start: usize) {
    self.operands.clear();
    self
      .constructors
      .retain(|_, origin| origin.statement < start);
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  #[test]
  fn an_open_result_keeps_the_start_of_its_operand_setup() {
    let mut origins = StatementOrigins::new(0);
    origins.begin_instruction(0, 0, true);
    origins.finish_instruction(1, 1, true, true);
    origins.begin_instruction(1, 1, true);
    origins.advance(2, 1);
    origins.begin_instruction(2, 1, true);
    assert_eq!(origins.operand_at(1).unwrap().instruction, 1);

    origins.materialized_operand(3, 7, 2);
    origins.begin_instruction(7, 3, true);
    assert_eq!(origins.operand_at(2).unwrap().instruction, 3);
    assert!(origins.starts_at_function_entry());
  }

  #[test]
  fn folding_a_list_batch_preserves_the_table_until_its_origin_is_replaced() {
    let mut origins = StatementOrigins::new(0);
    origins.begin_instruction(0, 0, true);
    origins.record_constructor(2, 0, 0);
    origins.replace_suffix(0, true);
    assert_eq!(origins.constructor_at(2), origins.operand_at(0));
    origins.replace_suffix(0, false);
    assert!(origins.constructor_at(2).is_none());
    assert!(origins.operand_at(0).is_some());

    origins.finish_instruction(1, 1, true, true);
    origins.record_constructor(3, 1, 1);
    origins.begin_instruction(1, 2, true);
    assert!(origins.operand_at(0).is_none());
    assert!(origins.constructor_at(3).is_none());
  }
}

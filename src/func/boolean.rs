use super::Function;
use crate::source::fields;

#[derive(PartialEq, Eq)]
enum Instruction<'a> {
  Words(&'a [u32]),
  Jump {
    opcode_and_register: u32,
    target: usize,
  },
  Boolean {
    input: usize,
    result: usize,
    inverted: bool,
  },
}

impl Function {
  /// Check the instructions of this prototype after collapsing equivalent
  /// Lua 5.1 boolean conversions. The caller compares number models and children.
  pub fn instructions_differ_only_in_boolean_coercion(&self, other: &Self) -> bool {
    self.code != other.code
      && self.signature == other.signature
      && self.constants == other.constants
      && matches!((normalized(self), normalized(other)), (Some(a), Some(b)) if a == b)
  }
}

pub(crate) fn jump_target(code: &[u32], pc: usize) -> Option<usize> {
  let (_, _, _, _, bx) = fields(*code.get(pc)?);
  (pc + 1).checked_add_signed(bx as isize - 131_071)
}

// The parser lowers `value and true or false` through conditional lists.
// Lua 5.1.4 can jump unconditionally from the literal true. Lua 5.1.5
// writes true and tests it before joining the false edge.
pub(crate) fn literal_boolean_tail(code: &[u32], pc: usize) -> Option<(usize, usize)> {
  let word = |offset| code.get(pc + offset).copied().map(fields);
  let jump = |from, to| {
    matches!(word(from), Some((22, 0, ..))) && jump_target(code, pc + from) == Some(pc + to)
  };
  let (result, len) = if jump(1, 3) {
    let (2, result, 0, 0, _) = word(3)? else {
      return None;
    };
    if !jump(2, 6)
      || !jump(4, 7)
      || !matches!(word(5), Some((2, r, 0, 1, _)) if r == result)
      || !matches!(word(6), Some((2, r, 1, 0, _)) if r == result)
    {
      return None;
    }
    (result, 7)
  } else {
    let (2, result, 1, 0, _) = word(2)? else {
      return None;
    };
    if !jump(1, 5)
      || !matches!(word(3), Some((26, r, 0, 1, _)) if r == result)
      || !jump(4, 6)
      || !matches!(word(5), Some((2, r, 0, 0, _)) if r == result)
    {
      return None;
    }
    (result, 6)
  };
  Some((result, pc + len))
}

fn coercion(code: &[u32], pc: usize, stack: usize) -> Option<(Instruction<'_>, usize)> {
  let (input, result, inverted, len) = match fields(code[pc]) {
    (19, dst, src, 0, _) => {
      let doubled = code
        .get(pc + 1)
        .is_some_and(|word| matches!(fields(*word), (19, a, b, 0, _) if a == dst && b == dst));
      (src, dst, !doubled, 1 + usize::from(doubled))
    }
    (26, input, 0, sense @ 0..=1, _) => {
      let (result, end) = literal_boolean_tail(code, pc)?;
      (input, result, sense != 0, end - pc)
    }
    _ => return None,
  };
  (input < stack && result < stack).then_some((
    Instruction::Boolean {
      input,
      result,
      inverted,
    },
    len,
  ))
}

fn normalized(f: &Function) -> Option<Vec<Instruction<'_>>> {
  let code = &f.code;
  let mut instructions = Vec::new();
  let mut starts = vec![None; code.len()];
  let mut skips = Vec::new();
  let mut pc = 0;
  let mut has_coercion = false;
  while pc < code.len() {
    starts[pc] = Some(instructions.len());
    if let Some((instruction, words)) = coercion(code, pc, usize::from(f.signature[3])) {
      instructions.push(instruction);
      has_coercion = true;
      pc += words;
      continue;
    }
    let (op, _, _, c, bx) = fields(code[pc]);
    let words = match op {
      34 if c == 0 => 2,
      36 => 1 + usize::from(f.children.get(bx)?.signature[0]),
      0..=37 => 1,
      _ => return None,
    };
    let instruction = if matches!(op, 22 | 31 | 32) {
      Instruction::Jump {
        opcode_and_register: code[pc] & 0x3fff,
        target: jump_target(code, pc)?,
      }
    } else {
      if matches!(op, 23..=27 | 33) && code.get(pc + 1).is_none_or(|word| word & 63 != 22) {
        return None;
      }
      if matches!(op, 23..=27 | 33) || op == 2 && c != 0 {
        skips.push((pc + 2, instructions.len() + 2));
      }
      Instruction::Words(code.get(pc..pc + words)?)
    };
    instructions.push(instruction);
    pc += words;
  }
  // A branch must still reach the same instruction after the words inside a
  // conversion have been collapsed. This also excludes entries into its body.
  if !has_coercion
    || skips
      .iter()
      .any(|&(pc, index)| starts.get(pc) != Some(&Some(index)))
  {
    return None;
  }
  for instruction in &mut instructions {
    if let Instruction::Jump { target, .. } = instruction {
      *target = (*starts.get(*target)?)?;
    }
  }
  Some(instructions)
}

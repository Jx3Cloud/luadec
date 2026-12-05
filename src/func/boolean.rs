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
  },
}

impl Function {
  /// Check the instructions of this prototype after collapsing two equivalent
  /// Lua 5.1 boolean conversions. The caller compares number models and children.
  pub fn instructions_differ_only_in_boolean_coercion(&self, other: &Self) -> bool {
    self.code != other.code
      && self.signature == other.signature
      && self.constants == other.constants
      && matches!((normalized(self), normalized(other)), (Some(a), Some(b)) if a == b)
  }
}

fn jump_target(code: &[u32], pc: usize) -> Option<usize> {
  let (_, _, _, _, bx) = fields(*code.get(pc)?);
  (pc + 1).checked_add_signed(bx as isize - 131_071)
}

fn coercion(code: &[u32], pc: usize, stack: usize) -> Option<(Instruction<'_>, usize)> {
  let (op, a, b, c, _) = fields(code[pc]);
  let (input, result, len) = match op {
    19 if c == 0
      && matches!(fields(*code.get(pc + 1)?), (19, dst, src, 0, _) if dst == a && src == a) =>
    {
      (b, a, 2)
    }
    26 if b == 0 && c == 0 => {
      let load = |offset| fields(code[pc + offset]);
      code.get(pc + 6)?;
      let (2, dst, 0, 0, _) = load(3) else {
        return None;
      };
      if !matches!(load(5), (2, r, 0, 1, _) if r == dst)
        || !matches!(load(6), (2, r, 1, 0, _) if r == dst)
        || ![(1, 3), (2, 6), (4, 7)].into_iter().all(|(from, to)| {
          matches!(load(from), (22, 0, ..)) && jump_target(code, pc + from) == Some(pc + to)
        })
      {
        return None;
      }
      (a, dst, 7)
    }
    _ => return None,
  };
  (input < stack && result < stack).then_some((Instruction::Boolean { input, result }, len))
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

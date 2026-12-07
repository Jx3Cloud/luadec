use anyhow::{bail, ensure, Context, Result};

pub(crate) mod boolean;
mod references;

pub const LUA: &[u8; 4] = b"\x1bLua";

/// The six scalar settings in the Lua 5.1 chunk header. Sizes are bytes.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Layout {
  pub little_endian: bool,
  pub int: u8,
  pub size_t: u8,
  pub instruction: u8,
  pub number: u8,
  pub integral: bool,
}

impl Layout {
  pub fn parse(input: &[u8]) -> Result<Self> {
    ensure!(input.starts_with(LUA), "missing Lua signature");
    let h = input.get(4..12).context("truncated Lua header")?;
    ensure!(
      h[0] == 0x51 && h[1] == 0,
      "unsupported Lua version/format {:02x}/{}",
      h[0],
      h[1]
    );
    ensure!(h[2] <= 1 && h[7] <= 1, "invalid Lua header flags");
    ensure!(
      [2, 4, 8].contains(&h[3]) && [2, 4, 8].contains(&h[4]),
      "unsupported int/size_t widths {}/{}",
      h[3],
      h[4]
    );
    ensure!(
      [4, 8].contains(&h[5]),
      "unsupported instruction width {}",
      h[5]
    );
    ensure!(
      [4, 8].contains(&h[6]) || (h[7] == 1 && [1, 2].contains(&h[6])),
      "unsupported number width {}",
      h[6]
    );
    Ok(Self {
      little_endian: h[2] == 1,
      int: h[3],
      size_t: h[4],
      instruction: h[5],
      number: h[6],
      integral: h[7] == 1,
    })
  }

  fn header(self) -> [u8; 12] {
    [
      27,
      76,
      117,
      97,
      81,
      0,
      self.little_endian as u8,
      self.int,
      self.size_t,
      self.instruction,
      self.number,
      self.integral as u8,
    ]
  }
}

pub struct Chunk {
  pub layout: Layout,
  pub main: Function,
}

pub struct Function {
  pub source: Vec<u8>, // serialized bytes including the terminator, empty means inherited
  pub first_line: u64,
  pub last_line: u64,
  pub signature: [u8; 4], // upvalues, parameters, vararg flags, stack
  pub code: Vec<u32>,
  pub constants: Vec<Constant>,
  pub children: Vec<Function>,
  pub lines: Vec<u64>,
  pub locals: Vec<(Vec<u8>, u64, u64)>,
  pub upvalues: Vec<Vec<u8>>,
}

impl Function {
  pub(crate) fn same_prototype_code(&self, other: &Self) -> bool {
    self.signature == other.signature
      && self.code == other.code
      && self.constants == other.constants
      && self.children.len() == other.children.len()
  }

  pub(super) fn initial_write_base(&self, pc: usize) -> Option<usize> {
    let (op, a, ..) = crate::bytecode::fields(*self.code.get(pc)?);
    // An eligible entry instruction writes at A or above. Earlier slots
    // can hold locals initialized to nil by the VM on function entry.
    (self.signature[2] & 4 == 0 && matches!(op, 0..=6 | 10..=21 | 37)).then_some(a)
  }

  /// Compare executable instructions while allowing a differing suffix that
  /// control flow cannot reach. Callers must also compare Lua number models.
  pub fn differs_only_after_last_reachable_instruction(&self, other: &Self) -> bool {
    self.signature == other.signature
      && self.constants == other.constants
      && self.children.len() == other.children.len()
      && (self.code == other.code
        || crate::bytecode::InstructionGraph::new(self).stays_in_prefix(
          self
            .code
            .iter()
            .zip(&other.code)
            .take_while(|(a, b)| a == b)
            .count(),
        ))
      && self
        .children
        .iter()
        .zip(&other.children)
        .all(|(a, b)| a.differs_only_after_last_reachable_instruction(b))
  }
}

#[derive(PartialEq, Eq)]
pub enum Constant {
  Nil,
  Bool(bool),
  Number(u64), // original bits, including integer and NaN payloads
  String(Vec<u8>),
}

struct Reader<'a> {
  data: &'a [u8],
  layout: Layout,
}

impl<'a> Reader<'a> {
  fn take(&mut self, n: usize) -> Result<&'a [u8]> {
    let (head, tail) = self.data.split_at_checked(n).context("truncated chunk")?;
    self.data = tail;
    Ok(head)
  }

  fn byte(&mut self) -> Result<u8> {
    Ok(self.take(1)?[0])
  }

  fn unsigned(&mut self, width: u8) -> Result<u64> {
    let le = self.layout.little_endian;
    let raw = self.take(width as usize)?;
    let mut bytes = [0; 8];
    if le {
      bytes[..raw.len()].copy_from_slice(raw);
      Ok(u64::from_le_bytes(bytes))
    } else {
      bytes[8 - raw.len()..].copy_from_slice(raw);
      Ok(u64::from_be_bytes(bytes))
    }
  }

  fn int(&mut self) -> Result<u64> {
    let width = self.layout.int;
    let n = self.unsigned(width)?;
    ensure!(n >> (width * 8 - 1) == 0, "negative Lua int in chunk");
    Ok(n)
  }

  fn string(&mut self) -> Result<Vec<u8>> {
    let n = self.unsigned(self.layout.size_t)?;
    let data = self.take(n.try_into()?)?;
    ensure!(
      data.is_empty() || data.last() == Some(&0),
      "unterminated Lua string"
    );
    Ok(data.to_vec())
  }

  fn list<T>(&mut self, mut read: impl FnMut(&mut Self) -> Result<T>) -> Result<Vec<T>> {
    let n = self.int()?;
    ensure!(n <= self.data.len() as u64, "invalid Lua vector count {n}");
    // Grow with the elements actually decoded.
    let mut values = Vec::new();
    for _ in 0..n {
      values.push(read(self)?);
    }
    Ok(values)
  }

  fn function(&mut self, depth: usize) -> Result<Function> {
    ensure!(depth < 200, "excessive Lua prototype nesting");
    let source = self.string()?;
    let first_line = self.int()?;
    let last_line = self.int()?;
    let signature = self.take(4)?.try_into()?;
    let code = self.list(|r| Ok(r.unsigned(r.layout.instruction)?.try_into()?))?;
    let constants = self.list(|r| {
      Ok(match r.byte()? {
        0 => Constant::Nil,
        1 => Constant::Bool(r.byte()? != 0),
        3 => Constant::Number(r.unsigned(r.layout.number)?),
        4 => {
          let s = r.string()?;
          ensure!(!s.is_empty(), "null string constant");
          Constant::String(s)
        }
        t => bail!("unknown constant type {t}"),
      })
    })?;
    let children = self.list(|r| r.function(depth + 1))?;
    let lines = self.list(Self::int)?;
    let locals = self.list(|r| Ok((r.string()?, r.int()?, r.int()?)))?;
    let upvalues = self.list(Self::string)?;
    Ok(Function {
      source,
      first_line,
      last_line,
      signature,
      code,
      constants,
      children,
      lines,
      locals,
      upvalues,
    })
  }
}

impl Chunk {
  pub fn decode(input: &[u8]) -> Result<Self> {
    let layout = Layout::parse(input)?;
    let mut reader = Reader {
      data: &input[12..],
      layout,
    };
    let main = reader
      .function(0)
      .with_context(|| format!("decoding Lua at byte {}", input.len() - reader.data.len()))?;
    ensure!(
      reader.data.is_empty(),
      "{} trailing bytes in Lua chunk",
      reader.data.len()
    );
    Ok(Self { layout, main })
  }

  /// Serialize for an explicitly supplied Lua VM layout. Never derive field
  /// sizes from Rust types. Different arithmetic models need a matching VM.
  pub fn encode(&self, target: Layout) -> Result<Vec<u8>> {
    let layout = Layout::parse(&target.header())?;
    ensure!(
      (self.layout.number, self.layout.integral) == (layout.number, layout.integral),
      "Lua number model differs: chunk {:?}, VM {:?}",
      self.layout,
      layout
    );
    let mut writer = Writer {
      data: layout.header().to_vec(),
      layout,
    };
    writer.function(&self.main)?;
    Ok(writer.data)
  }
}

struct Writer {
  data: Vec<u8>,
  layout: Layout,
}
impl Writer {
  fn unsigned(&mut self, width: u8, n: u64) -> Result<()> {
    ensure!(
      width == 8 || n < (1u64 << (8 * width)),
      "{n} exceeds target width {width}"
    );
    let width = width as usize;
    if self.layout.little_endian {
      self.data.extend_from_slice(&n.to_le_bytes()[..width]);
    } else {
      self.data.extend_from_slice(&n.to_be_bytes()[8 - width..]);
    }
    Ok(())
  }

  fn int(&mut self, n: u64) -> Result<()> {
    let width = self.layout.int;
    ensure!(
      n >> (8 * width - 1) == 0,
      "{n} exceeds target signed int width {width}"
    );
    self.unsigned(width, n)
  }

  fn string(&mut self, bytes: &[u8]) -> Result<()> {
    self.unsigned(self.layout.size_t, bytes.len() as u64)?;
    self.data.extend_from_slice(bytes);
    Ok(())
  }

  fn function(&mut self, f: &Function) -> Result<()> {
    self.string(&f.source)?;
    self.int(f.first_line)?;
    self.int(f.last_line)?;
    self.data.extend_from_slice(&f.signature);
    self.int(f.code.len() as u64)?;
    for &word in &f.code {
      self.unsigned(self.layout.instruction, u64::from(word))?;
    }
    self.int(f.constants.len() as u64)?;
    for constant in &f.constants {
      match constant {
        Constant::Nil => self.data.push(0),
        Constant::Bool(b) => self.data.extend_from_slice(&[1, *b as u8]),
        Constant::Number(bits) => {
          self.data.push(3);
          self.unsigned(self.layout.number, *bits)?;
        }
        Constant::String(s) => {
          self.data.push(4);
          self.string(s)?;
        }
      }
    }
    self.int(f.children.len() as u64)?;
    for child in &f.children {
      self.function(child)?;
    }
    self.int(f.lines.len() as u64)?;
    for &line in &f.lines {
      self.int(line)?;
    }
    self.int(f.locals.len() as u64)?;
    for (name, start, end) in &f.locals {
      self.string(name)?;
      self.int(*start)?;
      self.int(*end)?;
    }
    self.int(f.upvalues.len() as u64)?;
    for name in &f.upvalues {
      self.string(name)?;
    }
    Ok(())
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use crate::listing::listing;

  #[test]
  fn independent_big_endian_fixture_preserves_integral_constant() -> Result<()> {
    // 16-bit counts, 64-bit string lengths, 64-bit signed lua_Number.
    let mut bytes = b"\x1bLua\x51\x00\x00\x02\x08\x04\x08\x01".to_vec();
    bytes.extend([0; 12]); // inherited source and both line numbers
    bytes.extend([0, 0, 2, 2, 0, 1, 0, 128, 0, 30, 0, 1, 3]);
    bytes.extend(i64::MIN.to_be_bytes());
    bytes.extend([0; 8]);
    let chunk = Chunk::decode(&bytes)?;
    assert_eq!(chunk.encode(chunk.layout)?, bytes);
    let mut text = Vec::new();
    listing(&chunk, None, &mut text)?;
    assert!(String::from_utf8(text)?.contains("-9223372036854775808"));
    for end in 0..bytes.len() {
      assert!(Chunk::decode(&bytes[..end]).is_err());
    }
    bytes[28..30].fill(255);
    assert!(Chunk::decode(&bytes).is_err());
    Ok(())
  }
}

use std::{mem::size_of, io::Read};

use clap::Parser;
use snafu::{Snafu, Whatever, ResultExt};

/// Simple program to greet a person
#[derive(clap::Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
  name: String,
}

macro_rules! ensure_len {
  ($input:expr, $expect:expr, $context:expr) => {
    {
      let input = $input;
      let expect = $expect;
      if input.len() < expect {
        return Err(LuaError::NotEnoughLength { pos: input.len(), expect, parsing: $context })
      }
    }
  };
}

#[derive(Snafu, Debug)]
pub enum LuaError {
  #[snafu(display("not enough length whenb parseing {parsing} at -{pos}, expect {expect}."))]
  NotEnoughLength { pos: usize, expect: usize, parsing: &'static str },
  #[snafu(display("format at -{pos}"))]
  Signature { pos: usize, found: [u8; 4] },
}

pub type Result<T, E = LuaError> = std::result::Result<T, E>;

pub trait LuaParse: Sized {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)>;
}
impl LuaParse for i64 {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)> {
    header.parse_int(input)
  }
}

// https://gist.github.com/seanjensengrey/e198380afc64f0eb17a47512b48f040f
// http://underpop.free.fr/l/lua/docs/a-no-frills-introduction-to-lua-5.1-vm-instructions.pdf
// https://blog.tst.sh/lua-5-2-5-3-bytecode-reference-incomplete/
#[derive(Debug)]
#[repr(C, packed)]
pub struct Header {
  pub sign: [u8; 4], // 1B4C7561 or "\27Lua"
  pub version: u8,   // 'Q' or 0x51 for lua5.1
  pub format: u8,    // 00 for official
  pub endianness: u8, // 1=little endian
  pub size_int: u8,
  pub size_usize: u8,
  pub size_inst: u8,
  pub size_number: u8,
  pub integral: u8,  // 1=integral
}

impl Header {
  const SIGNATURE: [u8; 4] = [0x1b, 0x4c, 0x75, 0x61];
  const EOL_SIGNATURE: [u8; 6] = [0x19, 0x93, 0x0D, 0x0A, 0x1A, 0x0A];
  pub fn parse(input: &[u8]) -> Result<(&[u8], Self)> {
    ensure_len!(input, size_of::<Self>(), "Header");
    let result = unsafe { std::ptr::read(input.as_ptr() as *const Self) } ;
    if result.sign != Self::SIGNATURE {
      return Err(LuaError::Signature { pos: input.len(), found: result.sign.clone() })
    }
    let input = &input[size_of::<Self>()..];
    let input = if result.version > 0x51 {
      ensure_len!(input, size_of::<Self>(), "Header:eol");
      if input[..6] != Self::EOL_SIGNATURE {
        return Err(LuaError::Signature { pos: input.len(), found: Self::SIGNATURE.clone() })
      }
      &input[6..]
    } else {
      input
    };
    Ok((input, result))
  }

  pub fn parse_string<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], Vec<u8>)> {
    let (input, len) = self.parse_usize(input)?;
    ensure_len!(input, len, "string:content");
    Ok((&input[len..], input[..len].to_owned()))
  }
  pub fn parse_int<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], i64)> {
    match self.size_int {
      4 => {
        let (input, u) = self.parse_u32(input)?;
        Ok((input, u as i32 as i64))
      }
      8 => {
        let (input, u) = self.parse_u64(input)?;
        Ok((input, u as i64))
      }
      _ => todo!(),
    }
  }
  pub fn parse_usize<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], usize)> {
    match self.size_usize {
      4 => {
        let (input, u) = self.parse_u32(input)?;
        Ok((input, u as usize))
      }
      8 => {
        let (input, u) = self.parse_u64(input)?;
        Ok((input, u as usize))
      }
      _ => todo!(),
    }
  }
  pub fn parse_number<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], f64)> {
    if self.integral == 0 {
      match self.size_number {
        4 => {
          let (input, u) = self.parse_f32(input)?;
          Ok((input, u as f64))
        }
        8 => {
          let (input, u) = self.parse_f64(input)?;
          Ok((input, u as f64))
        }
        _ => todo!(),
      }
    } else {
      match self.size_number {
        4 => {
          let (input, u) = self.parse_u32(input)?;
          Ok((input, u as i32 as f64))
        }
        8 => {
          let (input, u) = self.parse_u64(input)?;
          Ok((input, u as i64 as f64))
        }
        _ => todo!(),
      }
    }
  }

  pub fn parse_u8<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], u8)> {
    ensure_len!(input, size_of::<u8>(), "u8");
    let u = input[0];
    Ok((&input[1..], u))
  }
  pub fn parse_u32<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], u32)> {
    ensure_len!(input, size_of::<u32>(), "u32");
    let bytes = [input[0], input[1], input[2], input[3]];
    let u = if self.endianness == 0 {
      u32::from_be_bytes(bytes)
    } else {
      u32::from_le_bytes(bytes)
    };
    Ok((&input[4..], u))
  }
  pub fn parse_u64<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], u64)> {
    ensure_len!(input, size_of::<u64>(), "u64");
    let bytes = [input[0], input[1], input[2], input[3], input[4], input[5], input[6], input[7]];
    let u = if self.endianness == 0 {
      u64::from_be_bytes(bytes)
    } else {
      u64::from_le_bytes(bytes)
    };
    Ok((&input[8..], u))
  }
  pub fn parse_f32<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], f32)> {
    ensure_len!(input, size_of::<f32>(), "f32");
    let bytes = [input[0], input[1], input[2], input[3]];
    let u = if self.endianness == 0 {
      f32::from_be_bytes(bytes)
    } else {
      f32::from_le_bytes(bytes)
    };
    Ok((&input[4..], u))
  }
  pub fn parse_f64<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], f64)> {
    ensure_len!(input, size_of::<f64>(), "f64");
    let bytes = [input[0], input[1], input[2], input[3], input[4], input[5], input[6], input[7]];
    let u = if self.endianness == 0 {
      f64::from_be_bytes(bytes)
    } else {
      f64::from_le_bytes(bytes)
    };
    Ok((&input[8..], u))
  }
  pub fn parse_instruction<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], Instruction)> {
    match self.size_inst {
      4 => {
        let (input, u) = self.parse_u32(input)?;
        Ok((input, Instruction { data: u }))
      }
      _ => todo!()
    }
  }
  pub fn parse_constant<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], Constant)> {
    let (input, ty) = self.parse_u8(input)?;
    let result = match ty {
      0 => (input, Constant::Nil),
      1 => {
        let (input, v) = self.parse_u8(input)?;
        (input, Constant::Bool(v))
      },
      3 => {
        let (input, v) = self.parse_number(input)?;
        (input, Constant::Number(v))
      },
      4 => {
        let (input, v) = self.parse_string(input)?;
        (input, Constant::String(v))
      },
      _ => todo!("unknown constant type {ty}")
    };
    println!("constant {ty} {:?}", result.1);
    Ok(result)
  }

  pub fn parse_vec<'i, T: LuaParse>(&self, input: &'i [u8]) -> Result<(&'i [u8], Vec<T>)> {
    let (mut input, len) = self.parse_int(input)?;
    println!("parse_vec: size={len}");
    let mut result = Vec::with_capacity(len as usize);
    for _ in 0..len {
      let (next, t) = T::parse_with_header(input, self)?;
      result.push(t);
      input = next;
    }
    Ok((input, result))
  }

  pub fn parse_function<'i>(&self, input: &'i [u8]) -> Result<(&'i [u8], Function)> {
    let (input, name) = self.parse_string(input)?;
    let (input, first_line) = self.parse_int(input)?;
    let (input, last_line) = self.parse_int(input)?;
    let (input, upvalue_count) = self.parse_u8(input)?;
    let (input, args_count) = self.parse_u8(input)?;
    let (input, vargs_count) = self.parse_u8(input)?;
    let (input, max_stack_size) = self.parse_u8(input)?;
    let (input, instructions) = self.parse_vec::<Instruction>(input)?;
    let (input, constants) = self.parse_vec::<Constant>(input)?;
    let (input, functions) = self.parse_vec::<Function>(input)?;
    if self.version >= 0x52 {
      todo!(); // nupvals, source
    }
    let (input, debug_lines) = self.parse_vec::<DebugLine>(input)?;
    let (input, debug_locals) = self.parse_vec::<DebugLocal>(input)?;
    let (input, debug_upvalues) = self.parse_vec::<DebugUpvalueName>(input)?;
    Ok((input, Function {
      name,
      first_line,
      last_line,
      upvalue_count,
      args_count,
      vargs_count,
      max_stack_size,
      instructions,
      constants,
      functions,
      debug_lines,
      debug_locals,
      debug_upvalues,
    }))
  }
}

#[derive(Debug)]
pub struct Instruction {
  pub data: u32,
}
impl LuaParse for Instruction {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)> {
    header.parse_instruction(input)
  }
}

#[derive(Debug)]
pub struct Function {
  pub name: Vec<u8>,
  pub first_line: i64,
  pub last_line: i64,
  pub upvalue_count: u8,
  pub args_count: u8,
  pub vargs_count: u8, // only 0 or 1
  pub max_stack_size: u8,
  pub instructions: Vec<Instruction>,
  pub constants: Vec<Constant>,
  pub functions: Vec<Function>,
  pub debug_lines: Vec<i64>,
  pub debug_locals: Vec<DebugLocal>,
  pub debug_upvalues: Vec<DebugUpvalueName>,
}
impl LuaParse for Function {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)> {
    header.parse_function(input)
  }
}

#[derive(Debug)]
pub enum Constant {
  Nil,
  Bool(u8),
  Number(f64),
  String(Vec<u8>),
}
impl LuaParse for Constant {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)> {
    header.parse_constant(input)
  }
}

pub type DebugLine = i64;
#[derive(Debug, Clone)]
pub struct DebugLocal {
  pub name: Vec<u8>,
  pub start_pc: i64,
  pub end_pc: i64,
}
impl LuaParse for DebugLocal {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)> {
    let (input, name) = header.parse_string(input)?;
    let (input, start_pc) = header.parse_int(input)?;
    let (input, end_pc) = header.parse_int(input)?;
    Ok((input, Self {
      name,
      start_pc,
      end_pc,
    }))
  }
}
#[derive(Debug, Clone)]
pub struct DebugUpvalueName(pub Vec<u8>);
impl LuaParse for DebugUpvalueName {
  fn parse_with_header<'i>(input: &'i [u8], header: &Header) -> Result<(&'i [u8], Self)> {
    let (input, name) = header.parse_string(input)?;
    Ok((input, Self(name)))
  }
}

fn main() -> Result<(), Whatever> {
  let args = Args::parse();

  let content = {
    let mut buf = Vec::new();
    let mut file = std::fs::File::open(&args.name).whatever_context("open file")?;
    file.read_to_end(&mut buf).whatever_context("load file")?;
    buf
  };
  let input = content.as_slice();
  let (input, header) = Header::parse(input).whatever_context("load header")?;
  println!("header: {:x?}", header);
  let (input, i) = header.parse_function(input).whatever_context("load function")?;
  println!("function: {:?}", i);
  println!("left: {}", input.len());
  Ok(())
}

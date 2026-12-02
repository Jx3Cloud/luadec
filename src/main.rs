use std::io::Read;

use clap::Parser;
use snafu::{OptionExt, ResultExt, Snafu, Whatever};

use crate::func::{Function, Header};

/// Inspect compiled Lua 5.1 functions.
#[derive(clap::Parser, Debug)]
#[command(author, version, about, long_about = None)]
struct Args {
  name: String,
  /// Disassemble the function that starts on this source line.
  #[arg(long)]
  line: Option<i64>,
}

pub mod func;

#[derive(Snafu, Debug)]
pub enum LuaError {
  #[snafu(display("not enough length whenb parseing {parsing} at -{pos}, expect {expect}."))]
  NotEnoughLength {
    pos: usize,
    expect: usize,
    parsing: &'static str,
  },
  #[snafu(display("format at -{pos}"))]
  Signature { pos: usize, found: [u8; 4] },
}

pub type Result<T, E = LuaError> = std::result::Result<T, E>;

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
  let (input, i) = header
    .parse_function(input)
    .whatever_context("load function")?;
  if let Some(line) = args.line {
    let function =
      function_at_line(&i, line).whatever_context("no function starts on the requested line")?;
    print_instructions(function);
  } else {
    println!("function: {:?}", i);
  }
  println!("left: {}", input.len());
  Ok(())
}

fn function_at_line(function: &Function, line: i64) -> Option<&Function> {
  if function.first_line == line {
    Some(function)
  } else {
    function
      .functions
      .iter()
      .find_map(|child| function_at_line(child, line))
  }
}

fn print_instructions(function: &Function) {
  const OPCODES: &[&str] = &[
    "MOVE",
    "LOADK",
    "LOADBOOL",
    "LOADNIL",
    "GETUPVAL",
    "GETGLOBAL",
    "GETTABLE",
    "SETGLOBAL",
    "SETUPVAL",
    "SETTABLE",
    "NEWTABLE",
    "SELF",
    "ADD",
    "SUB",
    "MUL",
    "DIV",
    "MOD",
    "POW",
    "UNM",
    "NOT",
    "LEN",
    "CONCAT",
    "JMP",
    "EQ",
    "LT",
    "LE",
    "TEST",
    "TESTSET",
    "CALL",
    "TAILCALL",
    "RETURN",
    "FORLOOP",
    "FORPREP",
    "TFORLOOP",
    "SETLIST",
    "CLOSE",
    "CLOSURE",
    "VARARG",
  ];
  let constant = |index| {
    function.constants.get(index).map_or_else(
      || format!("K{index}"),
      |value: &func::Constant| match value {
        func::Constant::String(bytes) => {
          format!(
            "{:?}",
            String::from_utf8_lossy(bytes).trim_end_matches('\0')
          )
        }
        _ => value.display(),
      },
    )
  };
  let operand = |value| {
    if value < 256 {
      format!("R{value}")
    } else {
      constant(value & 255)
    }
  };

  println!(
    "lines {}–{}, {} parameters",
    function.first_line, function.last_line, function.args_count
  );
  for (pc, instruction) in function.instructions.iter().enumerate() {
    let bits = instruction.data as usize;
    let op = OPCODES.get(bits & 63).copied().unwrap_or("UNKNOWN");
    let a = (bits >> 6) & 255;
    let b = (bits >> 23) & 511;
    let c = (bits >> 14) & 511;
    let bx = bits >> 14;
    let args = match op {
      "LOADK" | "GETGLOBAL" | "SETGLOBAL" => format!("R{a} {}", constant(bx)),
      "GETTABLE" | "SELF" => format!("R{a} R{b} {}", operand(c)),
      "SETTABLE" | "ADD" | "SUB" | "MUL" | "DIV" | "MOD" | "POW" => {
        format!("R{a} {} {}", operand(b), operand(c))
      }
      "EQ" | "LT" | "LE" => format!("{a} {} {}", operand(b), operand(c)),
      "JMP" | "FORLOOP" | "FORPREP" => {
        format!("R{a} → {}", pc as isize + 1 + bx as isize - 131_071)
      }
      "CLOSURE" => match function.functions.get(bx) {
        Some(child) => format!("R{a} function at line {}", child.first_line),
        None => format!("R{a} function {bx}"),
      },
      _ => format!("{a} {b} {c}"),
    };
    println!("{pc:4} {op:10} {args}");
  }
}

use crate::func::{Chunk, Constant, Function, Layout};
use anyhow::{ensure, Context, Result};
use std::io::Write;

const OPCODES: [&str; 38] = [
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

pub(crate) fn quoted(bytes: &[u8]) -> String {
  let bytes = bytes.strip_suffix(&[0]).unwrap_or(bytes);
  quote_chars(bytes.iter().copied().map(char::from), false)
}

pub(crate) fn quoted_text(text: &str) -> String {
  quote_chars(text.chars(), true)
}

pub(crate) fn matches_quoted_bytes(bytes: &[u8], literal: &[u8]) -> bool {
  // Quote the original byte sequence as Lua sees it, leaving high bytes raw.
  // Each input byte maps to its own char so it can be recovered after quoting.
  quote_chars(bytes.iter().copied().map(char::from), true)
    .chars()
    .map(|c| c as u8)
    .eq(literal.iter().copied())
}

fn quote_chars(chars: impl Iterator<Item = char>, unicode: bool) -> String {
  let mut out = String::from("\"");
  for c in chars {
    match c {
      '\x07' => out.push_str(r"\a"),
      '\x08' => out.push_str(r"\b"),
      '\t' => out.push_str(r"\t"),
      '\n' => out.push_str(r"\n"),
      '\x0b' => out.push_str(r"\v"),
      '\x0c' => out.push_str(r"\f"),
      '\r' => out.push_str(r"\r"),
      '"' | '\\' => {
        out.push('\\');
        out.push(c);
      }
      c if c.is_ascii_control() || (!unicode && !c.is_ascii()) => {
        use std::fmt::Write;
        write!(out, "\\{:03}", u32::from(c)).unwrap();
      }
      _ => out.push(c),
    }
  }
  out.push('"');
  out
}

pub(crate) fn literal(k: &Constant, layout: Layout) -> String {
  match k {
    Constant::Nil => "nil".into(),
    Constant::Bool(b) => b.to_string(),
    Constant::String(s) => quoted(s),
    Constant::Number(n) if layout.integral => {
      let shift = 64 - 8 * layout.number;
      (((n << shift) as i64) >> shift).to_string()
    }
    // A decimal that round-trips to f32 can denote a different value when
    // the recovered source is parsed by a double-precision Lua VM.
    Constant::Number(n) => {
      let value = if layout.number == 4 {
        f64::from(f32::from_bits(*n as u32))
      } else {
        f64::from_bits(*n)
      };
      // The shortest round-trip float format uses an exponent for extreme
      // magnitudes. Lua also accepts whole numbers without a fractional part.
      let mut text = format!("{value:?}");
      if text.ends_with(".0") {
        text.truncate(text.len() - 2);
      }
      text
    }
  }
}

pub fn listing(chunk: &Chunk, line: Option<u64>, out: &mut impl Write) -> Result<()> {
  writeln!(out, "Lua 5.1 {:?}", chunk.layout)?;
  let mut found = false;
  fn visit(
    f: &Function,
    id: &str,
    layout: Layout,
    line: Option<u64>,
    found: &mut bool,
    out: &mut impl Write,
  ) -> Result<()> {
    if line.is_none_or(|l| l == f.first_line) {
      *found = true;
      writeln!(
        out,
        "\nfunction {id} {} lines {}..{} params={} upvalues={} vararg={} stack={}",
        quoted(&f.source),
        f.first_line,
        f.last_line,
        f.signature[1],
        f.signature[0],
        f.signature[2],
        f.signature[3]
      )?;
      for (i, k) in f.constants.iter().enumerate() {
        writeln!(out, "  K{i} = {}", literal(k, layout))?;
      }
      for (i, name) in f.upvalues.iter().enumerate() {
        writeln!(out, "  U{i} {}", quoted(name))?;
      }
      for (name, start, end) in &f.locals {
        writeln!(out, "  local {} {start}..{end}", quoted(name))?;
      }
      let rk = |v| {
        if v < 256 {
          format!("R{v}")
        } else {
          format!("K{}", v - 256)
        }
      };
      let mut code = f.code.iter().copied().enumerate();
      while let Some((pc, w)) = code.next() {
        let op = (w & 63) as usize;
        let mnemonic = OPCODES
          .get(op)
          .with_context(|| format!("unknown opcode {op} in {id} at {pc}"))?;
        let (a, b, c, bx) = ((w >> 6) & 255, w >> 23, (w >> 14) & 511, w >> 14);
        let operands = match op {
          0 | 3 | 18..=20 => format!("R{a} R{b}"),
          1 | 5 | 7 => format!("R{a} K{bx}"),
          4 | 8 => format!("R{a} U{b}"),
          6 | 11 => format!("R{a} R{b} {}", rk(c)),
          9 | 12..=17 => format!("R{a} {} {}", rk(b), rk(c)),
          21 => format!("R{a} R{b} R{c}"),
          22 | 31 | 32 => format!("R{a} -> {}", pc as i64 + 1 + i64::from(bx) - 131071),
          23..=25 => format!("{a} {} {}", rk(b), rk(c)),
          26 | 33 => format!("R{a} {c}"),
          27 => format!("R{a} R{b} {c}"),
          30 | 37 => format!("R{a} {b}"),
          35 => format!("R{a}"),
          36 => format!("R{a} {id}.{bx}"),
          _ => format!("R{a} {b} {c}"),
        };
        let source = f.lines.get(pc).map(u64::to_string).unwrap_or_default();
        writeln!(out, "{pc:6} [{source}] {mnemonic:10} {operands}")?;
        if op == 34 && c == 0 {
          let (pc, block) = code.next().context("missing SETLIST block")?;
          writeln!(out, "{pc:6}    BLOCK      {block}")?;
        }
      }
    }
    for (i, child) in f.children.iter().enumerate() {
      visit(child, &format!("{id}.{i}"), layout, line, found, out)?;
    }
    Ok(())
  }
  visit(&chunk.main, "main", chunk.layout, line, &mut found, out)?;
  ensure!(found, "no function starts on the requested line");
  Ok(())
}

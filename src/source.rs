//! Reconstruct executable Lua 5.1 source. Each basic block contains ordinary
//! Lua expressions. Block transitions preserve arbitrary branches in stripped
//! prototypes, including branches which cannot be expressed as a single loop.
mod solve;

pub use crate::ir::compare::{compare_ir, IrComparison};
pub use solve::{solve_roundtrip, SolvedSource};

use crate::func::{Chunk, Constant, Function, Layout};
use crate::listing::{literal, quoted, quoted_text};
use anyhow::{bail, ensure, Context, Result};
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::io::Write;

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum OptimizationLevel {
  /// Favor the original compiler's register allocation.
  #[default]
  Roundtrip,
  /// Remove dead scalar initializers and fold equivalent return branches.
  Readable,
}

pub fn reconstruct(chunk: &Chunk, out: &mut impl Write) -> Result<()> {
  reconstruct_with_optimization(chunk, out, OptimizationLevel::default())
}

pub fn reconstruct_with_optimization(
  chunk: &Chunk,
  out: &mut impl Write,
  optimization: OptimizationLevel,
) -> Result<()> {
  crate::render::write_chunk(chunk, out, optimization)
}

pub(super) fn identifier(s: &[u8]) -> Option<&str> {
  let name = std::str::from_utf8(s.strip_suffix(&[0])?).ok()?;
  valid_identifier(name).then_some(name)
}
pub(crate) fn valid_identifier(name: &str) -> bool {
  !(name.is_empty()
    || name.as_bytes()[0].is_ascii_digit()
    || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    || [
      "and", "break", "do", "else", "elseif", "end", "false", "for", "function", "if", "in",
      "local", "nil", "not", "or", "repeat", "return", "then", "true", "until", "while",
    ]
    .contains(&name))
}

pub(super) fn fields(word: u32) -> (usize, usize, usize, usize, usize) {
  (
    (word & 63) as usize,
    ((word >> 6) & 255) as usize,
    (word >> 23) as usize,
    ((word >> 14) & 511) as usize,
    (word >> 14) as usize,
  )
}

// Lua strings carry bytes, with no encoding tag. Only strings that are
// unambiguous printable text vote on the interpretation of ambiguous ones.
#[derive(Clone, Copy)]
pub(super) enum TextEncoding {
  Utf8,
  Gb18030,
}

fn readable_text(text: &str) -> bool {
  text
    .chars()
    .all(|c| !c.is_control() || matches!(c, '\t' | '\n' | '\r'))
}

fn gb18030(bytes: &[u8]) -> Option<Cow<'_, str>> {
  encoding_rs::GB18030
    .decode_without_bom_handling_and_without_replacement(bytes)
    .filter(|s| readable_text(s))
}

/// A valid Unicode filename can also represent legacy bytes read as UTF-8.
/// Callers should use this spelling only when a real file or index entry matches it.
pub fn legacy_path_alternative(path: &str) -> Option<Cow<'_, str>> {
  if path.is_ascii() {
    return None;
  }
  gb18030(path.as_bytes()).filter(|legacy| legacy != path)
}

impl TextEncoding {
  pub fn infer(f: &Function) -> Self {
    fn count(f: &Function, utf: &mut usize, gb: &mut usize) {
      for k in &f.constants {
        let Constant::String(raw) = k else { continue };
        let bytes = raw.strip_suffix(&[0]).unwrap_or(raw);
        if bytes.is_ascii() {
          continue;
        }
        match (
          std::str::from_utf8(bytes).is_ok_and(readable_text),
          gb18030(bytes).is_some(),
        ) {
          (true, false) => *utf += 1,
          (false, true) => *gb += 1,
          _ => {}
        }
      }
      for child in &f.children {
        count(child, utf, gb);
      }
    }
    let (mut utf, mut gb) = (0, 0);
    count(f, &mut utf, &mut gb);
    if gb > utf {
      Self::Gb18030
    } else {
      Self::Utf8
    }
  }
}

pub(super) fn lua_literal(k: &Constant, layout: Layout, encoding: TextEncoding) -> String {
  let value = literal(k, layout);
  if matches!(k, Constant::Number(_)) {
    return match value.as_str() {
      "inf" => "(1/0)".into(),
      "-inf" => "(-1/0)".into(),
      "NaN" => "(0/0)".into(),
      "-0" => "(-1/(1/0))".into(),
      _ => value,
    };
  }
  if let Constant::String(raw) = k {
    let bytes = raw.strip_suffix(&[0]).unwrap_or(raw);
    if !bytes.is_ascii() {
      let utf8 = std::str::from_utf8(bytes).ok().filter(|s| readable_text(s));
      let legacy = if matches!(encoding, TextEncoding::Gb18030) || utf8.is_none() {
        gb18030(bytes)
      } else {
        None
      };
      if legacy.is_none() {
        if let Some(text) = utf8 {
          return quoted_text(text);
        }
      }
      if let Some(hint) = legacy {
        let mut sep = "=".to_owned();
        // A closing delimiter may also start at the very end of the hint,
        // taking its final ']' from the delimiter we append.
        while hint.contains(&format!("]{sep}]")) || hint.ends_with(&format!("]{sep}")) {
          sep.push('=');
        }
        let hint = hint
          .replace('\t', r"\t")
          .replace('\r', r"\r")
          .replace('\n', r"\n");
        return format!("{value} --[{sep}[{hint}]{sep}] ");
      }
    }
  }
  value
}

pub(super) fn prototype(
  f: &Function,
  id: &str,
  label: &str,
  layout: Layout,
  encoding: TextEncoding,
  out: &mut impl Write,
) -> Result<()> {
  writeln!(
    out,
    "\n-- {label} (prototype {id}, lines {}..{})",
    f.first_line, f.last_line
  )?;
  writeln!(
    out,
    "functions[\"{id}\"] = function()\n  local code = {{params={}, legacy_arg={}}}",
    f.signature[1],
    f.signature[2] & 4 != 0
  )?;
  let constants: Vec<_> = f
    .constants
    .iter()
    .map(|k| lua_literal(k, layout, encoding))
    .collect();
  let constant = |i: usize| {
    constants
      .get(i)
      .map(String::as_str)
      .with_context(|| format!("unknown constant K{i} in {id}"))
  };
  let rk = |x: usize| -> Result<String> {
    Ok(if x < 256 {
      format!("r[{x}]")
    } else {
      constant(x - 256)?.into()
    })
  };
  let global = |i: usize| -> Result<String> {
    let Some(Constant::String(s)) = f.constants.get(i) else {
      bail!("expected string global K{i}")
    };
    // A Lua module may replace the current environment partway through a block.
    // Emit real global accesses, qualifying names that would shadow generated locals.
    Ok(match identifier(s) {
      Some(name)
        if ![
          "r",
          "s",
          "H",
          "functions",
          "code",
          "step",
          "index",
          "i",
          "__lua_env",
          "__lua_main",
          "__lua_setlist",
        ]
        .contains(&name) =>
      {
        name.to_owned()
      }
      _ => format!("H.env(1)[{}]", quoted(s)),
    })
  };
  let field = |base: usize, key: usize| -> Result<String> {
    if let Some(Constant::String(s)) = key.checked_sub(256).and_then(|k| f.constants.get(k)) {
      if let Some(name) = identifier(s) {
        return Ok(format!("r[{base}].{name}"));
      }
    }
    Ok(format!("r[{base}][{}]", rk(key)?))
  };
  let jump = |pc: usize, bx: usize| -> Result<usize> {
    let dest = pc as i64 + 1 + bx as i64 - 131071;
    ensure!(
      (0..f.code.len() as i64).contains(&dest),
      "invalid jump at {id}:{pc}"
    );
    Ok(dest as usize)
  };

  // Include a boundary on each arm of a conditional, after any terminator,
  // and periodically on long straight-line runs (Lua compiler jump limits).
  let mut starts = BTreeSet::from([0]);
  let mut pc = 0;
  let mut last_boundary = 0;
  while pc < f.code.len() {
    if pc - last_boundary >= 128 {
      starts.insert(pc);
      last_boundary = pc;
    }
    let (op, _, _, c, bx) = fields(f.code[pc]);
    match op {
      22 | 31 | 32 => {
        starts.insert(jump(pc, bx)?);
        starts.insert(pc + 1);
      }
      23..=27 | 33 => {
        starts.insert(pc + 1);
        starts.insert(pc + 2);
      }
      2 if c != 0 => {
        starts.insert(pc + 2);
        starts.insert(pc + 1);
      }
      29 | 30 => {
        starts.insert(pc + 1);
      }
      34 if c == 0 => pc += 1,
      36 => {
        let child = f.children.get(bx).context("unknown child prototype")?;
        pc += child.signature[0] as usize;
      }
      _ => {}
    }
    pc += 1;
  }
  starts.insert(f.code.len());
  let boundaries: Vec<_> = starts.into_iter().collect();
  for range in boundaries.windows(2) {
    let (start, end) = (range[0], range[1]);
    ensure!(end <= f.code.len(), "branch outside prototype");
    writeln!(out, "  code[{start}] = function(s)\n    local r = s.r")?;
    let mut pc = start;
    let mut terminator = false;
    while pc < end {
      let (op, a, b, c, bx) = fields(f.code[pc]);
      let dest = || jump(pc, bx);
      let choose = |pred: String, yes: usize, no: usize| {
        format!("if {pred} then return {yes} else return {no} end")
      };
      let args_end = if b == 0 {
        "s.top-1".into()
      } else {
        (a + b - 1).to_string()
      };
      let args = || {
        if b == 0 || b > 64 {
          format!("H.unpack(r, {}, {args_end})", a + 1)
        } else {
          (a + 1..a + b)
            .map(|i| format!("r[{i}]"))
            .collect::<Vec<_>>()
            .join(", ")
        }
      };
      let text = match op {
        0 => format!("r[{a}] = r[{b}]"),
        1 => format!("r[{a}] = {}", constant(bx)?),
        2 => {
          let assign = format!("r[{a}] = {}", b != 0);
          if c != 0 {
            terminator = true;
            format!("{assign}\n    return {}", pc + 2)
          } else {
            assign
          }
        }
        3 => format!("for i = {a}, {b} do r[i] = nil end"),
        4 => format!("r[{a}] = H.get(s.up[{b}])"),
        5 => format!("r[{a}] = {}", global(bx)?),
        6 => format!("r[{a}] = {}", field(b, c)?),
        7 => format!("{} = r[{a}]", global(bx)?),
        8 => format!("H.set(s.up[{b}], r[{a}])"),
        9 => format!("{} = {}", field(a, b)?, rk(c)?),
        10 => format!("r[{a}] = {{}}"),
        11 => format!("r[{}], r[{a}] = r[{b}], {}", a + 1, field(b, c)?),
        12..=17 => format!(
          "r[{a}] = {} {} {}",
          rk(b)?,
          ["+", "-", "*", "/", "%", "^"][op - 12],
          rk(c)?
        ),
        18..=20 => format!("r[{a}] = {}r[{b}]", ["-", "not ", "#"][op - 18]),
        21 => format!(
          "r[{a}] = {}",
          (b..=c)
            .map(|i| format!("r[{i}]"))
            .collect::<Vec<_>>()
            .join(" .. ")
        ),
        22 | 32 => {
          terminator = true;
          let target = dest()?;
          if op == 22 {
            format!("return {target}")
          } else {
            format!("for i = {a}, {} do r[i] = H.assert(H.tonumber(r[i]), \"numeric for operand\") end\n    r[{a}] = r[{a}] - r[{}]\n    return {target}",a+2,a+2)
          }
        }
        23..=25 => {
          terminator = true;
          let pred = format!("{} {} {}", rk(b)?, ["==", "<", "<="][op - 23], rk(c)?);
          let (yes, no) = if a == 0 {
            (pc + 2, pc + 1)
          } else {
            (pc + 1, pc + 2)
          };
          choose(pred, yes, no)
        }
        26 | 27 => {
          terminator = true;
          let test = if op == 26 { a } else { b };
          let pred = format!("{}r[{test}]", if c == 0 { "not " } else { "" });
          let assign = if op == 27 {
            format!("r[{a}] = r[{b}] ")
          } else {
            String::new()
          };
          format!(
            "if {pred} then {assign}return {} else return {} end",
            pc + 1,
            pc + 2
          )
        }
        28 => {
          let call = format!("r[{a}]({})", args());
          if c == 1 {
            call
          } else if c == 2 {
            format!("r[{a}] = {call}")
          } else {
            format!("H.results(s, {a}, {}, {call})", c as i32 - 1)
          }
        }
        29 => {
          terminator = true;
          format!("return nil, r[{a}], H.pack({}), true", args())
        }
        30 => {
          terminator = true;
          let last = if b == 0 {
            "s.top-1".into()
          } else {
            (a as i64 + b as i64 - 2).to_string()
          };
          format!("return nil, nil, H.pack(H.unpack(r, {a}, {last}))")
        }
        31 => {
          terminator = true;
          format!("local step = r[{}]\n    local index = r[{a}] + step\n    if (step > 0 and index <= r[{}]) or (step <= 0 and index >= r[{}]) then\n      r[{a}], r[{}] = index, index\n      return {}\n    end\n    return {}",a+2,a+1,a+1,a+3,dest()?,pc+1)
        }
        33 => {
          terminator = true;
          format!("H.results(s, {}, {c}, r[{a}](r[{}], r[{}]))\n    if r[{}] ~= nil then r[{}] = r[{}] return {} end\n    return {}",a+3,a+1,a+2,a+3,a+2,a+3,pc+1,pc+2)
        }
        34 => {
          let block = if c == 0 {
            pc += 1;
            *f.code.get(pc).context("missing SETLIST data")? as usize
          } else {
            c
          };
          format!("H.list(s, {a}, {b}, {block})")
        }
        35 => format!("H.close(s, {a})"),
        36 => {
          let mut bindings = Vec::new();
          for i in 0..f.children[bx].signature[0] {
            pc += 1;
            let (op, _, b, _, _) = fields(*f.code.get(pc).context("missing closure binding")?);
            let cell = match op {
              0 => format!("H.capture(s, {b})"),
              4 => format!("s.up[{b}]"),
              _ => bail!("unexpected closure binding"),
            };
            bindings.push(format!("[{i}]={cell}"));
          }
          format!(
            "r[{a}] = H.closure(\"{id}.{bx}\", {{{}}}, H.env(1))",
            bindings.join(", ")
          )
        }
        37 => format!(
          "H.results(s, {a}, {}, H.unpack(s.varargs, 1, s.varargs.n))",
          b as i32 - 1
        ),
        _ => bail!("unknown instruction at {id}:{pc}"),
      };
      writeln!(out, "    {text}")?;
      pc += 1;
    }
    ensure!(pc == end, "branch into instruction data");
    if !terminator {
      writeln!(out, "    return {end}")?;
    }
    writeln!(out, "  end")?;
  }
  writeln!(out, "  return code\nend")?;
  Ok(())
}

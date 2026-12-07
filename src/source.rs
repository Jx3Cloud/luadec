//! Reconstruct executable Lua 5.1 source. Each basic block contains ordinary
//! Lua expressions. Block transitions preserve arbitrary branches in stripped
//! prototypes, including branches which cannot be expressed as a single loop.
mod blocks;
mod metadata;
mod solve;

pub(super) use blocks::prototype;

pub use crate::ir::compare::{compare_ir, IrComparison};
pub use metadata::{write_verified_source, BUNDLED_COMPILER};
pub use solve::{solve_roundtrip, SolvedSource};

use crate::func::{Chunk, Constant, Function, Layout};
use crate::listing::{literal, quoted_text};
use anyhow::Result;
use std::borrow::Cow;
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
  let lua = mlua::Lua::new();
  reconstruct_with_compiler(chunk, out, optimization, BUNDLED_COMPILER, |source| {
    let compiled = lua.load(source).into_function()?.dump(true);
    Chunk::decode(&compiled)
  })
}

pub fn reconstruct_with_compiler(
  chunk: &Chunk,
  out: &mut impl Write,
  optimization: OptimizationLevel,
  compiler: &str,
  compile: impl FnOnce(&[u8]) -> Result<Chunk>,
) -> Result<()> {
  let mut source = Vec::new();
  render_source(chunk, &mut source, optimization)?;
  // Preserve the source for inspection if the compiler cannot verify it.
  let compiled = compile(&source).ok();
  Ok(write_verified_source(
    chunk,
    &source,
    compiled.as_ref(),
    compiler,
    optimization,
    out,
  )?)
}

/// Render Lua for a caller that performs its own bytecode comparison.
pub fn render_source(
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

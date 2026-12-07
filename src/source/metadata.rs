//! Write the original chunk layout and source round-trip results as Lua comments.

use super::{compare_ir, OptimizationLevel};
use crate::func::{Chunk, Function};
use std::io::{self, Write};

pub const BUNDLED_COMPILER: &str = "Lua 5.1.5 (bundled)";

/// Annotate source with the comparison against the compiled form of those
/// same bytes. A missing compiled chunk records a compilation failure.
pub fn write_verified_source(
  original: &Chunk,
  source: &[u8],
  compiled: Option<&Chunk>,
  compiler: &str,
  optimization: OptimizationLevel,
  out: &mut impl Write,
) -> io::Result<()> {
  let layout = original.layout;
  let endian = if layout.little_endian {
    "little"
  } else {
    "big"
  };
  let number = if layout.integral { "integer" } else { "float" };
  let level = match optimization {
    OptimizationLevel::Roundtrip => "-O0",
    OptimizationLevel::Readable => "-O3",
  };
  writeln!(out, "-- Reconstructed Lua 5.1 source ({level}).")?;
  writeln!(
    out,
    "-- Original layout (byte widths): endian={endian}, int={}, size_t={}, instruction={}, number={} ({number})",
    layout.int, layout.size_t, layout.instruction, layout.number
  )?;
  writeln!(out, "-- Verification compiler: {compiler:?}")?;
  if let Some(compiled) = compiled {
    if (layout.number, layout.integral) != (compiled.layout.number, compiled.layout.integral) {
      writeln!(out, "-- Executable bytecode: different number model")?;
      writeln!(out, "-- IR: incomparable number model")?;
    } else {
      match first_bytecode_difference(&original.main, &compiled.main, "main".to_owned()) {
        Some(first) => writeln!(out, "-- Executable bytecode: different (first at {first})")?,
        None => writeln!(out, "-- Executable bytecode: identical")?,
      }
      let ir = compare_ir(original, compiled, optimization);
      let status = |matches| if matches { "match" } else { "different" };
      write!(
        out,
        "-- IR: indexed={}, resolved={}",
        status(ir.indexed_match),
        status(ir.resolved_match)
      )?;
      if let Some(first) = ir.first_difference {
        write!(out, " (first resolved difference at {first})")?;
      }
      writeln!(out)?;
    }
  } else {
    writeln!(
      out,
      "-- Executable bytecode and IR: unavailable (compile failed)"
    )?;
  }
  out.write_all(source)
}

fn first_bytecode_difference(a: &Function, b: &Function, path: String) -> Option<String> {
  if !a.same_prototype_code(b) {
    return Some(path);
  }
  a.children
    .iter()
    .zip(&b.children)
    .enumerate()
    .find_map(|(i, (a, b))| first_bytecode_difference(a, b, format!("{path}.{i}")))
}

#[cfg(test)]
mod tests {
  use super::*;
  use anyhow::Result;
  use mlua::Lua;

  #[test]
  fn reports_failed_compilation_and_incompatible_number_models() -> Result<()> {
    let lua = Lua::new();
    let source: &[u8] = b"return 1\n";
    let bytes = lua.load(source).into_function()?.dump(true);
    let original = Chunk::decode(&bytes)?;
    let mut annotated = Vec::new();
    super::super::reconstruct_with_compiler(
      &original,
      &mut annotated,
      OptimizationLevel::Roundtrip,
      BUNDLED_COMPILER,
      |_| anyhow::bail!("test compiler failure"),
    )?;
    let text = std::str::from_utf8(&annotated)?;
    assert!(text.contains("-- Executable bytecode and IR: unavailable (compile failed)"));
    assert_eq!(lua.load(text).eval::<i32>()?, 1);

    let mut other = Chunk::decode(&bytes)?;
    other.layout.integral = !original.layout.integral;
    annotated.clear();
    write_verified_source(
      &original,
      source,
      Some(&other),
      BUNDLED_COMPILER,
      OptimizationLevel::Roundtrip,
      &mut annotated,
    )?;
    let text = std::str::from_utf8(&annotated)?;
    assert!(text.contains("-- Executable bytecode: different number model"));
    assert!(text.contains("-- IR: incomparable number model"));
    assert_eq!(lua.load(text).eval::<i32>()?, 1);
    Ok(())
  }
}

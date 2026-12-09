mod roundtrip;
mod tree;

use anyhow::{ensure, Context, Result};
use clap::Parser;
use deluac::source::{
  reconstruct_with_compiler_and_encoding, solve_roundtrip_with_encoding, write_verified_source,
  EncodingOptions, OptimizationLevel, OutputEncoding, StringEncoding,
};
use deluac::{func::Chunk, listing::listing};
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

/// Disassemble a Lua 5.1 chunk or reconstruct source from local scripts.
#[derive(Parser)]
#[command(version)]
#[command(group(clap::ArgGroup::new("reconstruction").args(["source", "roundtrip"])))]
struct Args {
  /// Compiled chunk, or a directory of extracted files.
  name: PathBuf,
  /// Emit executable, reconstructed Lua 5.1 source.
  #[arg(long, conflicts_with = "line")]
  source: bool,
  /// Write a local input tree to this new directory, preserving relative paths.
  #[arg(long, requires = "source")]
  output_dir: Option<PathBuf>,
  /// Show functions that start on this source line.
  #[arg(long)]
  line: Option<u64>,
  /// Recompile recovered source and emit a JSON Lines comparison against the original.
  #[arg(long, conflicts_with_all = ["source", "line"])]
  roundtrip: bool,
  /// Fail if any recompiled chunk has a different executable structure.
  #[arg(long, requires = "roundtrip")]
  require_identical: bool,
  /// Write recompiled chunks in their original layout to this new directory.
  #[arg(long, requires = "roundtrip", value_name = "NEW_DIRECTORY")]
  recompiled_dir: Option<PathBuf>,
  /// Include the path and first mismatch for each differing prototype.
  #[arg(long, requires = "roundtrip")]
  roundtrip_details: bool,
  /// Include a structured IR comparison in the roundtrip report.
  #[arg(long, requires = "roundtrip")]
  compare_ir: bool,
  /// Search source layout choices and emit a candidate verified by the compiler.
  #[arg(long, requires = "reconstruction")]
  solve: bool,
  /// Use this Lua 5.1 compiler to check reconstructed source.
  #[arg(long, requires = "reconstruction", value_name = "PROGRAM")]
  luac: Option<PathBuf>,
  /// Source optimization level. 0 favors roundtrips. 3 also folds return branches and removes unused scalar initializers.
  #[arg(short = 'O', long, value_parser = ["0", "3"], requires = "reconstruction")]
  opt_level: Option<String>,
  /// Assume an encoding_rs codec for string bytes, or use auto for UTF-8 and GB18030 detection.
  #[arg(
    long,
    value_name = "ENCODING",
    default_value = "auto",
    requires = "reconstruction"
  )]
  string_encoding: StringEncoding,
  /// Write reconstructed Lua source with an ASCII-compatible encoding_rs codec.
  #[arg(
    long,
    value_name = "ENCODING",
    default_value = "utf-8",
    requires = "reconstruction"
  )]
  output_encoding: OutputEncoding,
}

fn main() -> Result<()> {
  let args = Args::parse();
  let optimization = if args.opt_level.as_deref() == Some("3") {
    OptimizationLevel::Readable
  } else {
    OptimizationLevel::Roundtrip
  };
  ensure!(
    !args.solve || optimization == OptimizationLevel::Roundtrip,
    "--solve requires -O0"
  );
  let encoding = EncodingOptions {
    strings: args.string_encoding,
    output: args.output_encoding,
  };
  if args.roundtrip {
    return roundtrip::run(
      &args.name,
      roundtrip::Options {
        dest: args.recompiled_dir.as_deref(),
        require_identical: args.require_identical,
        details: args.roundtrip_details,
        optimization,
        encoding,
        luac: args.luac.as_deref(),
        compare_ir: args.compare_ir,
        solve: args.solve,
      },
    );
  }
  let compiler = args
    .source
    .then(|| roundtrip::Compiler::select(args.luac.as_deref()))
    .transpose()?;
  if let (Some(dest), Some(compiler)) = (args.output_dir, compiler.as_ref()) {
    let counts = tree::reconstruct_tree(&args.name, &dest, |chunk, name, out| {
      write_source(
        chunk,
        name,
        out,
        optimization,
        encoding,
        compiler,
        args.solve,
      )
    })?;
    eprintln!(
      "Reconstructed {} chunks and copied {} other files.",
      counts.chunks, counts.copied
    );
    return Ok(());
  }
  ensure!(
    !args.name.is_dir(),
    "for a directory, use --source --output-dir <NEW_DIRECTORY>"
  );
  let bytes = std::fs::read(&args.name).with_context(|| args.name.display().to_string())?;
  let mut out = BufWriter::new(io::stdout().lock());
  let chunk = Chunk::decode(&bytes)?;
  if let Some(compiler) = compiler.as_ref() {
    write_source(
      &chunk,
      &args.name,
      &mut out,
      optimization,
      encoding,
      compiler,
      args.solve,
    )?;
  } else {
    listing(&chunk, args.line, &mut out)?;
  }
  Ok(out.flush()?)
}

fn write_source(
  chunk: &Chunk,
  path: &std::path::Path,
  out: &mut impl Write,
  optimization: OptimizationLevel,
  encoding: EncodingOptions,
  compiler: &roundtrip::Compiler<'_>,
  solve: bool,
) -> Result<()> {
  let label = compiler.label();
  if solve {
    let result =
      solve_roundtrip_with_encoding(chunk, encoding, |source| compiler.compile(source, path))?;
    write_verified_source(
      chunk,
      &result.source,
      Some(&result.compiled),
      label,
      optimization,
      out,
    )?;
    Ok(())
  } else {
    reconstruct_with_compiler_and_encoding(chunk, out, optimization, encoding, label, |source| {
      compiler.compile(source, path)
    })
  }
}

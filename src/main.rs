mod roundtrip;
mod tree;

use anyhow::{ensure, Context, Result};
use clap::Parser;
use luadec::source::{reconstruct_with_optimization, OptimizationLevel};
use luadec::{func::Chunk, listing::listing};
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

/// Disassemble a Lua 5.1 chunk or reconstruct source from local scripts.
#[derive(Parser)]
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
  /// Use this Lua 5.1 compiler for roundtrip verification.
  #[arg(long, requires = "roundtrip", value_name = "PROGRAM")]
  luac: Option<PathBuf>,
  /// Source optimization level. 0 favors roundtrips. 3 also folds return branches and removes unused scalar initializers.
  #[arg(short = 'O', long, value_parser = ["0", "3"], requires = "reconstruction")]
  opt_level: Option<String>,
}

fn main() -> Result<()> {
  let args = Args::parse();
  let optimization = if args.opt_level.as_deref() == Some("3") {
    OptimizationLevel::Readable
  } else {
    OptimizationLevel::Roundtrip
  };
  if args.roundtrip {
    return roundtrip::run(
      &args.name,
      args.recompiled_dir.as_deref(),
      args.require_identical,
      args.roundtrip_details,
      optimization,
      args.luac.as_deref(),
    );
  }
  if let Some(dest) = args.output_dir {
    let counts = tree::reconstruct_tree(&args.name, &dest, optimization)?;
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
  if args.source {
    reconstruct_with_optimization(&chunk, &mut out, optimization)?;
  } else {
    listing(&chunk, args.line, &mut out)?;
  }
  Ok(out.flush()?)
}

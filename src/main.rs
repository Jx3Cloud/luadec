use anyhow::{Context, Result};
use clap::Parser;
use luadec::{func::Chunk, listing::listing};
use std::io::{self, BufWriter, Write};
use std::path::PathBuf;

/// Disassemble a compiled Lua 5.1 chunk and all its nested functions.
#[derive(Parser)]
struct Args {
  name: PathBuf,
  /// Emit executable, reconstructed Lua 5.1 source.
  #[arg(long, conflicts_with = "line")]
  source: bool,
  /// Show functions that start on this source line.
  #[arg(long)]
  line: Option<u64>,
}

fn main() -> Result<()> {
  let args = Args::parse();
  let bytes = std::fs::read(&args.name).with_context(|| args.name.display().to_string())?;
  let mut out = BufWriter::new(io::stdout().lock());
  let chunk = Chunk::decode(&bytes)?;
  if args.source {
    luadec::source::reconstruct(&chunk, &mut out)?;
  } else {
    listing(&chunk, args.line, &mut out)?;
  }
  Ok(out.flush()?)
}

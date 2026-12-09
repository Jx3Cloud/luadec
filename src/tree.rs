use anyhow::{ensure, Context, Result};
use deluac::func::{Chunk, LUA};
use std::fs::{self, File};
use std::io::{self, BufWriter, Read, Write};
use std::path::Path;

#[derive(Default)]
pub struct Counts {
  pub chunks: usize,
  pub copied: usize,
}

pub fn reconstruct_tree(
  root: &Path,
  dest: &Path,
  mut reconstruct: impl FnMut(&Chunk, &Path, &mut BufWriter<File>) -> Result<()>,
) -> Result<Counts> {
  let root = root
    .canonicalize()
    .with_context(|| root.display().to_string())?;
  ensure!(
    root.is_dir(),
    "input must be a directory: {}",
    root.display()
  );
  let output = reserve_output(dest, Some(&root))?;
  let mut counts = Counts::default();
  let mut directories = vec![(root, output.path().to_owned())];
  while let Some((from, to)) = directories.pop() {
    for entry in fs::read_dir(&from).with_context(|| from.display().to_string())? {
      let entry = entry?;
      let input = entry.path();
      let target = to.join(entry.file_name());
      let kind = entry.file_type()?;
      if kind.is_dir() {
        fs::create_dir(&target).with_context(|| target.display().to_string())?;
        directories.push((input, target));
      } else {
        ensure!(
          kind.is_file(),
          "expected a regular file or directory: {}",
          input.display()
        );
        convert(&input, &target, &mut counts, &mut reconstruct)
          .with_context(|| input.display().to_string())?;
      }
    }
  }
  let _ = output.keep();
  Ok(counts)
}

/// Reserve a new directory that is removed on failure. The optional source
/// tree has already been canonicalized by the caller.
pub(super) fn reserve_output(dest: &Path, source: Option<&Path>) -> Result<tempfile::TempDir> {
  let name = dest
    .file_name()
    .context("expected a new output directory name")?;
  let parent = dest
    .parent()
    .filter(|p| !p.as_os_str().is_empty())
    .unwrap_or(Path::new("."));
  let parent = parent
    .canonicalize()
    .with_context(|| format!("output parent {}", parent.display()))?;
  ensure!(
    !source.is_some_and(|root| parent.starts_with(root)),
    "output directory must be outside the input tree"
  );
  tempfile::Builder::new()
    .prefix(name)
    .rand_bytes(0)
    .tempdir_in(&parent)
    .with_context(|| format!("create new output directory {}", dest.display()))
}

fn convert(
  input: &Path,
  target: &Path,
  counts: &mut Counts,
  reconstruct: &mut impl FnMut(&Chunk, &Path, &mut BufWriter<File>) -> Result<()>,
) -> Result<()> {
  let mut file = File::open(input)?;
  let mut bytes = Vec::new();
  (&mut file).take(LUA.len() as u64).read_to_end(&mut bytes)?;
  let mut out = BufWriter::new(File::create_new(target)?);
  if bytes == LUA {
    file.read_to_end(&mut bytes)?;
    reconstruct(&Chunk::decode(&bytes)?, input, &mut out)?;
    counts.chunks += 1;
  } else {
    out.write_all(&bytes)?;
    io::copy(&mut file, &mut out)?;
    counts.copied += 1;
  }
  Ok(out.flush()?)
}

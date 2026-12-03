use anyhow::{ensure, Context, Result};
use mlua::Lua;
use luadec::{
  func::{Chunk, Function, LUA},
  source::reconstruct,
};
use serde_json::{json, Value};
use std::{
  fs::{self, File},
  io::{self, BufWriter, Read, Write},
  path::Path,
};

#[derive(Default)]
struct Differences {
  signature: usize,
  code: usize,
  constants: usize,
  children: usize,
}

impl Differences {
  fn compare(&mut self, original: &Function, recompiled: &Function) {
    self.signature += usize::from(original.signature != recompiled.signature);
    self.code += usize::from(original.code != recompiled.code);
    self.constants += usize::from(original.constants != recompiled.constants);
    self.children += usize::from(original.children.len() != recompiled.children.len());
    for (left, right) in original.children.iter().zip(&recompiled.children) {
      self.compare(left, right);
    }
  }

  fn is_empty(&self) -> bool {
    self.signature + self.code + self.constants + self.children == 0
  }
}

fn compare(lua: &Lua, path: &Path, bytes: &[u8]) -> Result<Value> {
  let original = Chunk::decode(bytes).context("decode original chunk")?;
  let binary_identical = original.encode(original.layout)? == bytes;
  let mut source = Vec::new();
  reconstruct(&original, &mut source).context("reconstruct Lua source")?;
  let recompiled = lua
    .load(&source)
    .set_name(path.to_string_lossy())
    .into_function()
    .context("compile reconstructed Lua source")?
    .dump(true);
  let recompiled = Chunk::decode(&recompiled).context("decode recompiled chunk")?;
  let same_number_model = (original.layout.number, original.layout.integral)
    == (recompiled.layout.number, recompiled.layout.integral);
  let mut diff = Differences::default();
  diff.compare(&original.main, &recompiled.main);
  Ok(json!({
    "binary_identical": binary_identical,
    "unreachable_suffix_only": same_number_model && !diff.is_empty()
      && original.main.differs_only_after_last_reachable_instruction(&recompiled.main),
    "status": if !same_number_model {
      "different_number_model"
    } else if diff.is_empty() {
      "identical"
    } else {
      "different"
    },
    "differences": {
      "signature": diff.signature,
      "instructions": diff.code,
      "constants": diff.constants,
      "child_count": diff.children,
    },
  }))
}

#[derive(Default)]
struct Counts {
  identical: usize,
  different: usize,
  different_number_model: usize,
  binary_different: usize,
  errors: usize,
}

pub fn run(input: &Path, require_identical: bool) -> Result<()> {
  let metadata = fs::symlink_metadata(input).with_context(|| input.display().to_string())?;
  let root = if metadata.is_dir() {
    input
  } else {
    input.parent().unwrap_or(Path::new(""))
  };
  let mut paths = vec![(input.to_owned(), metadata.file_type())];
  let lua = Lua::new();
  let mut out = BufWriter::new(io::stdout().lock());
  let mut counts = Counts::default();
  while let Some((path, kind)) = paths.pop() {
    if kind.is_dir() {
      let mut children = Vec::new();
      for entry in fs::read_dir(&path).with_context(|| path.display().to_string())? {
        let entry = entry?;
        children.push((entry.path(), entry.file_type()?));
      }
      children.sort_unstable_by(|a, b| b.0.cmp(&a.0));
      paths.extend(children);
      continue;
    }
    let name = path.strip_prefix(root).unwrap_or(&path);
    let result = (|| {
      ensure!(kind.is_file(), "expected a regular file or directory");
      let mut file = File::open(&path)?;
      let mut bytes = Vec::new();
      (&mut file).take(LUA.len() as u64).read_to_end(&mut bytes)?;
      if bytes != LUA {
        ensure!(metadata.is_dir(), "missing Lua signature");
        return Ok(None);
      }
      file.read_to_end(&mut bytes)?;
      compare(&lua, name, &bytes).map(Some)
    })();
    let mut row = match result {
      Ok(Some(row)) => {
        match row["status"].as_str() {
          Some("identical") => counts.identical += 1,
          Some("different") => counts.different += 1,
          _ => counts.different_number_model += 1,
        }
        if row["binary_identical"] == false {
          counts.binary_different += 1;
        }
        row
      }
      Ok(None) => continue,
      Err(error) => {
        counts.errors += 1;
        json!({"status": "error", "error": format!("{error:#}")})
      }
    };
    row["path"] = json!(name.to_string_lossy());
    serde_json::to_writer(&mut out, &row)?;
    writeln!(out)?;
  }
  out.flush()?;
  eprintln!(
    "{} identical, {} different, {} different number models, {} binary serialization differences, {} errors",
    counts.identical, counts.different, counts.different_number_model, counts.binary_different, counts.errors,
  );
  ensure!(
    counts.errors + counts.binary_different == 0,
    "some chunks failed round-trip verification"
  );
  ensure!(
    !require_identical || counts.different + counts.different_number_model == 0,
    "some recompiled chunks differ from the original"
  );
  Ok(())
}

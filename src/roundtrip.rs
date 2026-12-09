use anyhow::{ensure, Context, Result};
use deluac::{
  func::{Chunk, Function, LUA},
  source::{
    compare_ir, render_source_with_encoding, solve_roundtrip_with_encoding, EncodingOptions,
    OptimizationLevel, BUNDLED_COMPILER,
  },
};
use mlua::Lua;
use serde_json::{json, Value};
use std::{
  fs::{self, File},
  io::{self, BufWriter, Read, Write},
  path::Path,
  process::{Command, Stdio},
};

pub(super) enum Compiler<'a> {
  Bundled(Lua),
  External {
    program: &'a Path,
    source_dir: tempfile::TempDir,
    label: String,
  },
}

impl<'a> Compiler<'a> {
  pub(super) fn select(program: Option<&'a Path>) -> Result<Self> {
    let Some(program) = program else {
      return Ok(Self::Bundled(Lua::new()));
    };
    let mut compiler = Self::External {
      program,
      source_dir: tempfile::tempdir()?,
      label: "Lua 5.1 (external)".into(),
    };
    compiler
      .compile(b"return", Path::new("check.lua"))
      .with_context(|| format!("check Lua 5.1 compiler at {}", program.display()))?;
    if let Self::External { label, .. } = &mut compiler {
      if let Some(version) = compiler_version(program) {
        *label = format!("Lua {version} (external)");
      }
    }
    Ok(compiler)
  }

  pub(super) fn label(&self) -> &str {
    match self {
      Self::Bundled(_) => BUNDLED_COMPILER,
      Self::External { label, .. } => label,
    }
  }

  pub(super) fn compile(&self, source: &[u8], name: &Path) -> Result<Chunk> {
    let bytecode = match self {
      Self::Bundled(lua) => lua
        .load(source)
        .set_name(name.to_string_lossy())
        .into_function()?
        .dump(true),
      Self::External {
        program,
        source_dir,
        ..
      } => {
        // Pass a file to luac so the child can read arbitrarily large source
        // while its output and diagnostics are captured.
        let input = source_dir.path().join("source.lua");
        fs::write(&input, source)?;
        // Luac opens its output file in binary mode on every host.
        let compiled = tempfile::NamedTempFile::new_in(source_dir.path())?.into_temp_path();
        let output = Command::new(program)
          .arg("-o")
          .arg(compiled.as_os_str())
          .arg(&input)
          .stdin(Stdio::null())
          .output()
          .with_context(|| format!("run {}", program.display()))?;
        ensure!(
          output.status.success(),
          "{} exited with {}: {}",
          program.display(),
          output.status,
          String::from_utf8_lossy(&output.stderr).trim()
        );
        fs::read(&compiled).context("read luac output")?
      }
    };
    let mut chunk = Chunk::decode(&bytecode).context("decode recompiled chunk")?;
    if matches!(self, Self::External { .. }) {
      // Replace the compiler's temporary filename with the input chunk's
      // relative name, just as the bundled compiler uses it for debug info.
      chunk.main.source = name.to_string_lossy().as_bytes().to_vec();
      chunk.main.source.push(0);
    }
    Ok(chunk)
  }
}

fn compiler_version(program: &Path) -> Option<String> {
  let output = Command::new(program)
    .arg("-v")
    .stdin(Stdio::null())
    .output()
    .ok()?;
  if !output.status.success() {
    return None;
  }
  [output.stdout, output.stderr]
    .into_iter()
    .find_map(|stream| {
      let text = std::str::from_utf8(&stream).ok()?;
      let version = text
        .trim_start()
        .strip_prefix("Lua ")?
        .split_whitespace()
        .next()?;
      version
        .strip_prefix("5.1.")
        .filter(|patch| !patch.is_empty() && patch.bytes().all(|byte| byte.is_ascii_digit()))
        .map(|_| version.to_owned())
    })
}

#[derive(Default)]
struct Differences {
  signature: usize,
  code: usize,
  boolean_coercions: usize,
  constants: usize,
  children: usize,
  prototypes: Option<Vec<Value>>,
}

impl Differences {
  fn compare(
    &mut self,
    original: &Function,
    recompiled: &Function,
    same_number_model: bool,
    path: &mut Vec<usize>,
  ) {
    let signature_changed = original.signature != recompiled.signature;
    let code_changed = original.code != recompiled.code;
    let constants_changed = original.constants != recompiled.constants;
    let children_changed = original.children.len() != recompiled.children.len();
    let boolean_coercion_only = same_number_model
      && !children_changed
      && original.instructions_differ_only_in_boolean_coercion(recompiled);
    self.signature += usize::from(signature_changed);
    self.code += usize::from(code_changed);
    self.boolean_coercions += usize::from(boolean_coercion_only);
    self.constants += usize::from(constants_changed);
    self.children += usize::from(children_changed);
    if let Some(prototypes) = &mut self.prototypes {
      if signature_changed || code_changed || constants_changed || children_changed {
        let id = path
          .iter()
          .fold("main".to_owned(), |id, i| format!("{id}.{i}"));
        let instruction = first_difference(&original.code, &recompiled.code).map(|pc| {
          let word = |code: &[u32]| code.get(pc).map(|word| format!("0x{word:08x}"));
          json!({"pc": pc, "original_word": word(&original.code), "recompiled_word": word(&recompiled.code)})
        });
        prototypes.push(json!({
          "prototype": id,
          "original": prototype_shape(original),
          "recompiled": prototype_shape(recompiled),
          "instruction": instruction,
          "constant_index": first_difference(&original.constants, &recompiled.constants),
          "boolean_coercion_only": boolean_coercion_only,
        }));
      }
    }
    for (i, (left, right)) in original
      .children
      .iter()
      .zip(&recompiled.children)
      .enumerate()
    {
      path.push(i);
      self.compare(left, right, same_number_model, path);
      path.pop();
    }
  }

  fn is_empty(&self) -> bool {
    self.signature + self.code + self.constants + self.children == 0
  }
}

fn first_difference<T: Eq>(a: &[T], b: &[T]) -> Option<usize> {
  a.iter()
    .zip(b)
    .position(|(x, y)| x != y)
    .or_else(|| (a.len() != b.len()).then(|| a.len().min(b.len())))
}

fn prototype_shape(f: &Function) -> Value {
  json!({
    "lines": [f.first_line, f.last_line],
    "signature": f.signature,
    "instruction_count": f.code.len(),
    "constant_count": f.constants.len(),
    "child_count": f.children.len(),
  })
}

fn compare(
  compiler: &Compiler<'_>,
  path: &Path,
  bytes: &[u8],
  export: Option<&Path>,
  options: &Options<'_>,
) -> Result<Value> {
  let original = Chunk::decode(bytes).context("decode original chunk")?;
  let binary_identical = original.encode(original.layout)? == bytes;
  let (recompiled, solver) = if options.solve {
    let result = solve_roundtrip_with_encoding(&original, options.encoding, |source| {
      compiler.compile(source, path)
    })
    .context("solve Lua source layout")?;
    (
      result.compiled,
      Some(json!({"attempts": result.attempts, "solved": result.solved})),
    )
  } else {
    let mut source = Vec::new();
    render_source_with_encoding(
      &original,
      &mut source,
      options.optimization,
      options.encoding,
    )
    .context("reconstruct Lua source")?;
    let recompiled = compiler
      .compile(&source, path)
      .context("compile reconstructed Lua source")?;
    (recompiled, None)
  };
  let same_number_model = (original.layout.number, original.layout.integral)
    == (recompiled.layout.number, recompiled.layout.integral);
  if let Some(target) = export {
    let data = recompiled
      .encode(original.layout)
      .context("encode recompiled chunk in the original layout")?;
    File::create_new(target)
      .with_context(|| target.display().to_string())?
      .write_all(&data)?;
  }
  let mut diff = Differences {
    prototypes: options.details.then(Vec::new),
    ..Default::default()
  };
  diff.compare(
    &original.main,
    &recompiled.main,
    same_number_model,
    &mut Vec::new(),
  );
  let mut row = json!({
    "binary_identical": binary_identical,
    "unreachable_suffix_only": same_number_model && !diff.is_empty()
      && original.main.differs_only_after_last_reachable_instruction(&recompiled.main),
    "boolean_coercion_only": diff.boolean_coercions != 0 && diff.boolean_coercions == diff.code
      && diff.signature == 0 && diff.constants == 0 && diff.children == 0,
    "reference_layout_only": !diff.is_empty() && original.matches_after_resolving_references(&recompiled),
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
  });
  if let Some(prototypes) = diff.prototypes {
    row["prototype_differences"] = json!(prototypes);
  }
  if let Some(solver) = solver {
    row["solver"] = solver;
  }
  if options.compare_ir {
    let result = compare_ir(&original, &recompiled, options.optimization);
    row["ir"] = json!({"indexed_match": result.indexed_match,
      "resolved_match": result.resolved_match, "first_difference": result.first_difference});
  }
  Ok(row)
}

#[derive(Default)]
struct Counts {
  identical: usize,
  different: usize,
  different_number_model: usize,
  binary_different: usize,
  errors: usize,
}

pub struct Options<'a> {
  pub dest: Option<&'a Path>,
  pub require_identical: bool,
  pub details: bool,
  pub optimization: OptimizationLevel,
  pub encoding: EncodingOptions,
  pub luac: Option<&'a Path>,
  pub compare_ir: bool,
  pub solve: bool,
}

pub fn run(input: &Path, options: Options<'_>) -> Result<()> {
  let compiler = Compiler::select(options.luac)?;
  let metadata = fs::symlink_metadata(input).with_context(|| input.display().to_string())?;
  let root = if metadata.is_dir() {
    input
  } else {
    input.parent().unwrap_or(Path::new(""))
  };
  let output = if let Some(dest) = options.dest {
    let source = metadata.is_dir().then(|| root.canonicalize()).transpose()?;
    Some(crate::tree::reserve_output(dest, source.as_deref())?)
  } else {
    None
  };
  let mut paths = vec![(input.to_owned(), metadata.file_type())];
  let mut out = BufWriter::new(io::stdout().lock());
  let mut counts = Counts::default();
  while let Some((path, kind)) = paths.pop() {
    let name = path.strip_prefix(root).unwrap_or(&path);
    let target = output.as_ref().map(|temp| temp.path().join(name));
    if kind.is_dir() {
      if let Some(path) = &target {
        if !name.as_os_str().is_empty() {
          fs::create_dir(path).with_context(|| path.display().to_string())?;
        }
      }
      let mut children = Vec::new();
      for entry in fs::read_dir(&path).with_context(|| path.display().to_string())? {
        let entry = entry?;
        children.push((entry.path(), entry.file_type()?));
      }
      children.sort_unstable_by(|a, b| b.0.cmp(&a.0));
      paths.extend(children);
      continue;
    }
    let result = (|| {
      ensure!(kind.is_file(), "expected a regular file or directory");
      let mut file = File::open(&path)?;
      let mut bytes = Vec::new();
      (&mut file).take(LUA.len() as u64).read_to_end(&mut bytes)?;
      if bytes != LUA {
        ensure!(metadata.is_dir(), "missing Lua signature");
        if let Some(path) = &target {
          let mut copied = File::create_new(path).with_context(|| path.display().to_string())?;
          copied.write_all(&bytes)?;
          io::copy(&mut file, &mut copied)?;
        }
        return Ok(None);
      }
      file.read_to_end(&mut bytes)?;
      compare(&compiler, name, &bytes, target.as_deref(), &options).map(Some)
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
    !options.require_identical || counts.different + counts.different_number_model == 0,
    "some recompiled chunks differ from the original"
  );
  if let Some(output) = output {
    let _ = output.keep();
  }
  Ok(())
}

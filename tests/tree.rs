use anyhow::Result;
use deluac::func::{Chunk, Layout};
use deluac::source::{compare_ir, OptimizationLevel};
use mlua::Lua;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn recover(input: &Path, output: &Path) -> Result<Output> {
  Ok(
    Command::new(env!("CARGO_BIN_EXE_deluac"))
      .arg("--source")
      .arg(input)
      .arg("--output-dir")
      .arg(output)
      .output()?,
  )
}

#[test]
fn source_encoding_options_preserve_literal_bytes() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("input");
  fs::create_dir(&input)?;
  let path = input.join("script.luac");
  let lua = Lua::new();
  // The first string is ambiguous. The fourth has GB18030 trail bytes
  // that Lua sees as a backslash and a long-comment delimiter.
  let original = lua
    .load(r#"return "\194\169", "\228\184\173", "\214\208", "\129\092\129\093=]", "\238\151\165""#)
    .into_function()?
    .dump(true);
  fs::write(&path, &original)?;
  let original = Chunk::decode(&original)?;
  let command = || Command::new(env!("CARGO_BIN_EXE_deluac"));
  let recover = |strings, output| -> Result<Vec<u8>> {
    let result = command()
      .args([
        "--source",
        "--string-encoding",
        strings,
        "--output-encoding",
        output,
      ])
      .arg(&path)
      .output()?;
    assert!(
      result.status.success(),
      "{}",
      String::from_utf8_lossy(&result.stderr)
    );
    let recompiled = Chunk::decode(&lua.load(&result.stdout).into_function()?.dump(true))?;
    assert!(recompiled.main.constants == original.main.constants);
    assert_eq!(recompiled.main.code, original.main.code);
    assert_eq!(recompiled.main.signature, original.main.signature);
    Ok(result.stdout)
  };
  let utf8 = String::from_utf8(recover("utf-8", "utf-8")?)?;
  assert!(utf8.contains(r#""©", "中", "\214\208","#), "{utf8}");
  let legacy = String::from_utf8(recover("gb18030", "utf-8")?)?;
  assert!(legacy.contains(r#""\194\169" --[=[漏]=]"#), "{legacy}");
  assert!(legacy.contains(r#""\214\208" --[=[中]=]"#), "{legacy}");

  let gb18030 = recover("gb18030", "gb18030")?;
  assert!(gb18030.windows(4).any(|s| s == b"\"\xD6\xD0\""));
  let gb_text = encoding_rs::GB18030
    .decode_without_bom_handling_and_without_replacement(&gb18030)
    .expect("GB18030 output should decode");
  assert!(
    gb_text.contains(r#""\129\\\129]=]" --[==[乗乚=]]==]"#),
    "{gb_text}"
  );
  let utf8_strings = recover("utf-8", "gb18030")?;
  let gb_text = encoding_rs::GB18030
    .decode_without_bom_handling_and_without_replacement(&utf8_strings)
    .expect("GB18030 output should decode");
  assert!(
    gb_text.contains(r#""\228\184\173" --[=[中]=]"#),
    "{gb_text}"
  );
  assert!(gb_text.contains(r#""\238\151\165""#), "{gb_text}");
  assert!(!gb_text.contains("&#58853;"), "{gb_text}");

  let output = dir.path().join("recovered");
  let result = command()
    .args([
      "--source",
      "--solve",
      "--string-encoding",
      "gb18030",
      "--output-encoding",
      "gb18030",
    ])
    .arg("--output-dir")
    .arg(&output)
    .arg(&input)
    .output()?;
  assert!(
    result.status.success(),
    "{}",
    String::from_utf8_lossy(&result.stderr)
  );
  assert_eq!(fs::read(output.join("script.luac"))?, gb18030);
  let result = command()
    .args([
      "--roundtrip",
      "--solve",
      "--require-identical",
      "--output-encoding",
      "gb18030",
    ])
    .arg(&path)
    .output()?;
  assert!(
    result.status.success(),
    "{}",
    String::from_utf8_lossy(&result.stderr)
  );
  Ok(())
}

#[test]
fn named_codecs_preserve_string_bytes_and_lua_syntax() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let path = dir.path().join("script.luac");
  let lua = Lua::new();
  let run = |sample: &str, strings: &str, output: &str| -> Result<Output> {
    fs::write(&path, lua.load(sample).into_function()?.dump(true))?;
    Ok(
      Command::new(env!("CARGO_BIN_EXE_deluac"))
        .args([
          "--source",
          "--string-encoding",
          strings,
          "--output-encoding",
          output,
        ])
        .arg(&path)
        .output()?,
    )
  };
  for (encoding, codec, sample, recovered) in [
    (
      "BiG5",
      encoding_rs::BIG5,
      r#"return "\164\164\164\229""#,
      r#""中文""#,
    ),
    (
      "sjis",
      encoding_rs::SHIFT_JIS,
      r#"return "\149\092", "\147\250""#,
      r#""\149\\" --[=[表]=] , "日""#,
    ),
    (
      "iso-8859-1",
      encoding_rs::WINDOWS_1252,
      r#"return "\128""#,
      r#""€""#,
    ),
  ] {
    let result = run(sample, encoding, encoding)?;
    assert!(
      result.status.success(),
      "{}",
      String::from_utf8_lossy(&result.stderr)
    );
    let source = codec
      .decode_without_bom_handling_and_without_replacement(&result.stdout)
      .expect("source should decode in the selected codec");
    assert!(source.contains(recovered), "{encoding}\n{source}");
    let expected = Chunk::decode(&fs::read(&path)?)?;
    let compiled = Chunk::decode(&lua.load(&result.stdout).into_function()?.dump(true))?;
    assert!(
      compiled.main.constants == expected.main.constants,
      "{encoding}"
    );
    assert_eq!(compiled.main.code, expected.main.code, "{encoding}");
  }

  let wide = run(r#"return "AB""#, "utf-16le", "utf-8")?;
  assert!(
    wide.status.success(),
    "{}",
    String::from_utf8_lossy(&wide.stderr)
  );
  let source = String::from_utf8(wide.stdout)?;
  assert!(source.contains(r#""AB" --[=[䉁]=]"#), "{source}");
  assert_eq!(lua.load(&source).eval::<mlua::String>()?.as_bytes(), b"AB");

  for codec in ["utf-16le", "iso-2022-jp"] {
    let invalid = run("return", "utf-8", codec)?;
    assert!(!invalid.status.success());
    assert!(String::from_utf8_lossy(&invalid.stderr).contains("ASCII-compatible"));
  }
  Ok(())
}

#[test]
fn readability_optimization_removes_dead_initializers_and_preserves_bindings() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("input");
  let path = input.join("script.luac");
  fs::create_dir(&input)?;
  let lua = Lua::new();
  let function = lua
    .load(
      r#"
    function Read(flag, load)
      local result = 23917
      if flag then result = load("first") else result = load("second") end
      return result
    end
    function Watch(load)
      local value = load("outer")
      local readOuter = function() return value end
      local writeInner
      do
        local value = load("inner")
        writeInner = function(replacement)
          local previous = value
          value = replacement
          return previous
        end
      end
      return readOuter, writeInner
    end
  "#,
    )
    .into_function()?;
  let exercise = r#"
    local calls = {}
    local function load(key)
      calls[#calls + 1] = key
      return ({ first = 0, outer = 7, inner = false })[key]
    end
    assert(Read(true, load) == 0 and Read(false, load) == nil)
    local readOuter, writeInner = Watch(load)
    assert(readOuter() == 7 and writeInner(0) == false)
    assert(writeInner(nil) == 0 and writeInner(99) == nil and readOuter() == 7)
    return table.concat(calls, ",")
  "#;
  let run = |bytes: &[u8]| -> Result<String> {
    let vm = Lua::new();
    vm.load(bytes).exec()?;
    Ok(vm.load(exercise).eval()?)
  };
  let binary = env!("CARGO_BIN_EXE_deluac");
  for strip in [false, true] {
    let bytes = function.dump(strip);
    let original = Chunk::decode(&bytes)?;
    let layout = Layout {
      little_endian: !original.layout.little_endian,
      int: 2,
      size_t: 4,
      instruction: 8,
      ..original.layout
    };
    fs::write(&path, original.encode(layout)?)?;
    let exact = Command::new(binary).arg("--source").arg(&path).output()?;
    let readable = Command::new(binary)
      .args(["--source", "-O3"])
      .arg(&path)
      .output()?;
    assert!(exact.status.success(), "{:?}", exact.stderr);
    assert!(readable.status.success(), "{:?}", readable.stderr);
    assert!(String::from_utf8_lossy(&exact.stdout).contains("23917"));
    assert!(!String::from_utf8_lossy(&readable.stdout).contains("23917"));
    let expected = run(&bytes)?;
    assert_eq!(expected, "first,second,outer,inner");
    assert_eq!(run(&exact.stdout)?, expected);
    assert_eq!(run(&readable.stdout)?, expected);

    let tree = dir.path().join(format!("readable-{strip}"));
    let export = Command::new(binary)
      .args(["--source", "--opt-level", "3", "--output-dir"])
      .arg(&tree)
      .arg(&input)
      .output()?;
    assert!(export.status.success(), "{:?}", export.stderr);
    assert_eq!(fs::read(tree.join("script.luac"))?, readable.stdout);

    let output = Command::new(binary)
      .args(["--roundtrip", "-O3"])
      .arg(&path)
      .output()?;
    assert!(output.status.success(), "{:?}", output.stderr);
    let row: serde_json::Value = serde_json::from_slice(&output.stdout)?;
    assert_eq!(row["binary_identical"], true);
    assert_eq!(row["status"], "different");
  }
  assert!(!Command::new(binary)
    .arg("-O3")
    .arg(&path)
    .output()?
    .status
    .success());
  Ok(())
}

#[test]
fn local_tree_discovers_chunks_by_signature_and_preserves_assets() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("scripts");
  let output = dir.path().join("recovered");
  fs::create_dir_all(input.join("nested/empty"))?;
  let lua = Lua::new();
  let chunk = Chunk::decode(&lua.load("return 'local', 17").into_function()?.dump(false))?;
  let bytes = chunk.encode(Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 8,
    ..chunk.layout
  })?;
  fs::write(input.join("nested/compiled.dat"), &bytes)?;
  fs::write(input.join("labels.lua"), b"return '\xd2\xbb'\r\n")?;
  fs::write(input.join("short"), [0xff, 0])?;
  let result = recover(&input, &output)?;
  assert!(
    result.status.success(),
    "{}",
    String::from_utf8_lossy(&result.stderr)
  );
  let source = fs::read(output.join("nested/compiled.dat"))?;
  let header = std::str::from_utf8(&source)?;
  let endian = if chunk.layout.little_endian {
    "big"
  } else {
    "little"
  };
  assert!(header.contains(&format!("endian={endian}, int=2, size_t=8")));
  assert!(header.contains(r#"-- Verification compiler: "Lua 5.1.5 (bundled)""#));
  assert!(header.contains("-- Executable bytecode: identical"));
  assert!(header.contains("-- IR: indexed=match, resolved=match"));
  assert_eq!(
    lua.load(&source).eval::<(String, u32)>()?,
    ("local".into(), 17)
  );
  assert_eq!(fs::read(input.join("nested/compiled.dat"))?, bytes);
  for name in ["labels.lua", "short"] {
    assert_eq!(fs::read(output.join(name))?, fs::read(input.join(name))?);
  }
  assert!(output.join("nested/empty").is_dir());
  assert!(!recover(&input, &output)?.status.success());
  assert_eq!(fs::read(output.join("nested/compiled.dat"))?, source);
  let inside = input.join("recovered");
  assert!(!recover(&input, &inside)?.status.success());
  assert!(!inside.exists());
  Ok(())
}

#[test]
fn malformed_chunk_identifies_input_and_allows_a_clean_retry() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("input");
  let output = dir.path().join("output");
  fs::create_dir(&input)?;
  let bad = input.join("broken.lh");
  fs::write(&bad, b"\x1bLua")?;
  let result = recover(&input, &output)?;
  assert!(!result.status.success());
  assert!(String::from_utf8_lossy(&result.stderr).contains("broken.lh"));
  assert!(!output.exists());
  fs::write(bad, "return 4")?;
  assert!(recover(&input, &output)?.status.success());
  Ok(())
}

#[test]
fn roundtrip_distinguishes_identical_code_from_unreachable_code() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let lua = Lua::new();
  let plain = lua.load("return 17").into_function()?.dump(false);
  let chunk = Chunk::decode(&plain)?;
  fs::write(
    dir.path().join("identical.dat"),
    chunk.encode(Layout {
      little_endian: !chunk.layout.little_endian,
      int: 2,
      size_t: 4,
      instruction: 8,
      ..chunk.layout
    })?,
  )?;
  let unreachable = lua
    .load("do return false, true end; return false, false")
    .into_function()?
    .dump(false);
  let original = Chunk::decode(&unreachable)?;
  let mut reachable = Chunk::decode(&lua.load("return false, true").into_function()?.dump(false))?;
  assert!(original
    .main
    .differs_only_after_last_reachable_instruction(&reachable.main));
  reachable.main.code[0] ^= 1 << 23; // Flip the first returned boolean.
  assert!(!original
    .main
    .differs_only_after_last_reachable_instruction(&reachable.main));
  let recovered = recover_source(&original)?;
  let expected = lua.load(&unreachable).eval::<(bool, bool)>()?;
  assert_eq!(lua.load(&recovered).eval::<(bool, bool)>()?, expected);
  fs::write(dir.path().join("unreachable.luac"), unreachable)?;
  fs::write(dir.path().join("plain.lua"), "return 1")?;
  let default = Command::new(env!("CARGO_BIN_EXE_deluac"))
    .args(["--roundtrip", "--require-identical"])
    .arg(dir.path())
    .output()?;
  assert!(default.status.success(), "{:?}", default.stderr);
  let result = Command::new(env!("CARGO_BIN_EXE_deluac"))
    .args([
      "--roundtrip",
      "--require-identical",
      "--roundtrip-details",
      "-O3",
    ])
    .arg(dir.path())
    .output()?;
  assert!(!result.status.success());
  let rows: Vec<serde_json::Value> = String::from_utf8(result.stdout)?
    .lines()
    .map(serde_json::from_str)
    .collect::<Result<_, _>>()?;
  assert_eq!(rows.len(), 2);
  assert_eq!(rows[0]["path"], "identical.dat");
  assert_eq!(rows[0]["status"], "identical");
  assert_eq!(rows[0]["prototype_differences"], serde_json::json!([]));
  assert_eq!(rows[1]["path"], "unreachable.luac");
  assert_eq!(rows[1]["status"], "different");
  assert_eq!(rows[1]["unreachable_suffix_only"], true);
  let mismatch = &rows[1]["prototype_differences"][0];
  assert_eq!(mismatch["prototype"], "main");
  assert_eq!(mismatch["instruction"]["pc"], 3);
  assert_ne!(
    mismatch["instruction"]["original_word"],
    mismatch["instruction"]["recompiled_word"]
  );
  assert!(rows.iter().all(|row| row["binary_identical"] == true));
  Ok(())
}

#[test]
fn roundtrip_explains_boolean_conversion_bytecode() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let lua = Lua::new();
  let bytes = lua
    .load("return function(flag) return not not flag end")
    .into_function()?
    .dump(true);
  let plain = Chunk::decode(&bytes)?;
  let mut branched = Chunk::decode(&bytes)?;
  let child = &mut branched.main.children[0];
  let start = child
    .code
    .windows(2)
    .position(|w| w.iter().all(|word| word & 63 == 19))
    .unwrap();
  let result = (child.code[start] >> 6) & 255;
  let input = child.code[start] >> 23;
  let abc = |op: u32, a: u32, b: u32, c: u32| op | (a << 6) | (b << 23) | (c << 14);
  let jump = |offset: u32| 22 | ((131_071 + offset) << 14);
  child.code.splice(
    start..start + 2,
    [
      abc(26, input, 0, 0),
      jump(1),
      jump(3),
      abc(2, result, 0, 0),
      jump(2),
      abc(2, result, 0, 1),
      abc(2, result, 1, 0),
    ],
  );
  child.lines.clear();
  child.locals.clear();
  assert!(child.instructions_differ_only_in_boolean_coercion(&plain.main.children[0]));
  let executable = branched.encode(branched.layout)?;
  let coerces: mlua::Function = lua.load(&executable).eval()?;
  for (value, expected) in [
    (mlua::Value::Nil, false),
    (mlua::Value::Boolean(false), false),
    (mlua::Value::Integer(0), true),
    (mlua::Value::String(lua.create_string("")?), true),
  ] {
    assert_eq!(coerces.call::<_, bool>(value)?, expected);
  }

  let foreign = Layout {
    little_endian: !branched.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..branched.layout
  };
  let path = dir.path().join("coercion.luac");
  for layout in [branched.layout, foreign] {
    fs::write(&path, branched.encode(layout)?)?;
    for mode in ["-O0", "-O3"] {
      let output = Command::new(env!("CARGO_BIN_EXE_deluac"))
        .args([
          "--roundtrip",
          "--roundtrip-details",
          "--require-identical",
          mode,
        ])
        .arg(&path)
        .output()?;
      assert!(!output.status.success());
      let row: serde_json::Value = serde_json::from_slice(&output.stdout)?;
      assert_eq!(row["status"], "different");
      assert_eq!(row["boolean_coercion_only"], true);
      assert_eq!(
        row["prototype_differences"][0]["boolean_coercion_only"],
        true
      );
      assert_eq!(row["prototype_differences"][0]["prototype"], "main.0");
    }
  }

  let mut with_entry = Chunk::decode(&executable)?;
  let mut with_jump = Chunk::decode(&bytes)?;
  let left = &mut with_entry.main.children[0];
  let right = &mut with_jump.main.children[0];
  left.code.insert(start, jump(0));
  right.code.insert(start, jump(0));
  assert!(left.instructions_differ_only_in_boolean_coercion(right));
  left.code[start] = jump(1);
  assert!(!left.instructions_differ_only_in_boolean_coercion(right));
  left.code[start] = jump(0);
  left.code[start + 1 + 3] = abc(2, result, 1, 0);
  assert!(!left.instructions_differ_only_in_boolean_coercion(right));
  Ok(())
}

#[test]
fn roundtrip_checks_the_selected_compiler_before_creating_an_export() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("sample.luac");
  let exported = dir.path().join("exported");
  let missing = dir.path().join("missing-luac");
  let lua = Lua::new();
  let chunk = lua.load("return 17").into_function()?.dump(true);
  fs::write(&input, chunk)?;
  let output = Command::new(env!("CARGO_BIN_EXE_deluac"))
    .args(["--roundtrip", "--luac"])
    .arg(&missing)
    .arg("--recompiled-dir")
    .arg(&exported)
    .arg(&input)
    .output()?;
  assert!(!output.status.success());
  assert!(String::from_utf8_lossy(&output.stderr).contains("check Lua 5.1 compiler"));
  assert!(!exported.exists());
  Ok(())
}

#[test]
fn solver_preserves_receiver_scope_and_parallel_evaluation() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("input");
  let output = dir.path().join("source");
  fs::create_dir(&input)?;
  let chunk = input.join("receivers.luac");
  let lua = Lua::new();
  let original = lua
    .load(
      r#"
    function Retained(receiver, peer, key)
      local selected = receiver:Lookup('selected')
      selected.kind = key
      peer.kind = key
      local result = Resolve(key)
      peer:Check(result)
    end
    function Scoped(receiver, peer, key)
      do
        local selected = receiver:Lookup('selected')
        selected.kind = key
      end
      peer.kind = key
      local result = Resolve(key)
      peer:Check(result)
    end
    function Parallel(receiver, peer, key)
      receiver:Lookup('selected').kind, peer.kind = key, key
      local result = Resolve(key)
      peer:Check(result)
    end
    function Interacting(receiver, peer, key)
      local first = receiver:Lookup('first')
      first.kind = key
      do
        local scoped = receiver:Lookup('scoped')
        scoped.kind = key
      end
      local second = receiver:Lookup('second')
      second.kind = key
      local third = receiver:Lookup('third')
      third.kind = key
      peer:Check(key)
    end
    function SetStatus(out, expected)
      local matches = ReadLeader() == expected
      out.action = matches and Labels.confirm or Labels.cancel
    end
    function SetEnabled(view, allowed, active)
      view:Enable(not not (allowed and active))
    end
  "#,
    )
    .into_function()?
    .dump(true);
  let decoded = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !decoded.layout.little_endian,
    size_t: 4,
    int: 2,
    ..decoded.layout
  };
  fs::write(&chunk, decoded.encode(foreign)?)?;

  let run = |flags: &[&str]| {
    Command::new(env!("CARGO_BIN_EXE_deluac"))
      .args(flags)
      .arg(&chunk)
      .output()
  };
  let baseline = run(&["--roundtrip", "--compare-ir", "--roundtrip-details"])?;
  let row: serde_json::Value = serde_json::from_slice(&baseline.stdout)?;
  assert_eq!(row["status"], "different");
  let differing = row["prototype_differences"].as_array().unwrap();
  assert_eq!(differing.len(), 1);
  assert_eq!(differing[0]["prototype"], "main.5");
  assert_eq!(row["ir"]["first_difference"], "main.5");
  let direct = run(&["--source"])?;
  assert!(direct.status.success(), "{:?}", direct.stderr);
  let direct = std::str::from_utf8(&direct.stdout)?;
  assert!(direct.contains("-- Executable bytecode: different (first at main.5)"));
  assert!(direct
    .lines()
    .any(|line| line.starts_with("-- IR:") && line.contains("resolved=different")));
  let verified = run(&[
    "--roundtrip",
    "--compare-ir",
    "--solve",
    "--require-identical",
  ])?;
  assert!(verified.status.success(), "{:?}", verified.stderr);
  let row: serde_json::Value = serde_json::from_slice(&verified.stdout)?;
  assert_eq!(row["solver"]["solved"], true);
  assert!(row["solver"]["attempts"].as_u64().unwrap() > 0);
  assert_eq!(row["ir"]["indexed_match"], true);

  let source = run(&["--source", "--solve"])?;
  assert!(source.status.success(), "{:?}", source.stderr);
  let directory = Command::new(env!("CARGO_BIN_EXE_deluac"))
    .args(["--source", "--solve", "--output-dir"])
    .arg(&output)
    .arg(&input)
    .output()?;
  assert!(directory.status.success(), "{:?}", directory.stderr);
  assert_eq!(fs::read(output.join("receivers.luac"))?, source.stdout);
  let rendered = std::str::from_utf8(&source.stdout)?;
  assert!(rendered.contains("-- Executable bytecode: identical"));
  assert!(rendered.contains("-- IR: indexed=match, resolved=match"));
  let interacting = rendered.split("function Interacting").nth(1).unwrap();
  assert_eq!(
    interacting
      .lines()
      .filter(|line| line.trim_start().starts_with("local ") && line.contains(" = receiver:Lookup("))
      .count(),
    3,
    "{interacting}"
  );
  let rebuilt = Chunk::decode(&lua.load(&source.stdout).into_function()?.dump(true))?;
  fn same_function(a: &deluac::func::Function, b: &deluac::func::Function) {
    assert_eq!(a.signature, b.signature);
    assert_eq!(a.code, b.code);
    assert!(a.constants == b.constants);
    assert_eq!(a.children.len(), b.children.len());
    for (a, b) in a.children.iter().zip(&b.children) {
      same_function(a, b);
    }
  }
  same_function(&decoded.main, &rebuilt.main);
  Ok(())
}

#[test]
fn ir_comparison_resolves_constant_values() -> Result<()> {
  let lua = Lua::new();
  let bytes = lua
    .load("return 'first', 'second'")
    .into_function()?
    .dump(true);
  let original = Chunk::decode(&bytes)?;
  let mut reordered = Chunk::decode(&bytes)?;
  reordered.main.constants.swap(0, 1);
  assert!(!compare_ir(&original, &reordered, OptimizationLevel::Roundtrip).resolved_match);
  assert!(!original.matches_after_resolving_references(&reordered));
  for instruction in &mut reordered.main.code {
    if *instruction & 63 == 1 {
      *instruction ^= 1 << 14;
    }
  }
  let comparison = compare_ir(&original, &reordered, OptimizationLevel::Roundtrip);
  assert!(!comparison.indexed_match);
  assert!(comparison.resolved_match);
  assert_eq!(comparison.first_difference, None);
  assert!(original.matches_after_resolving_references(&reordered));
  let dir = tempfile::tempdir()?;
  let path = dir.path().join("reordered.luac");
  fs::write(&path, reordered.encode(reordered.layout)?)?;
  let output = Command::new(env!("CARGO_BIN_EXE_deluac"))
    .args(["--roundtrip", "--require-identical"])
    .arg(path)
    .output()?;
  assert!(!output.status.success());
  let report: serde_json::Value = serde_json::from_slice(&output.stdout)?;
  assert_eq!(report["status"], "different");
  assert_eq!(report["reference_layout_only"], true);

  // A test uses the next word as a jump offset. A LOADK there is
  // malformed, and resolving its constant must never hide a changed edge.
  let mut malformed = original;
  malformed.main.code.insert(0, 26);
  reordered.main.code.insert(0, 26);
  assert!(!malformed.matches_after_resolving_references(&reordered));
  Ok(())
}

#[test]
fn compares_upvalue_slots_through_nested_closure_bindings() -> Result<()> {
  let lua = Lua::new();
  let compile = |assignment| {
    lua
      .load(format!(
        "return function(left, right)
           local function make()
             return function() {assignment} end
           end
           local function read() return right end
           return make, read
         end"
      ))
      .into_function()
      .and_then(|function| Chunk::decode(&function.dump(true)).map_err(mlua::Error::external))
  };
  let original = compile("local selected = left or right; right = selected")?;
  let reordered = compile("right = left or right")?;
  let changed = compile("right = right or left")?;
  assert_ne!(
    original.main.children[0].code,
    reordered.main.children[0].code
  );
  assert!(original.matches_after_resolving_references(&reordered));
  assert!(reordered.matches_after_resolving_references(&original));
  assert!(!original.matches_after_resolving_references(&changed));
  for chunk in [&original, &reordered] {
    let setup: mlua::Function = lua.load(chunk.encode(chunk.layout)?).eval()?;
    let (make, read): (mlua::Function, mlua::Function) = setup.call(("replacement", "initial"))?;
    let write: mlua::Function = make.call(())?;
    write.call::<_, ()>(())?;
    assert_eq!(read.call::<_, String>(())?, "replacement");
  }
  let mut other_number_model = reordered;
  other_number_model.layout.integral = !other_number_model.layout.integral;
  assert!(!original.matches_after_resolving_references(&other_number_model));
  Ok(())
}

#[test]
fn roundtrip_exports_in_the_original_layout_and_preserves_the_tree() -> Result<()> {
  let dir = tempfile::tempdir()?;
  let input = dir.path().join("original");
  let output = dir.path().join("recompiled");
  fs::create_dir_all(input.join("nested/empty"))?;
  let lua = Lua::new();
  let sample = lua
    .load("return false, 'value', 17")
    .into_function()?
    .dump(false);
  let chunk = Chunk::decode(&sample)?;
  let layout = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let package_bytes = chunk.encode(layout)?;
  fs::write(input.join("nested/entry.dat"), &package_bytes)?;
  fs::write(input.join("nested/labels.lua"), b"return '\xd2\xbb'\r\n")?;
  fs::write(input.join("resource.dat"), [0xff, 0, 1, 2, 3, 4, 5])?;
  let run = |dest: &Path, optimization| {
    Command::new(env!("CARGO_BIN_EXE_deluac"))
      .args([
        optimization,
        "--roundtrip",
        "--require-identical",
        "--recompiled-dir",
      ])
      .arg(dest)
      .arg(&input)
      .output()
  };
  let result = run(&output, "-O0")?;
  assert!(
    result.status.success(),
    "{}",
    String::from_utf8_lossy(&result.stderr)
  );
  let bytes = fs::read(output.join("nested/entry.dat"))?;
  let recompiled = Chunk::decode(&bytes)?;
  assert_eq!(recompiled.layout, layout);
  assert_eq!(fs::read(input.join("nested/entry.dat"))?, package_bytes);
  assert_ne!(bytes, package_bytes);
  let native = recompiled.encode(chunk.layout)?;
  assert_eq!(
    lua.load(&native).eval::<(bool, String, u32)>()?,
    (false, "value".into(), 17)
  );
  for path in ["nested/labels.lua", "resource.dat"] {
    assert_eq!(fs::read(input.join(path))?, fs::read(output.join(path))?);
  }
  assert!(output.join("nested/empty").is_dir());
  assert!(!run(&input.join("inside"), "-O0")?.status.success());
  assert!(!run(&output, "-O0")?.status.success());
  assert_eq!(fs::read(output.join("nested/entry.dat"))?, bytes);

  let unreachable = lua
    .load("do return 17 end; return 11, 12")
    .into_function()?
    .dump(false);
  fs::write(input.join("z-unreachable.luac"), unreachable)?;
  let retained = dir.path().join("retained");
  assert!(run(&retained, "-O0")?.status.success());
  assert!(retained.join("z-unreachable.luac").is_file());

  let broken = dir.path().join("partial");
  let result = run(&broken, "-O3")?;
  assert!(!result.status.success());
  assert!(!broken.exists());
  Ok(())
}

fn recover_source(chunk: &Chunk) -> Result<Vec<u8>> {
  let mut bytes = Vec::new();
  deluac::source::reconstruct(chunk, &mut bytes)?;
  Ok(bytes)
}

use anyhow::Result;
use mlua::Lua;
use luadec::func::{Chunk, Layout};
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

fn recover(input: &Path, output: &Path) -> Result<Output> {
  Ok(
    Command::new(env!("CARGO_BIN_EXE_luadec"))
      .arg("--source")
      .arg(input)
      .arg("--output-dir")
      .arg(output)
      .output()?,
  )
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

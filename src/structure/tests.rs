use super::{loops::LoopAnalysis, repeat, while_loop, RepeatRegion};
use crate::bytecode::InstructionGraph;
use crate::func::Chunk;
use anyhow::{Context, Result};
use mlua::Lua;

const REPEAT_EARLY_EXIT: &[u8] = br#"
  local steps = 0
  repeat
    steps = steps + 1
    local value = Read(steps)
    if value == nil then break end
    Record(value)
  until value == 0
  return steps
"#;

const WHILE_EARLY_EXIT: &[u8] = br#"
  local steps = 0
  while Ready(steps) do
    steps = steps + 1
    local value = Read(steps)
    if value == nil then break end
    Record(value)
  end
  return steps
"#;

fn compile(source: &[u8]) -> Result<Chunk> {
  let lua = Lua::new();
  let bytes = lua.load(source).into_function()?.dump(true);
  Chunk::decode(&bytes)
}

fn analyze(chunk: &Chunk) -> Result<LoopAnalysis> {
  LoopAnalysis::build(&InstructionGraph::new(&chunk.main)).context("missing loop analysis")
}

fn repeat_regions(chunk: &Chunk) -> Result<Vec<RepeatRegion>> {
  Ok(repeat::recover(&analyze(chunk)?).collect())
}

#[test]
fn finds_the_post_test_and_early_exit_from_blocks_alone() -> Result<()> {
  let analysis = analyze(&compile(REPEAT_EARLY_EXIT)?)?;
  let regions: Vec<_> = repeat::recover(&analysis).collect();
  assert_eq!(regions.len(), 1);
  assert_eq!(while_loop::recover(&analysis).count(), 0);
  let region = &regions[0];
  let cfg = &analysis.graph;
  let header = cfg.block_at(region.entry).unwrap();
  let latch = cfg.block_at(region.condition + 1).unwrap();
  let continuation = cfg.block_at(region.continuation).unwrap();
  assert_eq!(cfg.blocks[latch].successors, [Some(header), None]);
  assert_eq!(
    (header..=latch)
      .filter(|&block| cfg.blocks[block].successors.contains(&Some(continuation)))
      .count(),
    2
  );
  Ok(())
}

#[test]
fn rejects_a_second_entry_into_the_repeat_body() -> Result<()> {
  let mut chunk = compile(REPEAT_EARLY_EXIT)?;
  let condition = repeat_regions(&chunk)?[0].condition as u32;
  // Shift the original code by two words and give it a second entry at
  // the block containing the test. Existing relative jumps stay intact.
  chunk
    .main
    .code
    .splice(0..0, [26, 22 | ((131_071 + condition) << 14)]);
  assert!(repeat_regions(&chunk)?.is_empty());
  Ok(())
}

#[test]
fn rejects_a_closing_test_with_a_conditional_register_write() -> Result<()> {
  let mut chunk = compile(REPEAT_EARLY_EXIT)?;
  let test = repeat_regions(&chunk)?[0].condition;
  // TESTSET has the same two control-flow edges as the comparison it replaces.
  // Its taken edge also writes R1, which a plain until condition cannot express.
  chunk.main.code[test] = 27 | (1 << 6) | (2 << 23);
  assert!(repeat_regions(&chunk)?.is_empty());
  Ok(())
}

#[test]
fn a_later_back_edge_keeps_a_compound_test_out_of_the_single_test_pass() -> Result<()> {
  let chunk = compile(b"repeat Record() until First() and Second()")?;
  let analysis = analyze(&chunk)?;
  assert_eq!(analysis.graph.blocks[0].predecessors.len(), 2);
  assert_eq!(repeat::recover(&analysis).count(), 0);
  Ok(())
}

#[test]
fn repeat_source_preserves_the_break_and_the_single_call_per_iteration() -> Result<()> {
  use crate::source::{reconstruct_with_optimization, OptimizationLevel};

  let chunk = compile(REPEAT_EARLY_EXIT)?;
  for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
    let source = String::from_utf8(recovered)?;
    assert!(source.contains("repeat"), "{source}");
    assert!(source.contains("until"), "{source}");
    for (values, expected_steps, expected_trace) in
      [("{3, false, 0}", 3, "3:false:0"), ("{3}", 2, "3")]
    {
      let lua = Lua::new();
      lua
        .load(&*format!(
          r#"
        local data = {values}
        local calls = 0
        trace = {{}}
        function Read(i)
          calls = calls + 1
          assert(i == calls)
          return data[i]
        end
        function Record(value) trace[#trace + 1] = tostring(value) end
      "#
        ))
        .exec()?;
      let steps: usize = lua.load(&source).eval().with_context(|| source.clone())?;
      let trace: String = lua.load("return table.concat(trace, ':')").eval()?;
      assert_eq!(steps, expected_steps);
      assert_eq!(trace, expected_trace);
    }
  }
  Ok(())
}

#[test]
fn finds_the_pre_test_and_early_exit_from_blocks_alone() -> Result<()> {
  let analysis = analyze(&compile(WHILE_EARLY_EXIT)?)?;
  let regions: Vec<_> = while_loop::recover(&analysis).collect();
  assert_eq!(regions.len(), 1);
  assert_eq!(repeat::recover(&analysis).count(), 0);
  let region = &regions[0];
  let cfg = &analysis.graph;
  let header = cfg.block_at(region.entry).unwrap();
  let body = cfg.block_at(region.body).unwrap();
  let continuation = cfg.block_at(region.continuation).unwrap();
  assert_eq!(cfg.blocks[header].terminator, region.condition);
  assert_eq!(cfg.blocks[header].successors, [Some(body - 1), Some(body)]);
  assert_eq!(cfg.blocks[body - 1].successors, [Some(continuation), None]);
  assert_eq!(cfg.blocks[continuation].predecessors.len(), 2);
  assert_eq!(cfg.blocks[continuation - 1].terminator, region.latch);
  Ok(())
}

#[test]
fn rejects_a_while_body_with_a_second_entry() -> Result<()> {
  let mut chunk = compile(WHILE_EARLY_EXIT)?;
  let analysis = analyze(&chunk)?;
  let body = while_loop::recover(&analysis).next().unwrap().body as u32;
  chunk
    .main
    .code
    .splice(0..0, [26, 22 | ((131_071 + body) << 14)]);
  assert_eq!(while_loop::recover(&analyze(&chunk)?).count(), 0);
  Ok(())
}

#[test]
fn rejects_an_entry_test_with_a_conditional_register_write() -> Result<()> {
  let mut chunk = compile(WHILE_EARLY_EXIT)?;
  let analysis = analyze(&chunk)?;
  let test = while_loop::recover(&analysis).next().unwrap().condition;
  chunk.main.code[test] = 27 | (1 << 6) | (2 << 23);
  assert_eq!(while_loop::recover(&analyze(&chunk)?).count(), 0);
  Ok(())
}

#[test]
fn while_source_repeats_the_entry_test_and_stops_after_break() -> Result<()> {
  use crate::source::{reconstruct_with_optimization, OptimizationLevel};

  let chunk = compile(WHILE_EARLY_EXIT)?;
  for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
    let source = String::from_utf8(recovered)?;
    assert!(source.contains("while"), "{source}");
    for (limit, expected_steps, expected_trace) in [
      (0, 0, "ready0"),
      (2, 2, "ready0:read1:writefalse:ready1:read2:write7:ready2"),
      (
        3,
        3,
        "ready0:read1:writefalse:ready1:read2:write7:ready2:read3",
      ),
    ] {
      let lua = Lua::new();
      lua
        .load(&*format!(
          r#"
        local data = {{false, 7}}
        trace = {{}}
        function Ready(i)
          trace[#trace + 1] = "ready" .. i
          return i < {limit}
        end
        function Read(i)
          trace[#trace + 1] = "read" .. i
          return data[i]
        end
        function Record(value)
          trace[#trace + 1] = "write" .. tostring(value)
        end
      "#
        ))
        .exec()?;
      let steps: usize = lua.load(&source).eval().with_context(|| source.clone())?;
      let trace: String = lua.load("return table.concat(trace, ':')").eval()?;
      assert_eq!(steps, expected_steps);
      assert_eq!(trace, expected_trace);
    }
  }
  Ok(())
}

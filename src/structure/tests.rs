use super::{cfg::ControlFlowGraph, recover_repeat_regions};
use crate::bytecode::InstructionGraph;
use crate::func::Chunk;
use anyhow::{Context, Result};
use mlua::Lua;

const EARLY_EXIT: &[u8] = br#"
  local steps = 0
  repeat
    steps = steps + 1
    local value = Read(steps)
    if value == nil then break end
    Record(value)
  until value == 0
  return steps
"#;

fn compile(source: &[u8]) -> Result<Chunk> {
  let lua = Lua::new();
  let bytes = lua.load(source).into_function()?.dump(true);
  Chunk::decode(&bytes)
}

#[test]
fn finds_the_post_test_and_early_exit_from_blocks_alone() -> Result<()> {
  let chunk = compile(EARLY_EXIT)?;
  let graph = InstructionGraph::new(&chunk.main);
  let cfg = ControlFlowGraph::build(&graph).context("missing block graph")?;
  let regions = recover_repeat_regions(&graph);
  assert_eq!(regions.len(), 1);
  let region = regions.values().next().unwrap();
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
  let mut chunk = compile(EARLY_EXIT)?;
  let graph = InstructionGraph::new(&chunk.main);
  let regions = recover_repeat_regions(&graph);
  let region = regions.values().next().unwrap();
  let condition = region.condition as u32;
  // Shift the original code by two words and give it a second entry at
  // the block containing the test. Existing relative jumps stay intact.
  chunk
    .main
    .code
    .splice(0..0, [26, 22 | ((131_071 + condition) << 14)]);
  assert!(recover_repeat_regions(&InstructionGraph::new(&chunk.main)).is_empty());
  Ok(())
}

#[test]
fn rejects_a_closing_test_with_a_conditional_register_write() -> Result<()> {
  let mut chunk = compile(EARLY_EXIT)?;
  let graph = InstructionGraph::new(&chunk.main);
  let regions = recover_repeat_regions(&graph);
  let test = regions.values().next().unwrap().condition;
  // TESTSET has the same two control-flow edges as the comparison it replaces.
  // Its taken edge also writes R1, which a plain until condition cannot express.
  chunk.main.code[test] = 27 | (1 << 6) | (2 << 23);
  assert!(recover_repeat_regions(&InstructionGraph::new(&chunk.main)).is_empty());
  Ok(())
}

#[test]
fn a_later_back_edge_keeps_a_compound_test_out_of_the_single_test_pass() -> Result<()> {
  let chunk = compile(b"repeat Record() until First() and Second()")?;
  let graph = InstructionGraph::new(&chunk.main);
  let cfg = ControlFlowGraph::build(&graph).context("missing block graph")?;
  assert_eq!(cfg.blocks[0].predecessors.len(), 2);
  assert!(recover_repeat_regions(&graph).is_empty());
  Ok(())
}

#[test]
fn repeat_source_preserves_the_break_and_the_single_call_per_iteration() -> Result<()> {
  use crate::source::{reconstruct_with_optimization, OptimizationLevel};

  let chunk = compile(EARLY_EXIT)?;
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

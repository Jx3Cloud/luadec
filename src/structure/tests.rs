use super::{
  loops::LoopAnalysis, repeat, while_loop, ControlFlowGraph, GuardExpr, RepeatExit, RepeatRegion,
};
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

const REPEAT_COMPOUND_CAPTURE: &[u8] = br#"
  local step = 0
  repeat
    step = step + 1
    local value = step
    Save(function(amount) value = value + amount; return value end)
    if Stop(step) then break end
  until (First(value) and Second(value)) or Third(value)
  return step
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

const WHILE_COMPOUND_TEST: &[u8] = br#"
  local step = 0
  while (A(step) and not B(step)) or (C(step) and D(step)) do
    step = step + 1
    if Stop(step) then break end
    Record(step)
  end
  return step
"#;

pub(super) fn compile(source: &[u8]) -> Result<Chunk> {
  let lua = Lua::new();
  let bytes = lua.load(source).into_function()?.dump(true);
  Chunk::decode(&bytes)
}

pub(super) fn blocks(chunk: &Chunk) -> Result<ControlFlowGraph> {
  ControlFlowGraph::build(&InstructionGraph::new(&chunk.main)).context("missing block graph")
}

fn repeat_regions(chunk: &Chunk) -> Result<Vec<RepeatRegion>> {
  Ok(repeat::recover(&LoopAnalysis::new(&blocks(chunk)?)).collect())
}

#[test]
fn finds_the_post_test_and_early_exit_from_blocks_alone() -> Result<()> {
  let blocks = blocks(&compile(REPEAT_EARLY_EXIT)?)?;
  let analysis = LoopAnalysis::new(&blocks);
  let regions: Vec<_> = repeat::recover(&analysis).collect();
  assert_eq!(regions.len(), 1);
  assert_eq!(while_loop::recover(&analysis).count(), 0);
  let region = &regions[0];
  let cfg = analysis.graph;
  let header = cfg.block_at(region.entry).unwrap();
  let latch = cfg.block_at(region.condition.first_test() + 1).unwrap();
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
  let condition = repeat_regions(&chunk)?[0].condition.first_test() as u32;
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
  let test = repeat_regions(&chunk)?[0].condition.first_test();
  // TESTSET has the same two control-flow edges as the comparison it replaces.
  // Its taken edge also writes R1, which a plain until condition cannot express.
  chunk.main.code[test] = 27 | (1 << 6) | (2 << 23);
  assert!(repeat_regions(&chunk)?.is_empty());
  Ok(())
}

#[test]
fn compound_repeat_groups_back_edges_at_the_same_header() -> Result<()> {
  let chunk = compile(b"repeat Record() until First() and Second()")?;
  let blocks = blocks(&chunk)?;
  let analysis = LoopAnalysis::new(&blocks);
  assert_eq!(analysis.graph.blocks[0].predecessors.len(), 2);
  let span = analysis.spans.first().unwrap();
  assert_eq!(span.back_edges, 2);
  let region = repeat::recover(&analysis)
    .next()
    .context("missing repeat")?;
  assert!(matches!(region.condition, GuardExpr::Join(..)));
  Ok(())
}

#[test]
fn compound_repeat_keeps_both_close_paths_and_its_break() -> Result<()> {
  use crate::source::{reconstruct_with_optimization, OptimizationLevel};
  use mlua::Function;

  let chunk = compile(REPEAT_COMPOUND_CAPTURE)?;
  let blocks = blocks(&chunk)?;
  let analysis = LoopAnalysis::new(&blocks);
  let region = repeat::recover(&analysis)
    .next()
    .context("missing repeat")?;
  assert!(matches!(region.condition, GuardExpr::Join(..)));
  assert!(matches!(region.exit, RepeatExit::Close { .. }));
  let lua = Lua::new();
  let exercise: Function = lua
    .load(
      r#"
    return function(loop, limit, finish)
      local trace, callbacks = {}, {}
      local function probe(label, value, result)
        trace[#trace + 1] = label .. value
        return result
      end
      function First(value) return probe("first", value, value % 2 == 0) end
      function Second(value) return probe("second", value, value >= finish) end
      function Third(value) return probe("third", value, value >= finish + 1) end
      function Stop(value) return probe("stop", value, value == limit) end
      function Save(callback) callbacks[#callbacks + 1] = callback end
      local steps = loop()
      for _, callback in ipairs(callbacks) do
        probe("saved", callback(10))
        probe("saved", callback(-2))
      end
      return steps, table.concat(trace, ":")
    end
  "#,
    )
    .eval()?;
  let original = lua.load(REPEAT_COMPOUND_CAPTURE).into_function()?;
  for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
    let source = String::from_utf8(recovered)?;
    assert!(
      source.contains("until ") && source.contains(" and ") && source.contains(" or "),
      "{source}"
    );
    let reconstructed = lua.load(&source).into_function()?;
    for (limit, finish) in [(1, 2), (3, 4), (7, 2), (7, 4)] {
      let expected: (usize, String) = exercise.call((original.clone(), limit, finish))?;
      let actual: (usize, String) = exercise.call((reconstructed.clone(), limit, finish))?;
      assert_eq!(actual, expected, "{source}");
    }
  }
  Ok(())
}

#[test]
fn a_wide_guard_keeps_its_iteration_local_through_the_last_test() -> Result<()> {
  use super::short_circuit::MAX_GUARD_TERMS;
  use crate::source::{reconstruct_with_optimization, OptimizationLevel};
  use mlua::Function;

  for terms in [MAX_GUARD_TERMS, MAX_GUARD_TERMS + 6] {
    let guard = (1..=terms)
      .map(|index| format!("Check(value, {index})"))
      .collect::<Vec<_>>()
      .join(" and ");
    let sample = format!(
      "local step = 0\nrepeat\nstep = step + 1\nlocal value = Read(step)\nuntil {guard}\nreturn step"
    );
    let chunk = compile(sample.as_bytes())?;
    let blocks = blocks(&chunk)?;
    let analysis = LoopAnalysis::new(&blocks);
    if terms > MAX_GUARD_TERMS {
      assert_eq!(repeat::recover(&analysis).count(), 0);
    }
    let lua = Lua::new();
    let exercise: Function = lua
      .load(
        r#"
      return function(loop, terms)
        local step, checks = 0, 0
        function Read(i)
          step = i
          assert(step <= 2)
          return 10 * step
        end
        function Check(value, i)
          assert(value == step * 10)
          checks = checks + 1
          return step == 2 or i ~= terms - 5
        end
        return loop(), checks
      end
    "#,
      )
      .eval()?;
    for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
      let mut output = Vec::new();
      reconstruct_with_optimization(&chunk, &mut output, mode)?;
      let loop_chunk = lua.load(&output).into_function()?;
      let result: (usize, usize) = exercise.call((loop_chunk, terms))?;
      assert_eq!(result, (2, terms * 2 - 5));
    }
  }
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
  let blocks = blocks(&compile(WHILE_EARLY_EXIT)?)?;
  let analysis = LoopAnalysis::new(&blocks);
  let regions: Vec<_> = while_loop::recover(&analysis).collect();
  assert_eq!(regions.len(), 1);
  assert_eq!(repeat::recover(&analysis).count(), 0);
  let region = &regions[0];
  let cfg = analysis.graph;
  let header = cfg.block_at(region.entry).unwrap();
  let body = cfg.block_at(region.body).unwrap();
  let continuation = cfg.block_at(region.continuation).unwrap();
  assert_eq!(cfg.blocks[header].terminator, region.condition.first_test());
  assert_eq!(cfg.blocks[header].successors, [Some(body - 1), Some(body)]);
  assert_eq!(cfg.blocks[body - 1].successors, [Some(continuation), None]);
  assert_eq!(cfg.blocks[continuation].predecessors.len(), 2);
  assert_eq!(cfg.blocks[continuation - 1].terminator, region.latch);
  Ok(())
}

#[test]
fn rejects_a_while_body_with_a_second_entry() -> Result<()> {
  let mut chunk = compile(WHILE_EARLY_EXIT)?;
  let blocks = blocks(&chunk)?;
  let analysis = LoopAnalysis::new(&blocks);
  let body = while_loop::recover(&analysis).next().unwrap().body as u32;
  chunk
    .main
    .code
    .splice(0..0, [26, 22 | ((131_071 + body) << 14)]);
  assert_eq!(
    while_loop::recover(&LoopAnalysis::new(&self::blocks(&chunk)?)).count(),
    0
  );
  Ok(())
}

#[test]
fn rejects_an_entry_test_with_a_conditional_register_write() -> Result<()> {
  let mut chunk = compile(WHILE_EARLY_EXIT)?;
  let blocks = blocks(&chunk)?;
  let analysis = LoopAnalysis::new(&blocks);
  let test = while_loop::recover(&analysis)
    .next()
    .unwrap()
    .condition
    .first_test();
  chunk.main.code[test] = 27 | (1 << 6) | (2 << 23);
  assert_eq!(
    while_loop::recover(&LoopAnalysis::new(&self::blocks(&chunk)?)).count(),
    0
  );
  Ok(())
}

#[test]
fn finds_the_compound_while_condition_without_the_body_break() -> Result<()> {
  fn tests(guard: &GuardExpr, pcs: &mut Vec<usize>) {
    match guard {
      GuardExpr::Test { test, .. } => pcs.push(*test),
      GuardExpr::Join(_, left, right) => {
        tests(left, pcs);
        tests(right, pcs);
      }
    }
  }

  let mut chunk = compile(WHILE_COMPOUND_TEST)?;
  let blocks = blocks(&chunk)?;
  let analysis = LoopAnalysis::new(&blocks);
  let region = while_loop::recover(&analysis)
    .next()
    .context("missing while region")?;
  let mut operands = Vec::new();
  tests(&region.condition, &mut operands);
  assert_eq!(operands.len(), 4);
  assert!(operands.windows(2).all(|pair| pair[0] < pair[1]));
  assert_eq!(operands[3] + 2, region.body);
  let cfg = analysis.graph;
  let exit = &cfg.blocks[cfg.block_at(region.continuation).unwrap()];
  assert!(exit
    .predecessors
    .iter()
    .any(|&pred| cfg.blocks[pred].words.start >= region.body));

  // Disallow reducing the prefix to a complete guard when its last edge
  // writes a register and earlier tests can skip it to enter the body.
  chunk.main.code[operands[3]] = 27 | (1 << 6) | (2 << 23);
  assert_eq!(
    while_loop::recover(&LoopAnalysis::new(&self::blocks(&chunk)?)).count(),
    0
  );
  Ok(())
}

#[test]
fn compound_while_preserves_short_circuit_and_break_traces() -> Result<()> {
  use crate::source::{reconstruct_with_optimization, OptimizationLevel};
  use mlua::Function;

  let chunk = compile(WHILE_COMPOUND_TEST)?;
  let lua = Lua::new();
  let exercise: Function = lua
    .load(
      r#"
    return function(loop, a, b, c, d)
      local trace = {}
      local function probe(name, step, value)
        trace[#trace + 1] = name .. step
        return value
      end
      function A(step) return probe("A", step, a) end
      function B(step) return probe("B", step, b) end
      function C(step) return probe("C", step, c) end
      function D(step) return probe("D", step, d) end
      function Stop(step) return probe("stop", step, step == 2) end
      function Record(step) probe("record", step) end
      local steps = loop()
      return steps, table.concat(trace, ":")
    end
  "#,
    )
    .eval()?;
  let original = lua.load(WHILE_COMPOUND_TEST).into_function()?;
  for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
    let source = String::from_utf8(recovered)?;
    assert!(
      source.contains("while") && source.contains(" and ") && source.contains(" or "),
      "{source}"
    );
    let reconstructed = lua.load(&source).into_function()?;
    for mask in 0..16 {
      let run = |f| {
        exercise.call::<_, (usize, String)>((
          f,
          mask & 1 != 0,
          mask & 2 != 0,
          mask & 4 != 0,
          mask & 8 != 0,
        ))
      };
      let expected = run(original.clone())?;
      let actual = run(reconstructed.clone())?;
      assert_eq!(actual, expected, "mask {mask}\n{source}");
    }
  }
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

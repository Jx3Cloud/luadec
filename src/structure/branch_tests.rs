use super::tests::{blocks, compile};
use super::{AnalyzeBranchRegion, BranchElse, BranchRegion, ControlFlowGraph};
use crate::bytecode::{InstructionGraph, RegisterCopy};
use crate::func::Chunk;
use crate::pass::Analyze;
use crate::source::{reconstruct_with_optimization, OptimizationLevel};
use anyhow::{Context, Result};
use mlua::{Function, Lua};
use std::ops::RangeInclusive;

const CAPTURED_ARMS: &[u8] = br#"
  local choice = ...
  if Ready(choice) then
    local value = Left(choice)
    Save(function(amount) value = value + amount; return value end)
  else
    local value = Right(choice)
    Save(function(amount) value = value + amount; return value end)
  end
  return Finish(choice)
"#;

const RETURN_ARM: &[u8] = br#"
  local choice = ...
  if Ready(choice) then
    return Leave(choice)
  else
    Right(choice)
  end
  return Finish(choice)
"#;

const BREAK_ARM: &[u8] = br#"
  local limit = ...
  local step = 0
  while step < 4 do
    if Stop(step, limit) then break else Visit(step) end
    step = step + 1
  end
  return Finish(step)
"#;

fn tests(graph: &ControlFlowGraph) -> impl Iterator<Item = usize> + '_ {
  graph
    .blocks
    .iter()
    .filter_map(|block| block.exit.branch().map(|_| block.terminator))
}

fn analyze_branch(
  graph: &ControlFlowGraph,
  tests: RangeInclusive<usize>,
  end: usize,
  loop_exit: Option<usize>,
  allow_shared: bool,
) -> Option<BranchRegion> {
  AnalyzeBranchRegion {
    graph,
    end,
    loop_exit,
    allow_shared,
  }
  .analyze((tests, |target| target))
}

#[test]
fn branch_graph_finds_capture_arms_with_one_continuation() -> Result<()> {
  let mut chunk = compile(CAPTURED_ARMS)?;
  let graph = blocks(&chunk)?;
  let test = tests(&graph).next().context("missing test")?;
  let end = chunk.main.code.len();
  let plan = analyze_branch(&graph, test..=test, end, None, false).context("missing branch")?;
  let Some(BranchElse::Lexical(otherwise)) = plan.else_arm else {
    anyhow::bail!("missing lexical else arm");
  };
  assert_eq!(plan.then_arm.end + 1, otherwise.start);
  assert_eq!(otherwise.end, plan.continuation);

  // An extra entry after the first instruction in the then arm prevents
  // the branch from owning the local captured in that arm.
  let inner = (plan.then_arm.start + 1) as u32;
  chunk
    .main
    .code
    .splice(0..0, [26, 22 | ((131_071 + inner) << 14)]);
  let graph = blocks(&chunk)?;
  assert!(analyze_branch(&graph, test + 2..=test + 2, end + 2, None, false).is_none());
  Ok(())
}

#[test]
fn early_exits_are_distinct_from_the_branch_continuation() -> Result<()> {
  let chunk = compile(RETURN_ARM)?;
  let graph = blocks(&chunk)?;
  let test = tests(&graph).next().context("missing test")?;
  let plan = analyze_branch(&graph, test..=test, chunk.main.code.len(), None, true)
    .context("missing return branch")?;
  assert!(matches!(plan.else_arm, Some(BranchElse::Lexical(_))));
  assert!(graph.blocks.iter().any(|block| {
    plan.then_arm.contains(&block.terminator) && block.exit == crate::bytecode::Exit::Return
  }));

  let chunk = compile(BREAK_ARM)?;
  let graph = blocks(&chunk)?;
  let mut conditions = tests(&graph);
  let while_test = conditions.next().context("missing while test")?;
  let break_test = conditions.next().context("missing break test")?;
  let exit =
    crate::bytecode::jump_target(&chunk.main.code, while_test + 1).context("missing loop exit")?;
  let plan = analyze_branch(&graph, break_test..=break_test, exit - 1, Some(exit), false)
    .context("missing break branch")?;
  assert!(matches!(plan.else_arm, Some(BranchElse::Lexical(_))));
  assert!(plan.continuation < exit - 1);
  assert!(analyze_branch(&graph, break_test..=break_test, exit - 1, None, false).is_none());
  Ok(())
}

#[test]
fn graph_finds_a_join_after_interleaved_branch_paths() -> Result<()> {
  let mut chunk = compile(b"return")?;
  let jump = |pc: u32, target: u32| 22 | ((131_071 + target - pc - 1) << 14);
  chunk.main.code = vec![
    26,
    jump(1, 4),
    26 | (1 << 6),
    jump(3, 6),
    26 | (2 << 6),
    jump(5, 7),
    0,
    30 | (1 << 23),
  ];
  let graph = blocks(&chunk)?;
  let plan = analyze_branch(&graph, 0..=0, 8, None, true).context("missing join")?;
  assert_eq!(plan.then_arm, 2..7);
  assert_eq!(plan.else_arm, Some(BranchElse::Shared(4..7)));
  assert_eq!(plan.continuation, 7);
  Ok(())
}

fn routed_copy(sense: u32) -> Result<Chunk> {
  let mut chunk = compile(b"return function(source, prior, reject, accept) return prior end")?;
  let abc = |op: u32, a: u32, b: u32, c: u32| op | (a << 6) | (b << 23) | (c << 14);
  let jump = |pc: u32, target: u32| 22 | ((131_071 + target - pc - 1) << 14);
  let route = &mut chunk.main.children[0];
  route.lines.clear();
  route.locals.clear();
  route.signature[3] = 6;
  route.code = vec![
    abc(27, 1, 0, sense), // Copy source into prior only on the jump.
    jump(1, 6),
    abc(0, 4, 2, 0), // reject(prior)
    abc(0, 5, 1, 0),
    abc(28, 4, 2, 1),
    jump(5, 9),
    abc(0, 4, 3, 0), // accept(prior) must see the copied value.
    abc(0, 5, 1, 0),
    abc(28, 4, 2, 1),
    abc(30, 1, 2, 0),
    abc(30, 0, 1, 0),
  ];
  Ok(chunk)
}

#[test]
fn branch_plan_keeps_the_copy_on_the_taken_edge() -> Result<()> {
  let mut chunk = routed_copy(1)?;
  let route = &mut chunk.main.children[0];
  let graph =
    ControlFlowGraph::build(&InstructionGraph::new(route)).context("missing block graph")?;
  let plan = analyze_branch(&graph, 0..=0, route.code.len(), None, false)
    .context("missing branch with a copy")?;
  assert_eq!(plan.then_arm, 2..5);
  assert_eq!(plan.else_arm, Some(BranchElse::Lexical(6..9)));
  assert_eq!(
    plan.on_jump_copy,
    Some(RegisterCopy {
      source: 0,
      destination: 1
    })
  );
  assert_eq!(plan.continuation, 9);

  // A branch can reach the paired JMP directly without executing TESTSET.
  // In that shape the copy does not belong to every entry into the JMP.
  route.code.splice(0..0, [26, 22 | ((131_071 + 1) << 14)]);
  let graph =
    ControlFlowGraph::build(&InstructionGraph::new(route)).context("missing block graph")?;
  assert!(analyze_branch(&graph, 2..=2, route.code.len(), None, false).is_none());
  Ok(())
}

#[test]
fn edge_copy_runs_before_the_taken_arm_and_keeps_exact_lua_values() -> Result<()> {
  use crate::ir::Node;
  use crate::render::write_node;

  let lua = Lua::new();
  let execute: Function = lua
    .load(
      r#"
    return function(route)
      local inputs = {[2] = false, [3] = 0, [4] = "value"}
      local trace = {}
      local function record(tag, value) trace[#trace + 1] = tag .. tostring(value) end
      for i = 1, 4 do
        local result = route(inputs[i], "prior",
          function(value) record("reject:", value) end,
          function(value) record("accept:", value) end)
        record("result:", result)
      end
      return table.concat(trace, "|")
    end
  "#,
    )
    .eval()?;
  for (sense, bypass_copy) in [(0, false), (1, false), (2, false), (1, true)] {
    let mut chunk = routed_copy(sense)?;
    if bypass_copy {
      let route = &mut chunk.main.children[0];
      route.code.splice(0..0, [26, 22 | ((131_071 + 1) << 14)]);
    }
    let encoded = chunk.encode(chunk.layout)?;
    let original: Function = lua
      .load(&encoded)
      .eval()
      .with_context(|| format!("original TESTSET sense {sense}"))?;
    let expected: String = execute.call(original)?;
    for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
      let mut output = Vec::new();
      reconstruct_with_optimization(&chunk, &mut output, mode)?;
      let source = String::from_utf8(output)?;
      if !bypass_copy {
        assert!(!source.contains("-- basic blocks"), "{source}");
      }
      let reconstructed: Function = lua.load(&source).eval()?;
      let actual: String = execute.call(reconstructed)?;
      assert_eq!(actual, expected, "sense {sense}: {source}");
    }
    let mut fallback = Node::lift(&chunk.main, OptimizationLevel::Roundtrip);
    fallback.body = None;
    fallback.children[0].body = None;
    let mut output = Vec::new();
    write_node(
      chunk.layout,
      &fallback,
      &mut output,
      OptimizationLevel::Roundtrip,
      crate::source::LiteralEncoding::new(&chunk.main, Default::default()),
      None,
    )?;
    let reconstructed: Function = lua.load(&output).eval()?;
    let actual: String = execute.call(reconstructed)?;
    assert_eq!(actual, expected, "fallback with sense {sense}");
  }
  Ok(())
}

#[test]
fn branch_source_preserves_exit_traces_and_captured_bindings() -> Result<()> {
  let lua = Lua::new();
  let exercise: Function = lua
    .load(
      r##"
    return function(branch, input)
      local trace, callbacks = {}, {}
      local function record(tag, value, result)
        trace[#trace + 1] = tag .. tostring(value)
        return result
      end
      function Ready(value) return record("ready", value, value > 0) end
      function Left(value) return record("left", value, 10 + value) end
      function Right(value) return record("right", value, 20 + value) end
      function Leave(value) record("leave", value); return false, nil, value end
      function Finish(value) record("finish", value); return nil, value end
      function Stop(step, limit) return record("stop", step, step == limit) end
      function Visit(step) record("visit", step) end
      function Save(callback) callbacks[#callbacks + 1] = callback end
      local function record_results(...)
        record("count", select("#", ...))
        for i = 1, select("#", ...) do record("result", (select(i, ...))) end
      end
      record_results(branch(input))
      for _, callback in ipairs(callbacks) do
        record("captured", callback(3))
        record("captured", callback(-1))
      end
      return table.concat(trace, ":")
    end
  "##,
    )
    .eval()?;

  for sample in [CAPTURED_ARMS, RETURN_ARM, BREAK_ARM] {
    let chunk = compile(sample)?;
    let original = lua.load(sample).into_function()?;
    for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
      let mut output = Vec::new();
      reconstruct_with_optimization(&chunk, &mut output, mode)?;
      let source = String::from_utf8(output)?;
      assert!(
        source.contains("if ") && source.contains("else"),
        "{source}"
      );
      let reconstructed = lua.load(&source).into_function()?;
      for input in [0, 1, 3, 5] {
        let expected: String = exercise.call((original.clone(), input))?;
        let actual: String = exercise.call((reconstructed.clone(), input))?;
        assert_eq!(actual, expected, "{source}");
      }
    }
  }
  Ok(())
}

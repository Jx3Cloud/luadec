use super::tests::{blocks, compile};
use super::{BranchElse, ControlFlowGraph};
use crate::source::{reconstruct_with_optimization, OptimizationLevel};
use anyhow::{Context, Result};
use mlua::{Function, Lua};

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

#[test]
fn branch_graph_finds_capture_arms_with_one_continuation() -> Result<()> {
  let mut chunk = compile(CAPTURED_ARMS)?;
  let graph = blocks(&chunk)?;
  let test = tests(&graph).next().context("missing test")?;
  let end = chunk.main.code.len();
  let plan = graph
    .branch_region(test..=test, end, None, false, |target| target)
    .context("missing branch")?;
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
  assert!(graph
    .branch_region(test + 2..=test + 2, end + 2, None, false, |target| target)
    .is_none());
  Ok(())
}

#[test]
fn early_exits_are_distinct_from_the_branch_continuation() -> Result<()> {
  let chunk = compile(RETURN_ARM)?;
  let graph = blocks(&chunk)?;
  let test = tests(&graph).next().context("missing test")?;
  let plan = graph
    .branch_region(test..=test, chunk.main.code.len(), None, true, |target| {
      target
    })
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
  let plan = graph
    .branch_region(
      break_test..=break_test,
      exit - 1,
      Some(exit),
      false,
      |target| target,
    )
    .context("missing break branch")?;
  assert!(matches!(plan.else_arm, Some(BranchElse::Lexical(_))));
  assert!(plan.continuation < exit - 1);
  assert!(graph
    .branch_region(break_test..=break_test, exit - 1, None, false, |target| {
      target
    })
    .is_none());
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
  let plan = graph
    .branch_region(0..=0, 8, None, true, |target| target)
    .context("missing join")?;
  assert_eq!(plan.then_arm, 2..7);
  assert_eq!(plan.else_arm, Some(BranchElse::Shared(4..7)));
  assert_eq!(plan.continuation, 7);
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

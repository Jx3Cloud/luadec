use super::iterators::recover;
use super::tests::{blocks, compile};
use super::IteratorKind;
use crate::source::{reconstruct_with_optimization, OptimizationLevel};
use anyhow::{Context, Result};
use mlua::{Function, Lua};

const NUMERIC_LOOP: &[u8] = br#"
  local limit = ...
  for value = Bound("start", 4), Bound("limit", limit), Bound("step", -2) do
    Save(function(delta)
      value = value + delta
      return value
    end)
    if Stop(value) then break end
    Visit(value)
  end
  return Finish()
"#;

const GENERIC_LOOP: &[u8] = br#"
  local limit = ...
  for key, value, extra in Iterator(limit) do
    Save(function(delta)
      value = value + delta
      return key, value, extra
    end)
    if Stop(key) then break end
    Visit(value)
  end
  return Finish()
"#;

#[test]
fn iterator_pass_recovers_both_latch_layouts_without_lifting_the_body() -> Result<()> {
  for (source, expected_kind, latch_width) in [
    (NUMERIC_LOOP, IteratorKind::Numeric, 1),
    (GENERIC_LOOP, IteratorKind::Generic { count: 3 }, 2),
  ] {
    let chunk = compile(source)?;
    let graph = blocks(&chunk)?;
    let plans: Vec<_> = recover(&graph).collect();
    assert_eq!(plans.len(), 1);
    let plan = &plans[0];
    assert_eq!(plan.kind, expected_kind);
    assert_eq!(plan.body.start, plan.entry + 1);
    assert_eq!(plan.continuation, plan.body.end + latch_width);
    let latch = graph.block_at(plan.body.end).context("missing latch")?;
    let entry = graph.block_at(plan.body.start).context("missing body")? - 1;
    assert_eq!(graph.blocks[entry].successors, [Some(latch), None]);
  }
  Ok(())
}

#[test]
fn iterator_pass_accepts_empty_bodies_and_rejects_bypassing_initialization() -> Result<()> {
  for source in [
    b"for i = 1, 2 do end".as_slice(),
    b"for i, v in Iterator() do end".as_slice(),
  ] {
    let chunk = compile(source)?;
    let graph = blocks(&chunk)?;
    assert!(recover(&graph)
      .next()
      .context("missing empty iterator")?
      .body
      .is_empty());
  }
  for source in [NUMERIC_LOOP, GENERIC_LOOP] {
    let mut chunk = compile(source)?;
    let graph = blocks(&chunk)?;
    let body = recover(&graph)
      .next()
      .context("missing iterator")?
      .body
      .start as u32;
    // This edge enters the body without the latch producing its bindings.
    chunk
      .main
      .code
      .splice(0..0, [26, 22 | ((131_071 + body) << 14)]);
    assert!(recover(&blocks(&chunk)?).next().is_none());
  }
  Ok(())
}

#[test]
fn a_forwarded_break_keeps_the_iterators_lexical_exit() -> Result<()> {
  let chunk = compile(
    br#"
    while Ready() do
      for i = 1, 3 do
        if Stop(i) then break end
        Visit(i)
      end
    end
  "#,
  )?;
  let graph = blocks(&chunk)?;
  let plan = recover(&graph)
    .next()
    .context("missing iterator with a forwarded break")?;
  let exit = graph
    .block_at(plan.continuation)
    .context("missing iterator exit")?;
  let [Some(target), None] = graph.blocks[exit].successors else {
    anyhow::bail!("expected a jump back to the while header");
  };
  assert_ne!(exit, target);
  assert!(graph.blocks.iter().any(|block| {
    plan.body.contains(&block.terminator) && block.successors.contains(&Some(target))
  }));
  Ok(())
}

#[test]
fn iterator_source_preserves_control_calls_breaks_and_captured_bindings() -> Result<()> {
  let lua = Lua::new();
  let exercise: Function = lua
    .load(
      r##"
    return function(loop, limit, stop)
      local trace, callbacks = {}, {}
      local function log(label, ...)
        trace[#trace + 1] = label
        for i = 1, select("#", ...) do
          trace[#trace + 1] = tostring((select(i, ...)))
        end
      end
      function Bound(label, value) log(label, value); return value end
      function Stop(value) log("test", value); return value == stop end
      function Visit(value) log("visit", value) end
      function Save(callback) callbacks[#callbacks + 1] = callback end
      function Finish() log("finish"); return #callbacks end
      function Iterator(n)
        log("iterator", n)
        return function(state, key)
          log("advance", state, key)
          if key == nil and state > 0 then return false, 10, "first" end
          if key == false and state > 1 then return 2, 20, nil end
          if key == 2 and state > 2 then return 3, 30, "last" end
        end, n, nil
      end
      local count = loop(limit)
      for _, callback in ipairs(callbacks) do
        log("saved", callback(3))
        log("saved", callback(-1))
      end
      return count, table.concat(trace, ":")
    end
  "##,
    )
    .eval()?;
  for (sample, cases) in [
    (NUMERIC_LOOP, [(7, 0), (-2, 2), (-2, 7)]),
    (GENERIC_LOOP, [(0, 0), (3, 2), (3, 7)]),
  ] {
    let chunk = compile(sample)?;
    let original = lua.load(sample).into_function()?;
    for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
      let mut recovered = Vec::new();
      reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
      let source = String::from_utf8(recovered)?;
      assert!(
        source.contains("for ") && !source.contains("-- basic blocks"),
        "{source}"
      );
      let reconstructed = lua.load(&source).into_function()?;
      for (limit, stop) in cases {
        let expected: (usize, String) = exercise.call((original.clone(), limit, stop))?;
        let actual: (usize, String) = exercise.call((reconstructed.clone(), limit, stop))?;
        assert_eq!(actual, expected, "{source}");
      }
    }
  }
  Ok(())
}

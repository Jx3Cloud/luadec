use super::{fields, InstructionGraph};
use crate::func::{Chunk, Function};
use anyhow::Result;
use mlua::Lua;

fn compile(source: &[u8]) -> Result<Chunk> {
  let lua = Lua::new();
  let bytes = lua.load(source).into_function()?.dump(true);
  Chunk::decode(&bytes)
}

fn check_graph(function: &Function) {
  let graph = InstructionGraph::new(function);
  let boundaries = graph.block_boundaries();
  let mut first_uncovered_word = 0;
  for (pc, instruction) in graph.iter() {
    assert_eq!(pc, first_uncovered_word);
    assert!((pc + 1..=function.code.len()).contains(&instruction.end));
    assert!((pc + 1..instruction.end).all(|data| graph.at(data).is_none()));
    for (next, _) in instruction.flow.successors.into_iter().flatten() {
      assert!(graph.at(next).is_some(), "edge {pc} -> {next}");
      if next != instruction.end {
        assert!(boundaries.contains(&next), "branch into a block at {next}");
      }
    }
    first_uncovered_word = instruction.end;
  }
  assert_eq!(first_uncovered_word, function.code.len());
  assert!(graph.stays_in_prefix(function.code.len()));
  for child in &function.children {
    check_graph(child);
  }
}

#[test]
fn builds_instruction_graphs_for_the_roundtrip_fixtures() -> Result<()> {
  let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures");
  let mut checked = 0;
  for entry in std::fs::read_dir(path)? {
    let entry = entry?;
    if entry.path().extension().is_some_and(|ext| ext == "lua") {
      let chunk = compile(&std::fs::read(entry.path())?)?;
      check_graph(&chunk.main);
      checked += 1;
    }
  }
  assert!(checked > 0);
  Ok(())
}

#[test]
fn payload_words_belong_to_their_instruction() -> Result<()> {
  let chunk = compile(b"local value = 1; return function() return value end")?;
  let graph = InstructionGraph::new(&chunk.main);
  let closure = chunk
    .main
    .code
    .iter()
    .position(|word| word & 63 == 36)
    .unwrap();
  let binds = graph.closure_bindings(closure).unwrap();
  assert_eq!(binds.len(), 1);
  assert!(graph.at(closure + 1).is_none());
  assert_eq!(graph.at(closure).unwrap().end, closure + 2);
  assert!(graph
    .captures_in(closure..closure + 1)
    .contains(fields(binds[0]).2));

  let mut chunk = compile(b"return {1, 2}")?;
  let list = chunk
    .main
    .code
    .iter()
    .position(|word| word & 63 == 34)
    .unwrap();
  chunk.main.code[list] &= !(511 << 14);
  // A large list block number can have the same low bits as CLOSURE.
  chunk.main.code.insert(list + 1, 36);
  let graph = InstructionGraph::new(&chunk.main);
  assert_eq!(graph.at(list).unwrap().end, list + 2);
  assert!(graph.at(list + 1).is_none());
  assert!(graph.closure_bindings(list + 1).is_none());
  check_graph(&chunk.main);
  Ok(())
}

#[test]
fn rejects_a_missing_closure_prototype_during_source_fallback() -> Result<()> {
  let mut chunk = compile(b"return function() end")?;
  let closure = chunk
    .main
    .code
    .iter_mut()
    .find(|word| **word & 63 == 36)
    .unwrap();
  *closure |= 1 << 14;
  let error = crate::source::reconstruct(&chunk, &mut Vec::new()).unwrap_err();
  assert!(format!("{error:#}").contains("unknown child prototype"));
  Ok(())
}

#[test]
fn records_conditional_writes_and_open_call_windows() -> Result<()> {
  let chunk = compile(
    b"return function(value) return value or 1 end, function(read, emit) return emit(read()) end",
  )?;
  let choice = &chunk.main.children[0];
  let graph = InstructionGraph::new(choice);
  let test = choice.code.iter().position(|word| word & 63 == 27).unwrap();
  let (_, result, ..) = fields(choice.code[test]);
  let [Some((taken, writes)), Some((skipped, skipped_writes))] =
    graph.at(test).unwrap().flow.successors
  else {
    panic!("expected two TESTSET edges")
  };
  assert_eq!((taken, skipped), (test + 1, test + 2));
  assert!(writes.contains(result));
  assert!(!skipped_writes.contains(result));

  let calls = &chunk.main.children[1];
  let graph = InstructionGraph::new(calls);
  let tail = calls.code.iter().position(|word| word & 63 == 29).unwrap();
  assert_eq!(graph.open_result(tail - 1), Some(3));
  assert_eq!(graph.open_input(tail), Some(2));
  assert!(!graph.stays_in_prefix(tail + 1));
  assert!(graph.stays_in_prefix(tail + 2));
  Ok(())
}

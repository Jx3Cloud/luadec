use super::{fields, Arity, Capture, Exit, InstructionGraph, Operation, Values};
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
  let boundaries: Vec<_> = boundaries.into_iter().collect();
  for bounds in boundaries.windows(2) {
    let block = graph
      .lift_block(bounds[0]..bounds[1])
      .collect::<Result<Vec<_>, _>>()
      .unwrap();
    assert_eq!(block.first().unwrap().pc, bounds[0]);
    assert_eq!(block.last().unwrap().end, bounds[1]);
    assert!(block[..block.len() - 1]
      .iter()
      .all(|i| i.exit == Exit::Next));
  }
  for child in &function.children {
    check_graph(child);
  }
}

#[test]
fn builds_instruction_graphs_for_the_roundtrip_fixtures() -> Result<()> {
  let path = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/corpus/fixtures");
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
  let Operation::Closure { bindings, .. } = graph.lift(closure).unwrap().operation else {
    panic!("expected CLOSURE with an upvalue binding");
  };
  let bindings = bindings.iter().collect::<Result<Vec<_>, _>>().unwrap();
  let [Capture::Local(captured)] = bindings.as_slice() else {
    panic!("expected a single local binding");
  };
  assert!(graph.at(closure + 1).is_none());
  assert_eq!(graph.at(closure).unwrap().end, closure + 2);
  assert!(graph.captures_in(closure..closure + 1).contains(*captured));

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
  assert!(graph.lift(list + 1).is_err());
  let Operation::List(batch) = graph.lift(list).unwrap().operation else {
    panic!("expected SETLIST with a payload block number");
  };
  assert_eq!(batch.offset(), Some(1750));
  assert!(!batch.reads_fixed_operand(batch.table));
  assert!(batch.reads_fixed_operand(batch.table + 1));
  assert!(batch.reads_fixed_operand(batch.table + 2));
  assert!(!batch.reads_fixed_operand(batch.table + 3));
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
  let call = graph.lift(tail - 1).unwrap();
  assert!(matches!(
    call.operation,
    Operation::Call {
      callee: 3,
      arguments: Values {
        count: Arity::Fixed(0),
        ..
      },
      results: Arity::Open
    }
  ));
  let lifted_tail = graph.lift(tail).unwrap();
  assert!(matches!(
    lifted_tail.operation,
    Operation::TailCall {
      callee: 2,
      arguments: Values {
        first: 3,
        count: Arity::Open
      }
    }
  ));
  assert_eq!(lifted_tail.exit, Exit::TailCall { resume: tail + 1 });
  assert!(!graph.stays_in_prefix(tail + 1));
  assert!(graph.stays_in_prefix(tail + 2));
  Ok(())
}

#[test]
fn generic_iterator_writes_results_on_both_edges() -> Result<()> {
  let chunk = compile(b"for key, value in Iterator() do Save(key, value) end")?;
  let graph = InstructionGraph::new(&chunk.main);
  let (pc, base) = graph
    .iter()
    .find_map(|(pc, instruction)| match instruction.operation {
      Operation::IteratorStep { base, results: 2 } => Some((pc, base)),
      _ => None,
    })
    .expect("expected the generic iterator latch");
  let graph_entry = graph.at(pc).unwrap();
  let Exit::Branch { taken, skipped } = graph_entry.exit else {
    panic!("expected both iterator successors");
  };
  use crate::registers::{range, slot};
  let results = range(base + 3, base + 5);
  assert_eq!(graph_entry.flow.reads, range(base, base + 3));
  assert_eq!(
    graph_entry.flow.successors,
    [
      Some((taken, results | slot(base + 2))),
      Some((skipped, results)),
    ]
  );
  Ok(())
}

#[test]
fn structured_and_fallback_sources_execute_the_same_block_operations() -> Result<()> {
  use crate::ir::Node;
  use crate::source::OptimizationLevel;

  let sample = br#"
    local function values(seed, ...)
      return seed, ...
    end
    local function from_scope(seed)
      local result
      do
        local snapshot = seed
        result = function() return snapshot end
      end
      return result
    end
    local first, second = from_scope(4), from_scope(9)
    local list = {first(), values(20, 30)}
    local function counter(total)
      return function(delta)
        total = total + delta
        return total
      end
    end
    local add = counter(0)
    local sum, count = 0, 0
    for i = 1, 3 do sum = sum + i end
    for i, value in ipairs(list) do count = add(value + i) end
    local object = {factor = 2}
    function object:calculate(value)
      self.result = -(value * self.factor) + sum
      return self.result
    end
    BlockOperationResult = object:calculate(count)
    if second() == 9 and #list == 3 then
      return string.format("%d/%d/%d", list[1], list[2], list[3]) .. "/" .. BlockOperationResult
    end
    return "wrong"
  "#;
  let chunk = compile(sample)?;
  let mut root = Node::lift(&chunk.main, OptimizationLevel::Roundtrip);
  assert!(root.body.is_some());
  let encoding = crate::source::LiteralEncoding::new(&chunk.main, Default::default());
  let mut structured = Vec::new();
  crate::render::write_node(
    chunk.layout,
    &root,
    &mut structured,
    OptimizationLevel::Roundtrip,
    encoding,
    None,
  )?;

  fn use_blocks(node: &mut Node<'_>) {
    node.body = None;
    node.children.iter_mut().for_each(use_blocks);
  }
  use_blocks(&mut root);
  let mut fallback = Vec::new();
  crate::render::write_node(
    chunk.layout,
    &root,
    &mut fallback,
    OptimizationLevel::Roundtrip,
    encoding,
    None,
  )?;

  for source in [sample.as_slice(), &structured, &fallback] {
    let lua = Lua::new();
    let result: String = lua.load(source).eval()?;
    assert_eq!(
      result,
      "4/20/30/-114",
      "{}",
      String::from_utf8_lossy(source)
    );
  }
  Ok(())
}

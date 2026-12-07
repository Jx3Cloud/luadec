use super::tests::{blocks, compile};
use super::{AnalyzeValueRegion, ValueTest};
use crate::bytecode::{InstructionGraph, Operation, RegisterCopy, Test};
use crate::pass::Analyze;
use anyhow::{Context, Result};

#[test]
fn value_region_records_the_selected_register_and_the_lazy_fallback() -> Result<()> {
  let chunk = compile(b"local input = ...; return input or Load()")?;
  let graph = InstructionGraph::new(&chunk.main);
  let blocks = blocks(&chunk)?;
  let test = graph
    .iter()
    .find_map(|(pc, _)| graph.test_set(pc).map(|_| pc))
    .context("missing TESTSET")?;
  let plan = AnalyzeValueRegion::new(&graph, Some(&blocks))
    .analyze(test..chunk.main.code.len())
    .context("missing short-circuit region")?;
  assert_eq!(plan.terms.len(), 1);
  let term = &plan.terms[0];
  assert_eq!(term.setup, test..test);
  assert!(matches!(term.test, ValueTest::Register {
    source: 0,
    on_jump_copy: Some(RegisterCopy { source: 0, destination }),
    jump_on_truthy: true,
  } if destination == plan.result));
  assert_eq!(term.taken, plan.continuation);
  assert_eq!(plan.fallback, term.skipped..plan.continuation);
  Ok(())
}

#[test]
fn value_setup_owns_a_closures_binding_words() -> Result<()> {
  let chunk = compile(b"local input = ...; return input and function() return input end")?;
  let graph = InstructionGraph::new(&chunk.main);
  let blocks = blocks(&chunk)?;
  let test = graph
    .iter()
    .find_map(|(pc, _)| graph.test_set(pc).map(|_| pc))
    .context("missing TESTSET")?;
  let plan = AnalyzeValueRegion::new(&graph, Some(&blocks))
    .analyze(test..chunk.main.code.len())
    .context("missing closure-valued fallback")?;
  let producer = graph
    .lift(plan.fallback.start)
    .map_err(anyhow::Error::msg)?;
  let Operation::Closure { bindings, .. } = producer.operation else {
    anyhow::bail!("fallback should start with the closure");
  };
  assert_eq!(bindings.iter().count(), 1);
  assert!(graph.at(producer.pc + 1).is_none());
  assert_eq!(producer.end, plan.fallback.end);
  Ok(())
}

#[test]
fn value_region_identifies_a_boolean_load_alongside_register_values() -> Result<()> {
  let chunk = compile(b"local left, right, fallback = ...; return left and right < 5 or fallback")?;
  let graph = InstructionGraph::new(&chunk.main);
  let blocks = blocks(&chunk)?;
  let first = graph
    .iter()
    .find(|(pc, _)| {
      graph.lift(*pc).is_ok_and(|instruction| {
        matches!(instruction.operation, Operation::Test(Test::Truth { .. }))
      })
    })
    .context("missing TEST")?
    .0;
  let plan = AnalyzeValueRegion::new(&graph, Some(&blocks))
    .analyze(first..chunk.main.code.len())
    .context("missing value choice with a boolean tail")?;
  assert!(plan.has_boolean_tail);
  let [left, comparison] = plan.terms.as_slice() else {
    anyhow::bail!("expected two tests");
  };
  assert_eq!(left.taken, plan.fallback.start);
  assert_eq!(left.literal_on_jump, None);
  assert_eq!(comparison.test, ValueTest::Comparison);
  assert_eq!(comparison.literal_on_jump, Some(true));
  assert!(comparison.taken < plan.continuation);
  Ok(())
}

#[test]
fn value_region_declines_an_entry_that_skips_the_test_set_copy() -> Result<()> {
  let mut chunk = compile(b"local input = ...; return input or Load()")?;
  let graph = InstructionGraph::new(&chunk.main);
  let test = graph
    .iter()
    .find_map(|(pc, _)| graph.test_set(pc).map(|_| pc))
    .context("missing TESTSET")?;
  let paired = test as u32 + 3;
  chunk
    .main
    .code
    .splice(0..0, [26, 22 | ((131_071 + paired - 2) << 14)]);
  let graph = InstructionGraph::new(&chunk.main);
  let blocks = blocks(&chunk)?;
  assert!(AnalyzeValueRegion::new(&graph, Some(&blocks))
    .analyze(test + 2..chunk.main.code.len())
    .is_none());
  Ok(())
}

use super::OptimizationLevel;
use crate::func::{Chunk, Function};
use crate::ir::Node;
use crate::render::write_node;
use anyhow::Result;
use std::collections::HashSet;

const COMPILATION_BUDGET: usize = 32;

pub struct SolvedSource {
  pub source: Vec<u8>,
  pub compiled: Chunk,
  pub attempts: usize,
  pub solved: bool,
}

fn differing_functions(original: &Function, compiled: &Function) -> HashSet<String> {
  fn visit(
    original: &Function,
    compiled: &Function,
    path: &str,
    differences: &mut HashSet<String>,
  ) {
    if original.signature != compiled.signature
      || original.code != compiled.code
      || original.constants != compiled.constants
      || original.children.len() != compiled.children.len()
    {
      differences.insert(path.to_owned());
    }
    for (index, (a, b)) in original.children.iter().zip(&compiled.children).enumerate() {
      visit(a, b, &format!("{path}.{index}"), differences);
    }
  }
  let mut differences = HashSet::new();
  visit(original, compiled, "0", &mut differences);
  differences
}

/// Search the renderer's declaration choices against an executable roundtrip.
/// Candidate compilations may fail, for example when a block exhausts its locals.
pub fn solve_roundtrip(
  original: &Chunk,
  mut compile: impl FnMut(&[u8]) -> Result<Chunk>,
) -> Result<SolvedSource> {
  let mut root = Node::lift(&original.main, OptimizationLevel::Roundtrip);
  let mut source = Vec::new();
  let mut prototypes = write_node(original.layout, &root, &mut source, Some(&[]))?;
  let compiled = compile(&source)?;
  let mut result = SolvedSource {
    source,
    compiled,
    attempts: 0,
    solved: false,
  };
  let number_model = |chunk: &Chunk| (chunk.layout.number, chunk.layout.integral);
  if number_model(original) != number_model(&result.compiled) {
    return Ok(result);
  }
  let mut differences = differing_functions(&original.main, &result.compiled.main);
  if differences.is_empty() {
    return Ok(result);
  }
  // A terminal assignment can leave the same stores with either staged
  // operands or existing locals. Recompile the alternate lowering before
  // using it, and leave already exact prototypes on the ordinary path.
  let alternate = Node::lift_with_terminal_assignments(
    &original.main,
    OptimizationLevel::Roundtrip,
    Some((&differences, "0")),
  );
  let mut source = Vec::new();
  let alternate_prototypes = write_node(original.layout, &alternate, &mut source, Some(&[]))?;
  if source != result.source {
    result.attempts += 1;
    if let Ok(compiled) = compile(&source) {
      if number_model(original) == number_model(&compiled) {
        let next = differing_functions(&original.main, &compiled.main);
        if next.is_empty() {
          return Ok(SolvedSource {
            source,
            compiled,
            attempts: result.attempts,
            solved: true,
          });
        }
        if next.len() < differences.len() && next.is_subset(&differences) {
          root = alternate;
          prototypes = alternate_prototypes;
          differences = next;
        }
      }
    }
  }
  let mut selected = Vec::new();
  while !differences.is_empty() && result.attempts < COMPILATION_BUDGET {
    let eligible: Vec<_> = prototypes
      .iter()
      .enumerate()
      .filter(|(index, path)| differences.contains(*path) && !selected.contains(index))
      .map(|(index, _)| index)
      .collect();
    // Most sites can be decided individually. Try pairs in the same function
    // too, since an earlier declaration can shift the later allocation.
    let singles = eligible.iter().map(|&index| vec![index]);
    let prototypes = &prototypes;
    let pairs = eligible.iter().enumerate().flat_map(|(at, &first)| {
      eligible[at + 1..]
        .iter()
        .copied()
        .filter(move |&second| prototypes[first] == prototypes[second])
        .map(move |second| vec![first, second])
    });
    let mut improved = None;
    for choices in singles
      .chain(pairs)
      .take(COMPILATION_BUDGET - result.attempts)
    {
      let mut trial = selected.clone();
      trial.extend(choices);
      let mut source = Vec::new();
      write_node(original.layout, &root, &mut source, Some(&trial))?;
      result.attempts += 1;
      let Ok(compiled) = compile(&source) else {
        continue;
      };
      if number_model(original) != number_model(&compiled) {
        continue;
      }
      let next = differing_functions(&original.main, &compiled.main);
      if next.is_empty() {
        return Ok(SolvedSource {
          source,
          compiled,
          attempts: result.attempts,
          solved: true,
        });
      }
      if next.len() < differences.len() && next.is_subset(&differences) {
        improved = Some((trial, next));
        break;
      }
    }
    let Some((next_choices, next_differences)) = improved else {
      break;
    };
    selected = next_choices;
    differences = next_differences;
  }
  Ok(result)
}

use super::OptimizationLevel;
use crate::func::{Chunk, Function};
use crate::ir::Node;
use crate::render::write_node;
use anyhow::Result;
use std::collections::{BTreeMap, HashSet};

const COMPILATION_BUDGET: usize = 32;
const RENDER_BUDGET: usize = 4 * COMPILATION_BUDGET;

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

/// Enumerate assignments in order of increasing changes to the default layout.
fn layouts(sites: usize) -> impl Iterator<Item = Vec<usize>> {
  (1..=sites).flat_map(move |count| {
    std::iter::successors(Some((0..count).collect::<Vec<_>>()), move |layout| {
      let last = (0..count).rfind(|&index| layout[index] < sites - count + index)?;
      let mut next = layout.clone();
      let start = next[last] + 1;
      for (position, slot) in next[last..].iter_mut().enumerate() {
        *slot = start + position;
      }
      Some(next)
    })
  })
}

/// Search the renderer's layout choices against an executable roundtrip.
/// Candidate compilations may fail, for example when a block exhausts its locals.
pub fn solve_roundtrip(
  original: &Chunk,
  mut compile: impl FnMut(&[u8]) -> Result<Chunk>,
) -> Result<SolvedSource> {
  let mut root = Node::lift(&original.main, OptimizationLevel::Roundtrip);
  let mut source = Vec::new();
  let mut sites = write_node(original.layout, &root, &mut source, Some(&[]))?;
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
  let alternate_sites = write_node(original.layout, &alternate, &mut source, Some(&[]))?;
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
          sites = alternate_sites;
          differences = next;
          result.source = source;
          result.compiled = compiled;
        }
      }
    }
  }
  // Combine choices within each prototype and keep them only while all
  // previously exact prototypes remain exact.
  let mut groups = BTreeMap::<_, Vec<_>>::new();
  for choice in &sites {
    if differences.contains(&choice.prototype) {
      groups
        .entry(&choice.prototype)
        .or_default()
        .push(choice.site);
    }
  }
  let mut selected = Vec::new();
  let mut renders = 0;
  for (prototype, sites) in groups {
    if result.attempts == COMPILATION_BUDGET || renders == RENDER_BUDGET {
      break;
    }
    if !differences.contains(prototype) {
      continue;
    }
    // Several selections can render the same source when one choice hides
    // another. Retry that source only if the acceptance target changes.
    let mut seen = HashSet::new();
    let mut improved = None;
    for choices in layouts(sites.len()).take(RENDER_BUDGET - renders) {
      if result.attempts == COMPILATION_BUDGET {
        break;
      }
      renders += 1;
      let mut trial = selected.clone();
      trial.extend(choices.into_iter().map(|position| sites[position]));
      let mut source = Vec::new();
      write_node(original.layout, &root, &mut source, Some(&trial))?;
      if source == result.source || seen.contains(&source) {
        continue;
      }
      result.attempts += 1;
      if let Some(compiled) = compile(&source)
        .ok()
        .filter(|chunk| number_model(original) == number_model(chunk))
      {
        let next = differing_functions(&original.main, &compiled.main);
        if next.is_empty() {
          return Ok(SolvedSource {
            source,
            compiled,
            attempts: result.attempts,
            solved: true,
          });
        }
        if !next.contains(prototype) && next.is_subset(&differences) {
          result.source = source;
          result.compiled = compiled;
          improved = Some((trial, next));
          break;
        }
      }
      seen.insert(source);
    }
    if let Some((next_choices, next_differences)) = improved {
      selected = next_choices;
      differences = next_differences;
    }
  }
  Ok(result)
}

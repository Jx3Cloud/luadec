use super::OptimizationLevel;
use crate::func::{Chunk, Function};
use crate::ir::{LiftAlternatives, Node};
use crate::render::write_node;
use anyhow::Result;
use std::collections::{BTreeMap, HashSet};

const COMPILATION_BUDGET: usize = 32;
const RENDER_BUDGET: usize = 4 * COMPILATION_BUDGET;
const COMPOSED_RENDER_TRIALS: usize = 2;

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

fn has_capture_scope(function: &Function, path: &str, differences: &HashSet<String>) -> bool {
  (differences.contains(path) && function.code.iter().any(|word| word & 63 == 35))
    || function
      .children
      .iter()
      .enumerate()
      .any(|(index, child)| has_capture_scope(child, &format!("{path}.{index}"), differences))
}

fn number_model(chunk: &Chunk) -> (u8, bool) {
  (chunk.layout.number, chunk.layout.integral)
}

fn swap_lifted_prototypes<'a>(
  current: &mut Node<'a>,
  alternate: &mut Node<'a>,
  path: &str,
  changed: &HashSet<String>,
) {
  if changed.contains(path) {
    // Render choices identify statements by address. Leave each child in
    // place unless that child's own prototype needs to be searched.
    std::mem::swap(&mut current.children, &mut alternate.children);
    std::mem::swap(current, alternate);
  }
  for (index, (current, alternate)) in current
    .children
    .iter_mut()
    .zip(&mut alternate.children)
    .enumerate()
  {
    swap_lifted_prototypes(current, alternate, &format!("{path}.{index}"), changed);
  }
}

fn try_alternative(
  original: &Chunk,
  compile: &mut impl FnMut(&[u8]) -> Result<Chunk>,
  result: &mut SolvedSource,
  differences: &HashSet<String>,
  source: Vec<u8>,
  required: Option<&str>,
) -> Option<HashSet<String>> {
  if source == result.source {
    return None;
  }
  result.attempts += 1;
  let compiled = compile(&source).ok()?;
  if number_model(original) != number_model(&compiled) {
    return None;
  }
  let next = differing_functions(&original.main, &compiled.main);
  if next.len() >= differences.len()
    || !next.is_subset(differences)
    || required.is_some_and(|prototype| next.contains(prototype))
  {
    return None;
  }
  result.source = source;
  result.compiled = compiled;
  result.solved = next.is_empty();
  Some(next)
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
  let none = HashSet::new();
  let alternate = Node::lift_with_alternatives(
    &original.main,
    OptimizationLevel::Roundtrip,
    Some((
      &LiftAlternatives {
        terminal_assignments: &differences,
        capture_scopes: &none,
        register_lifetimes: &none,
      },
      "0",
    )),
  );
  let mut source = Vec::new();
  let alternate_sites = write_node(original.layout, &alternate, &mut source, Some(&[]))?;
  let mut terminal_assignments = HashSet::new();
  let mut lift_sources = HashSet::from([source.clone()]);
  if let Some(next) = try_alternative(
    original,
    &mut compile,
    &mut result,
    &differences,
    source,
    None,
  ) {
    if result.solved {
      return Ok(result);
    }
    root = alternate;
    sites = alternate_sites;
    terminal_assignments = std::mem::replace(&mut differences, next);
  }
  let unselected_source = result.source.clone();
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
      if source == result.source || !seen.insert(source.clone()) {
        continue;
      }
      if let Some(next) = try_alternative(
        original,
        &mut compile,
        &mut result,
        &differences,
        source,
        Some(prototype),
      ) {
        if result.solved {
          return Ok(result);
        }
        improved = Some((trial, next));
        break;
      }
    }
    if let Some((next_choices, next_differences)) = improved {
      selected = next_choices;
      differences = next_differences;
    }
  }
  // A captured call can admit a different lexical start for the block
  // that releases its bindings. Check it after ordinary renderer choices
  // so it cannot displace an existing match within the search budget.
  let mut capture_scopes = HashSet::new();
  if result.attempts < COMPILATION_BUDGET && has_capture_scope(&original.main, "0", &differences) {
    let alternate = Node::lift_with_alternatives(
      &original.main,
      OptimizationLevel::Roundtrip,
      Some((
        &LiftAlternatives {
          terminal_assignments: &terminal_assignments,
          capture_scopes: &differences,
          register_lifetimes: &none,
        },
        "0",
      )),
    );
    let mut source = Vec::new();
    write_node(original.layout, &alternate, &mut source, Some(&[]))?;
    if source != unselected_source && lift_sources.insert(source.clone()) {
      if let Some(next) = try_alternative(
        original,
        &mut compile,
        &mut result,
        &differences,
        source,
        None,
      ) {
        capture_scopes = std::mem::replace(&mut differences, next);
        root = alternate;
        selected.clear();
      }
    }
  }
  // A following allocation can show that an otherwise dead local is
  // still in scope. Check that layout only in unresolved prototypes.
  if !differences.is_empty() && result.attempts < COMPILATION_BUDGET {
    let alternate = Node::lift_with_alternatives(
      &original.main,
      OptimizationLevel::Roundtrip,
      Some((
        &LiftAlternatives {
          terminal_assignments: &terminal_assignments,
          capture_scopes: &capture_scopes,
          register_lifetimes: &differences,
        },
        "0",
      )),
    );
    let mut source = Vec::new();
    write_node(original.layout, &alternate, &mut source, Some(&[]))?;
    if source != unselected_source && lift_sources.insert(source.clone()) {
      if let Some(next) = try_alternative(
        original,
        &mut compile,
        &mut result,
        &differences,
        source,
        None,
      ) {
        differences = next;
        root = alternate;
        selected.clear();
      }
    }
  }

  // Two lowering changes can be necessary in the same prototype. An
  // individually unsuccessful alternative can also expose a renderer site
  // that was absent from the default lift.
  for (terminal, capture, lifetime) in [
    (true, false, true),
    (false, true, true),
    (true, true, false),
    (true, true, true),
  ] {
    if differences.is_empty() {
      break;
    }
    if capture && !has_capture_scope(&original.main, "0", &differences) {
      continue;
    }
    let paths = |enabled| if enabled { &differences } else { &none };
    let mut alternate = Node::lift_with_alternatives(
      &original.main,
      OptimizationLevel::Roundtrip,
      Some((
        &LiftAlternatives {
          terminal_assignments: paths(terminal),
          capture_scopes: paths(capture),
          register_lifetimes: paths(lifetime),
        },
        "0",
      )),
    );
    swap_lifted_prototypes(&mut root, &mut alternate, "0", &differences);
    let mut source = Vec::new();
    let sites = write_node(original.layout, &root, &mut source, Some(&selected))?;
    let changed_source = source != result.source;
    let mut next = (changed_source && lift_sources.insert(source.clone()))
      .then(|| {
        try_alternative(
          original,
          &mut compile,
          &mut result,
          &differences,
          source,
          None,
        )
      })
      .flatten();
    if changed_source && next.is_none() {
      for choice in sites
        .into_iter()
        .filter(|choice| differences.contains(&choice.prototype))
        .take(COMPOSED_RENDER_TRIALS)
      {
        let mut trial = selected.clone();
        trial.push(choice.site);
        let mut source = Vec::new();
        write_node(original.layout, &root, &mut source, Some(&trial))?;
        if source != result.source && lift_sources.insert(source.clone()) {
          next = try_alternative(
            original,
            &mut compile,
            &mut result,
            &differences,
            source,
            Some(&choice.prototype),
          );
          if next.is_some() {
            selected = trial;
            break;
          }
        }
      }
    }
    if let Some(next) = next {
      differences = next;
    } else {
      swap_lifted_prototypes(&mut root, &mut alternate, "0", &differences);
    }
  }
  Ok(result)
}

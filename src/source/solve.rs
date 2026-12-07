use super::OptimizationLevel;
use crate::func::{Chunk, Function, Layout};
use crate::ir::{LiftAlternatives, Node};
use crate::render::{write_node, RenderChoice, RenderSite};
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
  let root = Node::lift(&original.main, OptimizationLevel::Roundtrip);
  let initial = render(original.layout, &root, &[])?;
  let compiled = compile(&initial.source)?;
  let result = SolvedSource {
    source: initial.source,
    compiled,
    attempts: 0,
    solved: false,
  };
  if number_model(original) != number_model(&result.compiled) {
    return Ok(result);
  }
  let differences = differing_functions(&original.main, &result.compiled.main);
  if differences.is_empty() {
    return Ok(result);
  }
  let mut search = Search {
    original,
    compile,
    result,
    differences,
    root,
    selected: Vec::new(),
    lifted_sources: HashSet::new(),
  };
  search.run(initial.sites)?;
  Ok(search.result)
}

struct Rendered {
  source: Vec<u8>,
  sites: Vec<RenderChoice>,
}

fn render(layout: Layout, root: &Node<'_>, selected: &[RenderSite]) -> Result<Rendered> {
  let mut source = Vec::new();
  let sites = write_node(layout, root, &mut source, Some(selected))?;
  Ok(Rendered { source, sites })
}

struct Search<'a, Compile> {
  original: &'a Chunk,
  compile: Compile,
  result: SolvedSource,
  differences: HashSet<String>,
  root: Node<'a>,
  selected: Vec<RenderSite>,
  lifted_sources: HashSet<Vec<u8>>,
}

impl<'a, Compile: FnMut(&[u8]) -> Result<Chunk>> Search<'a, Compile> {
  fn run(&mut self, mut sites: Vec<RenderChoice>) -> Result<()> {
    let none = HashSet::new();
    // Try terminal assignments before searching renderer layouts. Keep the
    // prototype tree only when its exact matches improve.
    let mut terminal_assignments = HashSet::new();
    let initial_differences = self.differences.clone();
    let terminal = self.lift(&LiftAlternatives {
      terminal_assignments: &initial_differences,
      capture_scopes: &none,
      register_lifetimes: &none,
    });
    if let Some(replacement) = self.try_full_lift(terminal, None)? {
      sites = replacement;
      terminal_assignments = initial_differences;
    }
    if self.differences.is_empty() {
      return Ok(());
    }
    let unselected_source = self.result.source.clone();
    self.search_renderer(sites)?;
    self.try_scope_and_lifetime_lifts(&terminal_assignments, &unselected_source)?;
    self.search_composed_lifts()
  }

  fn lift(&self, choices: &LiftAlternatives<'_>) -> Node<'a> {
    Node::lift_with_alternatives(
      &self.original.main,
      OptimizationLevel::Roundtrip,
      Some((choices, "0")),
    )
  }

  fn can_compile(&self) -> bool {
    self.result.attempts < COMPILATION_BUDGET
  }

  fn try_source(&mut self, source: Vec<u8>, required: Option<&str>) -> bool {
    if !self.can_compile() || source == self.result.source {
      return false;
    }
    self.result.attempts += 1;
    let Ok(compiled) = (self.compile)(&source) else {
      return false;
    };
    if number_model(self.original) != number_model(&compiled) {
      return false;
    }
    let next = differing_functions(&self.original.main, &compiled.main);
    if next.len() >= self.differences.len()
      || !next.is_subset(&self.differences)
      || required.is_some_and(|prototype| next.contains(prototype))
    {
      return false;
    }
    self.result.source = source;
    self.result.compiled = compiled;
    self.result.solved = next.is_empty();
    self.differences = next;
    true
  }

  fn try_full_lift(
    &mut self,
    alternate: Node<'a>,
    original_layout_source: Option<&[u8]>,
  ) -> Result<Option<Vec<RenderChoice>>> {
    let Rendered { source, sites } = render(self.original.layout, &alternate, &[])?;
    if original_layout_source.is_some_and(|baseline| source == baseline)
      || !self.lifted_sources.insert(source.clone())
      || !self.try_source(source, None)
    {
      return Ok(None);
    }
    self.root = alternate;
    self.selected.clear();
    Ok(Some(sites))
  }

  fn search_renderer(&mut self, sites: Vec<RenderChoice>) -> Result<()> {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    for choice in sites {
      if self.differences.contains(&choice.prototype) {
        groups
          .entry(choice.prototype)
          .or_default()
          .push(choice.site);
      }
    }
    let mut renders_left = RENDER_BUDGET;
    for (prototype, sites) in groups {
      if !self.can_compile() || renders_left == 0 || self.differences.is_empty() {
        break;
      }
      if !self.differences.contains(&prototype) {
        continue;
      }
      // Different selections can produce the same source if a layout
      // hides an inner choice. The acceptance target fixes this cache.
      let mut seen = HashSet::new();
      for choices in layouts(sites.len()).take(renders_left) {
        if !self.can_compile() {
          break;
        }
        renders_left -= 1;
        let mut trial = self.selected.clone();
        trial.extend(choices.into_iter().map(|position| sites[position]));
        let Rendered { source, .. } = render(self.original.layout, &self.root, &trial)?;
        if source != self.result.source
          && seen.insert(source.clone())
          && self.try_source(source, Some(&prototype))
        {
          self.selected = trial;
          break;
        }
      }
    }
    Ok(())
  }

  fn try_scope_and_lifetime_lifts(
    &mut self,
    terminal_assignments: &HashSet<String>,
    unselected_source: &[u8],
  ) -> Result<()> {
    let mut capture_scopes = HashSet::new();
    // Search a different lexical start after ordinary renderer choices.
    // A newly scoped capture must preserve the existing exact matches.
    if self.can_compile() && has_capture_scope(&self.original.main, "0", &self.differences) {
      let candidate = self.differences.clone();
      let alternate = self.lift(&LiftAlternatives {
        terminal_assignments,
        capture_scopes: &candidate,
        register_lifetimes: &HashSet::new(),
      });
      if self
        .try_full_lift(alternate, Some(unselected_source))?
        .is_some()
      {
        capture_scopes = candidate;
      }
    }
    // A later allocation can reveal a local that remains in scope.
    if self.can_compile() && !self.differences.is_empty() {
      let alternate = self.lift(&LiftAlternatives {
        terminal_assignments,
        capture_scopes: &capture_scopes,
        register_lifetimes: &self.differences,
      });
      self.try_full_lift(alternate, Some(unselected_source))?;
    }
    Ok(())
  }

  fn search_composed_lifts(&mut self) -> Result<()> {
    let none = HashSet::new();
    for (terminal, capture, lifetime) in [
      (true, false, true),
      (false, true, true),
      (true, true, false),
      (true, true, true),
    ] {
      if self.differences.is_empty() || !self.can_compile() {
        break;
      }
      if capture && !has_capture_scope(&self.original.main, "0", &self.differences) {
        continue;
      }
      let changed = self.differences.clone();
      let paths = |enabled| if enabled { &changed } else { &none };
      let mut alternate = self.lift(&LiftAlternatives {
        terminal_assignments: paths(terminal),
        capture_scopes: paths(capture),
        register_lifetimes: paths(lifetime),
      });
      // Only these prototypes change address. Choices in other prototypes
      // keep their original statement identities.
      swap_lifted_prototypes(&mut self.root, &mut alternate, "0", &changed);
      if !self.try_composed_layout()? {
        swap_lifted_prototypes(&mut self.root, &mut alternate, "0", &changed);
      }
    }
    Ok(())
  }

  fn try_composed_layout(&mut self) -> Result<bool> {
    let Rendered { source, sites } = render(self.original.layout, &self.root, &self.selected)?;
    if source == self.result.source {
      return Ok(false);
    }
    if self.lifted_sources.insert(source.clone()) && self.try_source(source, None) {
      return Ok(true);
    }

    // An alternate lift can expose a layout choice absent from the
    // original tree. Try a bounded number of those choices on this lift.
    let sites: Vec<_> = sites
      .into_iter()
      .filter(|choice| self.differences.contains(&choice.prototype))
      .take(COMPOSED_RENDER_TRIALS)
      .collect();
    for choice in sites {
      if !self.can_compile() {
        break;
      }
      let mut trial = self.selected.clone();
      trial.push(choice.site);
      let Rendered { source, .. } = render(self.original.layout, &self.root, &trial)?;
      if source != self.result.source
        && self.lifted_sources.insert(source.clone())
        && self.try_source(source, Some(&choice.prototype))
      {
        self.selected = trial;
        return Ok(true);
      }
    }
    Ok(false)
  }
}

#[cfg(test)]
mod tests {
  use super::*;
  use mlua::Lua;
  use std::cell::Cell;

  #[test]
  fn rejected_candidates_count_toward_the_shared_compilation_budget() -> Result<()> {
    let lua = Lua::new();
    let bytes = lua.load("return 1").into_function()?.dump(true);
    let original = Chunk::decode(&bytes)?;
    let compiled = Chunk::decode(&bytes)?;
    let calls = Cell::new(0);
    let mut search = Search {
      original: &original,
      compile: |_: &[u8]| {
        calls.set(calls.get() + 1);
        anyhow::bail!("candidate did not compile")
      },
      result: SolvedSource {
        source: b"return 1".to_vec(),
        compiled,
        attempts: COMPILATION_BUDGET - 1,
        solved: false,
      },
      differences: HashSet::from(["0".to_owned()]),
      root: Node::lift(&original.main, OptimizationLevel::Roundtrip),
      selected: Vec::new(),
      lifted_sources: HashSet::new(),
    };

    assert!(!search.try_source(b"return 2".to_vec(), Some("0")));
    assert!(!search.try_source(b"return 3".to_vec(), None));
    assert_eq!(calls.get(), 1);
    assert_eq!(search.result.attempts, COMPILATION_BUDGET);
    assert_eq!(search.result.source, b"return 1");
    Ok(())
  }
}

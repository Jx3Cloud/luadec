use super::{check_with_runner, compare_executable, run};
use anyhow::{ensure, Context, Result};
use deluac::func::{Chunk, Function};
use deluac::source::{render_source, solve_roundtrip, OptimizationLevel};
use mlua::Lua;
use std::collections::{BTreeMap, BTreeSet};

#[path = "repeated_patterns.rs"]
mod repeated;
#[path = "operand_frame_replay.rs"]
mod replay;

const ASSIGNMENT_EXERCISE: &str = include_str!("../corpus/fixtures/assignment_operand_windows.lua");
const BRANCH_EXERCISE: &str = include_str!("../corpus/fixtures/branch_operand_frames.lua");
const REPEATED_EXERCISE: &str = include_str!("../corpus/fixtures/repeated_operand_patterns.lua");
const REPEATED_DIFFERENCES: &str =
  include_str!("../corpus/fixtures/repeated_operand_pattern_differences.txt");

const TAIL_CALL: &str = "return notify(out, slot, key)";
const EARLY_RETURN: &str = "if not active then return out, slot end\nreturn notify(out, slot, key)";
const GUARDED_CALL: &str =
  "if active and key then notify(out, slot, key) end\nreturn out, slot, key";
const CAPTURE_ASSIGNMENT: &str = "return function() return notify(out, slot, key) end";
const CAPTURE_BRANCH: &str = "spare = delta\nreturn function() return emit(spare) end";

#[derive(Default)]
struct FixtureChecks {
  require_plain_exact: bool,
  known_solved_difference: bool,
}

type Fixtures = BTreeMap<String, FixtureChecks>;
type FixtureRunner = fn(&[u8], &str) -> Result<String>;

#[derive(Default)]
struct BytecodeTotals {
  fixtures: usize,
  plain: usize,
  solved: usize,
}

impl BytecodeTotals {
  fn add(&mut self, other: Self) {
    self.fixtures += other.fixtures;
    self.plain += other.plain;
    self.solved += other.solved;
  }
}

fn executable_matches(original: &Function, rebuilt: &Function) -> bool {
  original.signature == rebuilt.signature
    && original.code == rebuilt.code
    && original.constants == rebuilt.constants
    && original.children.len() == rebuilt.children.len()
    && original
      .children
      .iter()
      .zip(&rebuilt.children)
      .all(|(a, b)| executable_matches(a, b))
}

fn check_bytecode(
  sample: &str,
  exercise: &str,
  checks: &FixtureChecks,
  run: FixtureRunner,
) -> Result<(bool, bool)> {
  let lua = Lua::new();
  let original_bytes = lua.load(sample).into_function()?.dump(true);
  let original = Chunk::decode(&original_bytes)?;
  let compile = |source: &[u8]| Chunk::decode(&lua.load(source).into_function()?.dump(true));
  let mut source = Vec::new();
  render_source(&original, &mut source, OptimizationLevel::Roundtrip)?;
  let plain = compile(&source)?;
  let plain_exact = executable_matches(&original.main, &plain.main);
  if checks.require_plain_exact && !plain_exact {
    compare_executable(
      &original.main,
      &plain.main,
      &String::from_utf8_lossy(&source),
    );
  }

  let solved = solve_roundtrip(&original, compile)?;
  let solved_exact = executable_matches(&original.main, &solved.compiled.main);
  if !checks.known_solved_difference && !solved_exact {
    compare_executable(
      &original.main,
      &solved.compiled.main,
      &String::from_utf8_lossy(&solved.source),
    );
  }
  assert_eq!(
    run(&original_bytes, exercise)?,
    run(&solved.source, exercise)?,
    "solver changed runtime behavior for\n{sample}"
  );
  Ok((plain_exact, solved_exact))
}

fn check_fixtures(
  name: &str,
  fixtures: Fixtures,
  exercise: &str,
  run: FixtureRunner,
) -> Result<BytecodeTotals> {
  let mut counts = BytecodeTotals {
    fixtures: fixtures.len(),
    ..BytecodeTotals::default()
  };
  for (sample, checks) in fixtures {
    check_with_runner(&sample, exercise, &[], run).with_context(|| sample.clone())?;
    let (plain, solved) =
      check_bytecode(&sample, exercise, &checks, run).with_context(|| sample.clone())?;
    counts.plain += usize::from(plain);
    counts.solved += usize::from(solved);
  }
  println!(
    "{name} checked {} fixtures with {} exact at -O0 and {} exact with --solve.",
    counts.fixtures, counts.plain, counts.solved
  );
  Ok(counts)
}

fn check_repeated_patterns() -> Result<BytecodeTotals> {
  let mut known: BTreeSet<_> = REPEATED_DIFFERENCES
    .lines()
    .filter(|line| !line.is_empty() && !line.starts_with('#'))
    .collect();
  let mut total = BytecodeTotals::default();
  for family in repeated::families() {
    let mut fixtures = Fixtures::new();
    for (name, sample) in family.cases {
      let checks = FixtureChecks {
        known_solved_difference: known.remove(name.as_str()),
        ..FixtureChecks::default()
      };
      ensure!(
        fixtures.insert(sample, checks).is_none(),
        "duplicate fixture in {}",
        family.name
      );
    }
    total.add(check_fixtures(
      family.name,
      fixtures,
      REPEATED_EXERCISE,
      run,
    )?);
  }
  ensure!(
    known.is_empty(),
    "unknown repeated pattern fixtures {known:?}"
  );
  Ok(total)
}

fn assignment_sample(assignment: &str, lower_write: &str, continuation: &str) -> String {
  format!(
    r#"
      function Probe(make, read, input, notify, active, ...)
        local out = make()
        local key, slot = 1, 4
        {assignment}
        {lower_write}
        {continuation}
      end
    "#,
  )
}

fn assignment_fixtures() -> Fixtures {
  let mut fixtures = Fixtures::new();
  for targets in [
    "out[key], key",
    "out.first, out",
    "out.first, slot",
    "slot, out.first",
    "out[key], out[key]",
  ] {
    for rhs in [
      "read(input)",
      "input.first",
      "input.first, ...",
      "input.first, input.preferred or input.fallback",
      "input.first, input.preferred and input.fallback",
      "read(input), input.fallback",
    ] {
      for (lower_write, continuation) in [
        ("", TAIL_CALL),
        ("slot = input.replacement", EARLY_RETURN),
        ("if active then slot = input.replacement end", GUARDED_CALL),
        ("slot = input.replacement", CAPTURE_ASSIGNMENT),
      ] {
        let assignment = format!("{targets} = {rhs}");
        let sample = assignment_sample(&assignment, lower_write, continuation);
        // These known differences involve a vararg window crossing a
        // lower write, or repeated targets receiving padded or vararg results.
        let vararg_window = matches!(
          targets,
          "out[key], key" | "out.first, out" | "out.first, slot"
        ) && rhs == "input.first, ..."
          && matches!(
            continuation,
            EARLY_RETURN | GUARDED_CALL | CAPTURE_ASSIGNMENT
          );
        let repeated_target = targets == "out[key], out[key]"
          && matches!(rhs, "input.first" | "input.first, ...")
          && matches!(continuation, EARLY_RETURN | CAPTURE_ASSIGNMENT);
        fixtures.insert(
          sample,
          FixtureChecks {
            known_solved_difference: vararg_window || repeated_target,
            ..FixtureChecks::default()
          },
        );
      }
    }
  }

  // These outputs are explicit locals that must survive their stores.
  let assignment = r#"
    local first, second = read(input)
    out.second = second
    out.first = first
  "#;
  for continuation in [
    "return notify(out, first, second)",
    "return function() return notify(out, first, second) end",
  ] {
    let sample = assignment_sample(assignment, "slot = input.replacement", continuation);
    fixtures.insert(sample, FixtureChecks::default());
  }

  // Include the previously pinned solver layouts in the same fixture set.
  for (rhs, lower_write, continuation) in [
    ("read(input)", "slot = input.replacement", EARLY_RETURN),
    (
      "input.first",
      "slot = input.replacement",
      "notify(out, slot, key)\nreturn out",
    ),
    (
      "input.first, input.preferred and input.fallback",
      "if active then slot = input.replacement end",
      GUARDED_CALL,
    ),
  ] {
    let sample = assignment_sample(&format!("out[key], key = {rhs}"), lower_write, continuation);
    fixtures.insert(sample, FixtureChecks::default());
  }
  for rhs in [
    "read(input), input.fallback",
    "input.first, input.preferred or input.fallback",
  ] {
    for continuation in [
      EARLY_RETURN,
      GUARDED_CALL,
      "out.third, key = read(input)\nreturn out, key",
    ] {
      let sample = assignment_sample(
        &format!("out.first, slot = {rhs}"),
        "slot = input.replacement",
        continuation,
      );
      fixtures.insert(sample, FixtureChecks::default());
    }
  }
  fixtures
}

fn branch_sample(declaration: &str, guard: &str, guarded: &str, continuation: &str) -> String {
  format!(
    r#"
      function Probe(state, delta, time, active, emit)
        if active then
          local goal = state.start + delta
          {declaration}
          if {guard} then
            state.speed, state.value = delta / (time * 0.125), state.value + 1
            if goal > 0 then
              {guarded}
            end
            emit(state.value)
          end
          {continuation}
        else
          emit(active)
        end
        return state.value
      end
    "#,
  )
}

fn branch_fixtures() -> Fixtures {
  let mut fixtures = Fixtures::new();
  for declaration in ["local spare = 0", "local spare", "local spare = state.seed"] {
    for guard in ["delta and time", "time and state.ready"] {
      for guarded in [
        "spare = delta\nemit(spare)",
        "state.mark = delta\nspare = state.value\nemit(spare)",
        "spare = delta\nreturn emit(spare)",
        CAPTURE_BRANCH,
      ] {
        for continuation in ["", "return state.value, spare"] {
          let sample = branch_sample(declaration, guard, guarded, continuation);
          let forwarded_guard = declaration == "local spare = 0"
            && guard == "delta and time"
            && continuation.is_empty()
            && matches!(
              guarded,
              "spare = delta\nemit(spare)" | "spare = delta\nreturn emit(spare)"
            );
          let closure_exit = declaration == "local spare = 0"
            && guarded == CAPTURE_BRANCH
            && continuation.is_empty();
          fixtures.insert(
            sample,
            FixtureChecks {
              require_plain_exact: forwarded_guard,
              known_solved_difference: closure_exit,
            },
          );
        }
      }
    }
  }
  fixtures
}

#[test]
fn generated_operand_frames_check_runtime_and_bytecode() -> Result<()> {
  let mut totals = check_fixtures(
    "Assignment operand windows",
    assignment_fixtures(),
    ASSIGNMENT_EXERCISE,
    run,
  )?;
  totals.add(check_fixtures(
    "Branch operand frames",
    branch_fixtures(),
    BRANCH_EXERCISE,
    run,
  )?);
  totals.add(check_fixtures(
    "Operand frame replay",
    replay::fixtures()?,
    replay::EXERCISE,
    replay::run,
  )?);
  totals.add(check_repeated_patterns()?);
  println!(
    "Combined fixture suite checked {} fixtures with {} exact at -O0 and {} exact with --solve.",
    totals.fixtures, totals.plain, totals.solved
  );
  Ok(())
}

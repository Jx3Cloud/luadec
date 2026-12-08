use super::{FixtureChecks, Fixtures};
use anyhow::{bail, ensure, Context, Result};
use mlua::Lua;

pub(super) const EXERCISE: &str = include_str!("../corpus/fixtures/operand_frames_replay.lua");
const MANIFEST: &str = include_str!("../corpus/fixtures/operand_frames_replay.txt");
const PROLOGUE: &str = "return function(make, read, input, notify, active, ...)\nlocal out = make()\nlocal key, slot = 1, 4";

const TARGETS: &[(&str, &str)] = &[
  ("fields", "out.first, out.second"),
  ("saved-key", "out[key], key"),
  ("local-field", "slot, out.second"),
  ("field-local", "out.first, slot"),
  ("repeated-key", "out[key], out[key]"),
];

const VALUES: &[(&str, &str)] = &[
  ("call", "read(input)"),
  ("or", "input.first, input.preferred or input.fallback"),
  ("scalar", "input.first"),
  ("nonfinal-call", "read(input), input.fallback"),
  ("vararg", "input.first, ..."),
  ("and", "input.first, input.preferred and input.fallback"),
];

const CONTINUATIONS: &[(&str, &str)] = &[
  ("return", "return out, slot, key"),
  ("tail-call", "return notify(out, slot, key)"),
  ("call", "notify(out, slot, key)\nreturn out"),
  ("method", "return input:follow(out, slot, key)"),
  (
    "closure",
    "local copy = function() return out, slot, key end\nreturn copy()",
  ),
  (
    "loop",
    "for index = 1, 2 do slot = (slot or 0) + index end\nreturn out, slot",
  ),
  (
    "guard",
    "if active then notify(out, slot, key) end\nreturn out, slot, key",
  ),
  (
    "compound-guard",
    "if active and key then notify(out, slot, key) end\nreturn out, slot, key",
  ),
  (
    "next-assignment",
    "out.third, key = read(input)\nreturn out, key",
  ),
  (
    "arithmetic",
    "local n = (key or 0) + (out.first or 0)\nreturn out, n",
  ),
  (
    "early-return",
    "if not active then return out, slot end\nreturn notify(out, slot, key)",
  ),
];

const PREPARATIONS: &[(&str, &str)] = &[
  ("none", ""),
  ("guarded-slot", "if active then slot = input.replacement end"),
  ("slot", "slot = input.replacement"),
  ("key", "key = input.replacement"),
  ("either", "if active then key = input.replacement else slot = input.replacement end"),
  ("both", "slot = input.replacement\nkey = input.replacement"),
  ("elseif", "if active then slot = input.replacement elseif input.preferred then key = input.replacement end"),
];

fn fragment<'a>(parts: &[(&str, &'a str)], name: &str) -> Result<&'a str> {
  parts
    .iter()
    .find_map(|&(key, source)| (key == name).then_some(source))
    .with_context(|| format!("unknown replay fragment {name}"))
}

pub(super) fn fixtures() -> Result<Fixtures> {
  let mut fixtures = Fixtures::new();
  for row in MANIFEST.lines().filter(|line| !line.starts_with('#')) {
    let fields: Vec<_> = row.split('|').collect();
    let [target, rhs, continuation, exact, different] = fields.as_slice() else {
      bail!("invalid operand replay row {row}");
    };
    let target = fragment(TARGETS, target)?;
    let rhs = fragment(VALUES, rhs)?;
    let continuation = fragment(CONTINUATIONS, continuation)?;
    for (preparations, known_solved_difference) in [(*exact, false), (*different, true)] {
      for preparation in preparations.split(',').filter(|name| !name.is_empty()) {
        let preparation = fragment(PREPARATIONS, preparation)?;
        let source = format!("{PROLOGUE}\n{target} = {rhs}\n{preparation}\n{continuation}\nend");
        let checks = FixtureChecks {
          known_solved_difference,
          ..FixtureChecks::default()
        };
        ensure!(
          fixtures.insert(source, checks).is_none(),
          "duplicate operand replay case {row}"
        );
      }
    }
  }
  // The controls keep explicit result locals live across their stores.
  for &(_, rhs) in VALUES {
    for &(_, continuation) in CONTINUATIONS {
      let source = format!("{PROLOGUE}\nlocal first, second = {rhs}\nout.second = second\nout.first = first\nif active then notify(out, first, second) end\n{continuation}\nend");
      fixtures.insert(source, FixtureChecks::default());
    }
  }
  ensure!(
    fixtures.len() == 860,
    "expected 860 distinct operand replay fixtures"
  );
  Ok(fixtures)
}

pub(super) fn run(source: &[u8], exercise: &str) -> Result<String> {
  let lua = Lua::new();
  let probe: mlua::Function = lua.load(source).eval()?;
  lua.globals().set("Probe", probe)?;
  Ok(lua.load(exercise).eval()?)
}

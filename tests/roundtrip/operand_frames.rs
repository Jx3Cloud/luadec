use super::{check, check_executable_roundtrip, check_solved_roundtrip};
use anyhow::{Context, Result};

const ASSIGNMENT_EXERCISE: &str = include_str!("../fixtures/assignment_operand_windows.lua");
const BRANCH_EXERCISE: &str = include_str!("../fixtures/branch_operand_frames.lua");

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

#[test]
fn generated_assignment_operand_windows_preserve_effects_across_continuations() -> Result<()> {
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
        ("", "return notify(out, slot, key)"),
        (
          "slot = input.replacement",
          "if not active then return out, slot end\nreturn notify(out, slot, key)",
        ),
        (
          "if active then slot = input.replacement end",
          "if active and key then notify(out, slot, key) end\nreturn out, slot, key",
        ),
        (
          "slot = input.replacement",
          "return function() return notify(out, slot, key) end",
        ),
      ] {
        let assignment = format!("{targets} = {rhs}");
        let sample = assignment_sample(&assignment, lower_write, continuation);
        check(&sample, ASSIGNMENT_EXERCISE, &[]).with_context(|| sample.clone())?;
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
    check(&sample, ASSIGNMENT_EXERCISE, &[]).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn generated_assignment_operand_windows_recompile_through_the_solver() -> Result<()> {
  let early_return = "if not active then return out, slot end\nreturn notify(out, slot, key)";
  let guarded_call = "if active and key then notify(out, slot, key) end\nreturn out, slot, key";
  for (rhs, lower_write, continuation) in [
    ("read(input)", "slot = input.replacement", early_return),
    (
      "input.first",
      "slot = input.replacement",
      "notify(out, slot, key)\nreturn out",
    ),
    (
      "input.first, input.preferred and input.fallback",
      "if active then slot = input.replacement end",
      guarded_call,
    ),
  ] {
    let sample = assignment_sample(&format!("out[key], key = {rhs}"), lower_write, continuation);
    check_solved_roundtrip(&sample, ASSIGNMENT_EXERCISE).with_context(|| sample.clone())?;
  }
  for rhs in [
    "read(input), input.fallback",
    "input.first, input.preferred or input.fallback",
  ] {
    for continuation in [
      early_return,
      guarded_call,
      "out.third, key = read(input)\nreturn out, key",
    ] {
      let sample = assignment_sample(
        &format!("out.first, slot = {rhs}"),
        "slot = input.replacement",
        continuation,
      );
      check_solved_roundtrip(&sample, ASSIGNMENT_EXERCISE).with_context(|| sample.clone())?;
    }
  }
  Ok(())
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

#[test]
fn generated_branch_operand_frames_preserve_exits_and_reservations() -> Result<()> {
  for declaration in ["local spare = 0", "local spare", "local spare = state.seed"] {
    for guard in ["delta and time", "time and state.ready"] {
      for guarded in [
        "spare = delta\nemit(spare)",
        "state.mark = delta\nspare = state.value\nemit(spare)",
        "spare = delta\nreturn emit(spare)",
        "spare = delta\nreturn function() return emit(spare) end",
      ] {
        for continuation in ["", "return state.value, spare"] {
          let sample = branch_sample(declaration, guard, guarded, continuation);
          check(&sample, BRANCH_EXERCISE, &[]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn generated_branch_operand_frames_preserve_forwarded_guard_layout() -> Result<()> {
  for guarded in [
    "spare = delta\nemit(spare)",
    "spare = delta\nreturn emit(spare)",
  ] {
    let sample = branch_sample("local spare = 0", "delta and time", guarded, "");
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, BRANCH_EXERCISE, &[]).with_context(|| sample.clone())?;
  }
  Ok(())
}

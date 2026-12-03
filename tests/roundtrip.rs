use anyhow::{Context, Result};
use mlua::Lua;
use luadec::func::{Chunk, Function, Layout};
use luadec::source::reconstruct;

fn strip_debug(f: &mut Function) {
  f.source.clear();
  f.locals.clear();
  f.upvalues.clear();
  f.lines.clear();
  f.children.iter_mut().for_each(strip_debug);
}

fn run(source: &[u8], exercise: &str) -> Result<String> {
  let lua = Lua::new();
  lua.load(source).exec()?;
  Ok(lua.load(exercise).eval()?)
}

// Compile the sample with the bundled Lua 5.1 compiler. Exercise original
// bytecode and reconstructed source in separate VMs so globals cannot leak.
fn check(sample: &str, exercise: &str, readable: &[&str]) -> Result<()> {
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(false);
  let expected = run(&original, exercise)?;
  let mut chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  for strip in [false, true] {
    if strip {
      strip_debug(&mut chunk.main);
    }
    for layout in [chunk.layout, foreign] {
      let mut bytes = Vec::new();
      reconstruct(&Chunk::decode(&chunk.encode(layout)?)?, &mut bytes)?;
      let source = String::from_utf8(bytes)?;
      assert_eq!(
        run(source.as_bytes(), exercise).with_context(|| source.clone())?,
        expected,
        "{source}"
      );
      assert!(!source.contains("local code ="), "{source}");
      for needle in readable {
        assert!(source.contains(needle), "missing {needle} in {source}");
      }
    }
  }
  Ok(())
}

#[test]
fn nested_branches_share_a_join_and_skip_dead_code() -> Result<()> {
  check(
    include_str!("fixtures/shared_join.lua"),
    r#"
      local log = {}
      local function record(event) log[#log + 1] = event end
      apply(nil, record)
      for _, active in ipairs({false, true}) do
        for _, present in ipairs({false, true}) do
          apply({active=active, has_effect=function() record("test") return present end}, record)
        end
      end
      local used, handled = on_use(record)
      for _, restricted in ipairs({false, true}) do
        for id = 1, 3 do
          local option = setmetatable({}, {__index=function() record("lookup") return id end})
          assert(rule(option, restricted, record))
        end
      end
      return table.concat(log, ",") .. "/" .. tostring(used) .. "/" .. tostring(handled)
    "#,
    &[
      ".active then",
      ".has_effect()",
      " or ",
      "return false, true",
    ],
  )
}

#[test]
fn short_circuit_guards_keep_each_call_lazy() -> Result<()> {
  check(
    include_str!("fixtures/guards.lua"),
    r#"
    local results = {}
    for _, a in ipairs({false, true, "skip"}) do
      for _, b in ipairs({false, 0}) do
        for _, c in ipairs({false, ""}) do
          local trace = {}
          local function probe(name, value)
            trace[#trace + 1] = name
            if name == "again" then return a end
            return value
          end
          results[#results + 1] = classify(a,b,c,probe) .. "/" .. table.concat(trace,",")
        end
      end
    end
    return table.concat(results,";")
  "#,
    &[" or ", " and ", "elseif "],
  )
}

#[test]
fn breaks_exit_their_own_loops_with_live_values() -> Result<()> {
  check(
    include_str!("fixtures/break.lua"),
    r#"
    local results = {}
    for stop=0,6 do
      local total, i = scan({{1,2,3},{3,4},{2,5},{}}, stop)
      results[#results+1] = total .. "/" .. i
    end
    return table.concat(results,";")
  "#,
    &["break", " in ipairs(", "while "],
  )
}

#[test]
fn mixed_guards_preserve_truthiness_and_side_effect_order() -> Result<()> {
  let exercise = r#"
    local output = {}
    for mask=0,15 do
      local trace = {}
      local function probe(index)
        trace[#trace + 1] = index
        if math.floor(mask / 2^(index-1)) % 2 == 1 then return 0 end
        return nil
      end
      local value = choose(probe)
      output[#output + 1] = tostring(value) .. '/' .. table.concat(trace)
    end
    return table.concat(output, ',')
  "#;
  // The leaves are calls, so eager evaluation or evaluating a leaf twice
  // remains observable even when the branch result happens to be correct.
  for left in ["and", "or"] {
    for mid in ["and", "or"] {
      for right in ["and", "or"] {
        let tests = [
          format!("p(1) {left} (p(2) {mid} (p(3) {right} p(4)))"),
          format!("(p(1) {left} p(2)) {mid} (p(3) {right} p(4))"),
          format!("not (p(1) {left} (p(2) {mid} p(3))) {right} not p(4)"),
        ];
        for cond in tests {
          for body in [
            format!("if {cond} then return 7 else return 3 end"),
            format!("return {cond}"),
            format!("return not ({cond})"),
          ] {
            let sample = format!("function choose(p) {body} end");
            let original = Lua::new().load(&sample).into_function()?.dump(false);
            let mut bytes = Vec::new();
            reconstruct(&Chunk::decode(&original)?, &mut bytes)?;
            assert_eq!(
              run(&bytes, exercise)?,
              run(&original, exercise)?,
              "{sample}\n{}",
              String::from_utf8_lossy(&bytes)
            );
          }
        }
      }
    }
  }
  Ok(())
}

#[test]
fn a_condition_can_write_a_register_used_after_the_join() -> Result<()> {
  let vm = Lua::new();
  let original = vm
    .load("function choose(a,b) if a or b() then mark() end return b end")
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&original)?;
  let code = &mut chunk.main.children[0].code;
  // Reuse parameter b for the call result. The short-circuit edge returns
  // the original function, while the other edge returns the new b.
  for (pc, opcode) in [(2, 0), (3, 28), (4, 26)] {
    assert_eq!(code[pc] & 63, opcode);
    assert_eq!((code[pc] >> 6) & 255, 2);
    code[pc] = (code[pc] & !(255 << 6)) | (1 << 6);
  }
  let exercise = r#"
    local calls = 0
    function mark() calls = calls+1 end
    local function yes() return 7 end
    local function no() return false end
    return type(choose(true,yes)) .. '/' .. choose(false,yes) .. '/' .. tostring(choose(false,no)) .. '/' .. calls
  "#;
  let binary = chunk.encode(chunk.layout)?;
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert_eq!(run(&binary, exercise)?, "function/7/false/2");
  assert_eq!(run(&source, exercise)?, run(&binary, exercise)?);
  Ok(())
}

#[test]
fn localized_labels_keep_their_bytes_and_use_chunk_wide_encoding_hints() -> Result<()> {
  check(
    include_str!("fixtures/labels.lua"),
    r#"
      local bytes = {}
      for _, label in ipairs({labels()}) do
        for i=1,#label do bytes[#bytes+1] = label:byte(i) end
      end
      return table.concat(bytes,",")
    "#,
    &["一", "十", "中文"],
  )?;
  let sample = r#"function labels() return 'һ', 'UTF-8 中文 "quotes" \\ path' end"#;
  check(
    sample,
    "return table.concat({labels()},'|')",
    &["һ", r#"UTF-8 中文 \"quotes\" \\ path"#],
  )?;
  Ok(())
}

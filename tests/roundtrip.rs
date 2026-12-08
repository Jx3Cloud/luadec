use anyhow::{Context, Result};
use luadec::func::{Chunk, Constant, Function, Layout};
use luadec::source::{
  reconstruct, reconstruct_with_optimization, solve_roundtrip, OptimizationLevel,
};
use mlua::Lua;

#[path = "roundtrip/operand_frames.rs"]
mod operand_frames;

fn abc(op: u32, a: u32, b: u32, c: u32) -> u32 {
  op | (a << 6) | (b << 23) | (c << 14)
}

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

fn compare_executable(before: &Function, after: &Function, source: &str) {
  assert_eq!(before.signature, after.signature, "{source}");
  assert_eq!(before.code, after.code, "{source}");
  assert!(before.constants == after.constants, "{source}");
  assert_eq!(before.children.len(), after.children.len(), "{source}");
  for (left, right) in before.children.iter().zip(&after.children) {
    compare_executable(left, right, source);
  }
}

fn check_executable_roundtrip(sample: &str) -> Result<()> {
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  compare_executable(
    &original.main,
    &rebuilt.main,
    &String::from_utf8_lossy(&recovered),
  );
  Ok(())
}

fn check_solved_roundtrip(sample: &str, exercise: &str) -> Result<()> {
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  assert!(result.solved, "{source}");
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

// Compile the sample with the bundled Lua 5.1 compiler. Exercise original
// bytecode and reconstructed source in separate VMs so globals cannot leak.
fn check(sample: &str, exercise: &str, readable: &[&str]) -> Result<()> {
  check_with_runner(sample, exercise, readable, run)
}

fn check_with_runner(
  sample: &str,
  exercise: &str,
  readable: &[&str],
  run: fn(&[u8], &str) -> Result<String>,
) -> Result<()> {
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
      let chunk = Chunk::decode(&chunk.encode(layout)?)?;
      let mut bytes = Vec::new();
      reconstruct(&chunk, &mut bytes)?;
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

      let mut optimized = Vec::new();
      reconstruct_with_optimization(&chunk, &mut optimized, OptimizationLevel::Readable)?;
      let source = String::from_utf8(optimized)?;
      assert_eq!(
        run(source.as_bytes(), exercise).with_context(|| source.clone())?,
        expected,
        "{source}"
      );
    }
  }
  Ok(())
}

#[test]
fn distinguishes_shared_entry_locals_from_branch_private_bindings() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(label, value) trace[#trace + 1] = label .. ":" .. tostring(value) end
    function SetVisible(value) record("visible", value) end
    local widgets = {}
    function widgets:Lookup(key)
      record("lookup", key)
      return {Checked = function()
        record("checked", key)
        return key ~= "fullscreen"
      end}
    end
    for _, choice in ipairs({{}, {selected = false}, {selected = true}}) do
      for _, state in ipairs({{}, {visible = false}, {visible = true}}) do
        local options = setmetatable({}, {
          __index = function(_, key) record("read", key); return state[key] end,
          __newindex = function(_, key, value) record("write " .. key, value) end,
        })
        Save(options, widgets, choice.selected)
      end
    end
    return table.concat(trace, ",")
  "#;
  for (entry, local_binding) in [("local flag", ""), ("", "local ")] {
    for (prefix, guard) in [
      ("", "selected"),
      ("options.marker = true", "selected"),
      ("", "selected ~= nil"),
    ] {
      let sample = format!(
        r#"
          function Save(options, widgets, selected)
            {entry}
            {prefix}
            if {guard} then
              {local_binding}flag = options.visible
            else
              options.fullscreen = widgets:Lookup("fullscreen"):Checked()
              {local_binding}flag = widgets:Lookup("visible"):Checked()
            end
            {local_binding}flag = options.visible ~= nil and selected and options.visible
              or widgets:Lookup("visible"):Checked()
            SetVisible(flag)
          end
        "#
      );
      check(&sample, exercise, &[])?;
      check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    }
  }
  Ok(())
}

#[test]
fn keeps_a_computed_local_when_a_field_store_and_call_share_its_scope() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(label, value) trace[#trace + 1] = label .. ":" .. tostring(value) end
    Engine = {Apply = function(options) record("apply", options.angle) end}
    for _, degrees in ipairs({false, 0, 12, 37, 92}) do
      local config = setmetatable({minAngle = 0.2}, {
        __newindex = function(t, key, value)
          record("write " .. key, value)
          rawset(t, key, value)
        end,
      })
      Update(config, degrees)
    end
    return table.concat(trace, ",")
  "#;
  for store in [
    "local angle = degrees * math.pi / 180\nconfig.angle = angle",
    "config.angle = degrees * math.pi / 180",
  ] {
    let sample = format!(
      r#"
        function Update(config, degrees)
          if degrees and degrees ~= 0 then
            if degrees < 30 then
              degrees = degrees + config.minAngle * 180 / math.pi
            end
            degrees = math.max(degrees, 30)
            degrees = math.min(degrees, 60)
            {store}
            Engine.Apply(config)
          end
        end
      "#
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn retains_field_store_operands_until_the_next_allocation() -> Result<()> {
  let exercise = r#"
    local events = {}
    local function record(event)
      events[#events + 1] = event
    end
    local child = setmetatable({}, {
      __newindex = function(_, key, value) record(key .. ':' .. tostring(value)) end,
    })
    local out = setmetatable({
      entry = function() record("entry") return child end,
    }, {
      __newindex = function(_, key, value)
        if key == "options" then value = value.first end
        record(key .. ':' .. tostring(value))
      end,
    })
    Publish(out, { false, "second", "third" }, function(receiver)
      assert(receiver == out)
      record("notify")
    end)
    assert(table.concat(events, ",") == "count:3,notify,options:false,notify,entry,name:third,notify")
    return table.concat(events, ",")
  "#;
  for [count, options, name] in [
    [
      "local count = #items\nout.count = count",
      "local options = { first = items[1], second = items[2] }\nout.options = options",
      "local entry = out:entry()\nentry.name = items[3]",
    ],
    [
      "out.count = #items",
      "out.options = { first = items[1], second = items[2] }",
      "out:entry().name = items[3]",
    ],
  ] {
    let sample = format!(
      "function Publish(out, items, notify)\n{count}\nnotify(out)\n{options}\nnotify(out)\n{name}\nnotify(out)\nend"
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn recovers_an_entry_local_reserved_before_a_guard() -> Result<()> {
  let sample = r#"
    function Apply(panel, key, field, value)
      local element
      if not panel or not panel.Lookup then return end
      if type(key) == "string" then
        element = panel:Lookup(key)
        if not element and panel:GetKind() == "Windows" then
          element = panel:Lookup("", key)
        end
      else
        element = key
      end
      if element and element.SetVisible then
        element[field] = value
        local visible = IsVisible(element)
        element:SetVisible(visible)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local panel, direct, fallback = {}, {}, {}
    function panel:Lookup(key, child)
      trace[#trace + 1] = "lookup:" .. key .. ":" .. tostring(child)
      if key == "hit" then return direct end
      if key == "" and child == "fallback" then return fallback end
    end
    function panel:GetKind() return "Windows" end
    function IsVisible(element) return element.enabled end
    local function show(self, value)
      trace[#trace + 1] = (self == direct and "direct:" or "fallback:") .. tostring(value)
    end
    direct.SetVisible, fallback.SetVisible = show, show
    Apply(nil, "absent", "enabled", true)
    Apply({}, "absent", "enabled", true)
    Apply(panel, "hit", "enabled", true)
    Apply(panel, "fallback", "enabled", false)
    Apply(panel, "absent", "enabled", true)
    Apply(panel, fallback, "enabled", true)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_iterator_locals_updated_by_a_guard_and_read_by_callbacks() -> Result<()> {
  let sample = r#"
    function Build(output, input)
      for _, item in ipairs(input) do
        local icon, frame
        local name = item.name
        local rank = 0
        local order = 1
        if item.type and item.type > 0 then
          local peer = Types:Search(item.type)
          if peer and peer.frame and peer.frame >= 0 then
            icon = "icon"
            frame = peer.frame
          end
        end
        local point = item.point
        local entry = {
          name = name, rank = rank, icon = icon, frame = frame, order = order,
          fn = function() return item.name, point, icon, frame end
        }
        table.insert(output, entry)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    Types = { Search = function(_, id)
      trace[#trace + 1] = "search:" .. id
      if id < 3 then return { frame = 1 - id } end
    end }
    local input = {
      { name = "first", point = 10, type = 1 },
      { name = "second", point = 20, type = 2 },
      { name = "third", point = 30 },
      { name = "fourth", point = 40, type = 3 }
    }
    local output = {}
    Build(output, input)
    input[1].name = "updated"
    for i = #output, 1, -1 do
      local entry = output[i]
      local name, point, icon, frame = entry.fn()
      trace[#trace + 1] = table.concat({
        entry.name, entry.rank, entry.order, name, point, tostring(icon), tostring(frame)
      }, ":")
    end
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn folds_one_use_callee_aliases_at_readable_optimization() -> Result<()> {
  let sample = r#"
    function Immediate(argument)
      local callable = Invoke
      return callable(argument())
    end

    function ImmediateField(object, argument)
      local callable = object.run
      return callable(argument())
    end

    function LeftEffect(object, effect)
      local callable = object.run
      return effect(), callable()
    end

    function Snapshot(object, change)
      local callable = object.run
      change()
      return callable()
    end

    function Optional(object, enabled)
      local callable = object.run
      return enabled and callable()
    end

    function Repeated(object)
      local callable = object.run
      return callable(1), callable(2)
    end

    function Captured(object)
      local callable = object.run
      return function(...) return callable(...) end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = value end
    local function argument()
      note("argument")
      Invoke = error
      return "first", "second"
    end
    local original = setmetatable({}, { __call = function(_, first, second)
      note("invoke:" .. first .. ":" .. second)
      return 1, 2
    end })
    Invoke = original
    local first, second = Immediate(argument)
    assert(first == 1 and second == 2)
    local object = setmetatable({}, { __index = function(_, key)
      note("lookup:" .. key)
      return function(value)
        note("old:" .. tostring(value))
        return 3, 4
      end
    end })
    assert(ImmediateField(object, function()
      note("field argument")
      return 0
    end) == 3)
    assert(Optional(object, false) == false)
    local a, b, c = Repeated(object)
    assert(a == 3 and b == 3 and c == 4)
    local later = Captured(object)
    local before = Snapshot(object, function()
      note("replace")
      object.run = error
    end)
    assert(before == 3 and later(5) == 3)
    object.run = nil
    local earlier, after = LeftEffect(object, function()
      note("left return operand")
      object.run = error
      return 0
    end)
    assert(earlier == 0 and after == 3)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)?;

  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let mut exact = Vec::new();
  reconstruct(&chunk, &mut exact)?;
  let exact = String::from_utf8(exact)?;
  assert!(exact.contains("local invoke = Invoke"), "{exact}");
  let mut readable = Vec::new();
  reconstruct_with_optimization(&chunk, &mut readable, OptimizationLevel::Readable)?;
  let readable = String::from_utf8(readable)?;
  assert!(readable.contains("return Invoke("), "{readable}");
  assert!(readable.contains("return arg1.run(arg2())"), "{readable}");
  assert!(!readable.contains("local invoke = Invoke"), "{readable}");
  Ok(())
}

#[test]
fn keeps_a_constructor_write_to_an_enclosing_local_below_guard_operands() -> Result<()> {
  let sample = r#"
    function Display(object)
      local item = GetItem(object)
      local image
      if item.path and item.frame then
        image = { path = item.path, frame = item.frame }
      end
      if Panel.enabled and Panel.current == item then
        Notify(item)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = value end
    local item = setmetatable({}, { __index = function(_, key)
      note("read-" .. key)
      if key == "path" then return "icon" end
      if key == "frame" then return 2 end
    end })
    function GetItem(object)
      note("get")
      return object
    end
    function Notify(object)
      assert(object == item)
      note("notify")
    end
    Panel = setmetatable({ current = item }, { __index = function()
      note("check-panel")
      return true
    end })
    Display(item)
    Display({})
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn ends_a_literal_scope_before_a_named_closure_reuses_its_slots() -> Result<()> {
  let sample = r#"
    do
      local root = "panel"
      local path = "section"
      Register(root, path .. "/first", { path, "list" })
      Register(root, path .. "/second", { path, "list" })
    end

    function Global()
      return 1
    end

    local function first(item)
      return item.a
    end
    local function second(item)
      return item.b
    end
    Save(first, second)
  "#;
  let exercise = r#"
    return table.concat(trace, ",") .. ":" .. Global()
  "#;
  let initialized = format!(
    r#"
    trace = {{}}
    function Register(root, path, parts)
      trace[#trace + 1] = root .. ":" .. path .. ":" .. table.concat(parts, "/")
    end
    function Save(first, second)
      local item = {{ a = "a", b = "b" }}
      trace[#trace + 1] = first(item) .. second(item)
    end
    {sample}
  "#
  );
  check(&initialized, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_literal_locals_allocated_before_list_construction() -> Result<()> {
  let sample = r#"
    function Box(enabled)
      if enabled then
        local x, y = GetPosition()
        local width, height = 40, 40
        local box = { x, y, width, height }
        Show(box)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    function GetPosition()
      trace[#trace + 1] = "position"
      return 8, 12, "unused"
    end
    function Show(box)
      assert(#box == 4)
      trace[#trace + 1] = table.concat(box, ",")
    end
    Box(false)
    Box(true)
    return table.concat(trace, ":")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_nil_padding_of_a_short_circuit_result() -> Result<()> {
  let sample = r#"
    function Show(object, view)
      local x, y, z
      if view then
        x, y, z = object and object.GetPosition()
      end
      Notify(object, x, y, z)
    end
  "#;
  let exercise = r##"
    local trace = {}
    local object = {
      GetPosition = function()
        trace[#trace + 1] = "call"
        return 4, 5, 6
      end
    }
    function Notify(object, ...)
      assert(select("#", ...) == 3)
      local x, y, z = ...
      trace[#trace + 1] = tostring(x) .. "," .. tostring(y) .. "," .. tostring(z)
    end
    Show(object, false)
    Show(object, true)
    Show(false, true)
    Show(nil, true)
    return table.concat(trace, ":")
  "##;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_call_result_reserved_below_later_arithmetic_operands() -> Result<()> {
  let sample = r#"
    function Summarize(object, first, second, total)
      local value = Adjust(object, first)
      total = total + value
      first = first + Panel.count
      second = second + #Panel.items
      local delta = first - second
      object:SetText(delta .. "/" .. first)
      return total
    end
  "#;
  let exercise = r#"
    local trace = {}
    local object = {}
    function object:SetText(text) trace[#trace + 1] = text end
    function Adjust(receiver, first)
      assert(receiver == object)
      trace[#trace + 1] = "adjust:" .. first
      return first * 2, "unused"
    end
    Panel = setmetatable({}, { __index = function(_, key)
      trace[#trace + 1] = key
      if key == "count" then return 3 end
      return { "entry" }
    end })
    trace[#trace + 1] = tostring(Summarize(object, 7, 4, 20))
    return table.concat(trace, ":")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_overwritten_upvalue_initializer_before_a_computed_guard() -> Result<()> {
  let sample = r#"
    function MakeChooser(last, first, second)
      return function(record)
        local value = last
        if record.first then
          value = first
          Show(record)
        elseif record.second then
          Hide(record)
          value = second
        else
          Hide(record)
          value = last
        end
        return value
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Show(record) trace[#trace + 1] = "show:" .. record.id end
    function Hide(record) trace[#trace + 1] = "hide:" .. record.id end
    local choose = MakeChooser("last", "first", "second")
    assert(choose({ id = "a", first = true }) == "first")
    assert(choose({ id = "b", second = true }) == "second")
    assert(choose({ id = "c" }) == "last")
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_initializers_overwritten_before_guarded_operand_frames() -> Result<()> {
  let sample = r#"
    local unit
    function Configure(value) unit = value end
    function Dimensions(aspect, round)
      local width, height = unit, unit
      if aspect >= 1 then
        height = unit
        width = round(height * aspect)
      else
        width = unit
        height = round(width / aspect)
      end
      return width, height
    end

    function Duration(length, speed, acceleration)
      local duration = 0
      if length == 0 then return 0 end
      if acceleration == 0 and speed == 0 then return 0 end
      if acceleration == 0 then
        duration = length / speed
        return Clamp(duration, 0)
      end
      local a = 0.5 * acceleration
      local b = speed
      local c = -length
      local delta = b * b - 4 * a * c
      if delta < 0 then Record(); return 0 end
      duration = (-b + Root(delta)) * 0.5 / a
      return Clamp(duration, 0)
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Record() trace[#trace + 1] = "no solution" end
    function Root(value)
      trace[#trace + 1] = "root:" .. value
      return math.sqrt(value)
    end
    function Clamp(value, limit)
      trace[#trace + 1] = "clamp:" .. value
      return math.max(value, limit)
    end
    Configure(10)
    local width, height = Dimensions(2, function(value)
      assert(value == 20)
      Configure(30)
      return 21
    end)
    assert(width == 21 and height == 10)
    width, height = Dimensions(0.5, function(value)
      assert(value == 60)
      Configure(40)
      return 61
    end)
    assert(width == 30 and height == 61)
    assert(Duration(0, 3, 2) == 0)
    assert(Duration(12, 0, 0) == 0)
    assert(Duration(12, 3, 0) == 4)
    assert(Duration(2, 1, -2) == 0)
    assert(Duration(2, 1, 2) == 1)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_unread_nil_below_an_initializer_live_across_a_call() -> Result<()> {
  let sample = r#"
    function BuildRecorder(normal, selected, disabled)
      return function(records)
        for key, record in pairs(records) do
          local link = tonumber(record:GetLink())
          local unused
          local state = normal
          Register(key, link)
          if record[1] == 0 then
            Show(record)
          elseif record[2] == 0 then
            Hide(record)
            state = selected
          else
            Hide(record)
            state = disabled
          end
          Save(key, state)
        end
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Register(key, link) trace[#trace + 1] = key .. ":" .. link end
    function Save(key, state) trace[#trace + 1] = key .. ":" .. state end
    function Show(record) trace[#trace + 1] = "show" end
    function Hide(record) trace[#trace + 1] = "hide" end
    local record = { GetLink = function() return "123" end }
    local visit = BuildRecorder("normal", "selected", "disabled")
    record[1] = 0
    visit({ one = record })
    record[1], record[2] = 1, 0
    visit({ two = record })
    record[1], record[2] = 1, 1
    visit({ three = record })
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_overwritten_literal_inside_an_iterator() -> Result<()> {
  let sample = r#"
    function Present(entries)
      for idx, entry in ipairs(entries) do
        if entry.valid then
          local slot = View(idx)
          slot.index = idx
          local tip = ""
          slot.state = entry.state
          slot.active = entry.active
          if entry.used then
            tip = Tips.used
          elseif not entry.active then
            tip = Tips.disabled
          else
            tip = Tips.ready
          end
          slot.tip = tip
        end
      end
    end
  "#;
  let exercise = r#"
    local slots = {}
    function View(index)
      local slot = {}
      slots[index] = slot
      return slot
    end
    Tips = {used = "used", disabled = "disabled", ready = "ready"}
    Present({
      {valid = true, used = true, state = "first", active = true},
      {valid = false},
      {valid = true, state = "third", active = false},
      {valid = true, state = "fourth", active = true}
    })
    assert(slots[2] == nil and slots[3].state == "third")
    return slots[1].tip .. ":" .. slots[3].tip .. ":" .. slots[4].tip
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_closure_store_key_reserved_below_the_next_store_frame() -> Result<()> {
  let sample = r#"
    function Install(actions, register, state)
      local handlers = {}
      local rotate = actions.rotate or 5
      handlers[rotate] = function(amount) state.angle = amount end
      handlers[actions.stop] = function() return state.angle end
      register(handlers)
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function install(rotate)
      local state = {}
      local actions = setmetatable({rotate = rotate}, {__index = function(_, key)
        trace[#trace + 1] = key
        if key == "stop" then return 9 end
      end})
      Install(actions, function(handlers)
        handlers[rotate or 5](60)
        trace[#trace + 1] = tostring(handlers[9]())
      end, state)
    end
    install(7)
    install(false)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_while_branches_that_jump_back_to_the_same_test() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function note(...)
      for i = 1, select('#', ...) do
        trace[#trace + 1] = tostring(select(i, ...))
      end
    end
    local function visit(last, blocked)
      local rows = { { id = "first", ready = true, next = 2 }, last }
      local callbacks = {}
      local function allow(current)
        note("allow", current)
        return current ~= blocked
      end
      local function save(fn) callbacks[#callbacks + 1] = fn end
      note("done", Walk(1, rows, allow, note, save))
      for _, fn in ipairs(callbacks) do note("capture", fn()) end
    end
    visit({ id = "last", ready = true })
    visit({ id = "last", ready = false })
    visit({ id = "last", ready = true, stop = true })
    visit({ id = "last", ready = true }, 2)
    return table.concat(trace, ",")
  "#;
  for condition in ["current", "current and allow(current)"] {
    for capture in ["", "save(function() return row.id, current end)"] {
      for tail in [
        r#"if current == nil then note("end") end"#,
        r#"if current == nil or rows[current].stop then current = nil; note("end") end"#,
      ] {
        let sample = format!(
          "function Walk(current, rows, allow, note, save)
             while {condition} do
               local row = rows[current]
               note(row.id)
               {capture}
               if row.ready then
                 current = row.next
                 {tail}
               else
                 current = nil
               end
             end
             return current
           end"
        );
        check_executable_roundtrip(&sample)?;
        check(&sample, exercise, &["while "])?;
      }
    }
  }
  Ok(())
}

#[test]
fn nil_call_arguments_before_a_callback_do_not_reserve_branch_locals() -> Result<()> {
  let exercise = r#"
    local mobile, ready
    local trace = {}
    function Mobile() return mobile end
    function Ready() return ready end
    function ReadKey(fallback)
      if fallback then return 'alt', 'shift', 'ctrl', 'K' end
      return '', '', '', ''
    end
    function FormatKey(a, b, c, d) if d ~= '' then return a .. b .. c .. d end end
    function Write(label) trace[#trace + 1] = label end
    function Close(reason) trace[#trace + 1] = reason end
    Frame = {}
    function Show(...)
      assert(select('#', ...) == 5)
      local frame, mode, first, second, callback = ...
      assert(frame == Frame and mode == 1 and first == nil and second == nil)
      callback()
    end
    for _, flags in ipairs({{false, false}, {false, true}, {true, true}}) do
      mobile, ready = flags[1], flags[2]
      PublishLabel()
    end
    return table.concat(trace, ',')
  "#;
  for callback in ["Close('done')", "Close(reason)"] {
    let sample = format!(
      r#"
        local reason = 'done'
        function PublishLabel()
          if not Mobile() then
            local a, b, c, d = ReadKey()
            local label = FormatKey(a, b, c, d) or ""
            if label == "" then
              a, b, c, d = ReadKey(2)
              label = FormatKey(a, b, c, d) or ""
            end
            Write(label)
          end
          if Ready() then
            Show(Frame, 1, nil, nil, function() {callback} end)
          end
        end
      "#
    );
    check_executable_roundtrip(&sample)?;
    check(&sample, exercise, &["nil, nil, function()"])?;
  }
  Ok(())
}

#[test]
fn sibling_branches_reuse_a_slot_with_a_private_nil_initializer() -> Result<()> {
  let sample = r#"
    function Apply(actor, result)
      local character = actor.Select()
      local target = ChooseTarget(character)
      if result == Status.Success then
        Log(character)
        if actor.HasA() then
          local first = actor.GetA()
          local count = first.n
          for index = 1, count do
            Emit(character, index)
          end
          EmitCount(count)
        end
        if actor.HasB() then
          local second = actor.GetB()
          if second then
            local source
            source = second.id
            if source then
              Use(target, second.id)
            end
          end
        end
      end
      return result
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(...) trace[#trace + 1] = table.concat({...}, ':') end
    Status = {Success = 11}
    ChooseTarget = function(character) return character .. '!' end
    Log, Emit, EmitCount, Use = record, record, record, record
    local hasA, hasB, id
    local actor = {
      Select = function() return 'character' end,
      HasA = function() return hasA end,
      GetA = function() return {n = 2} end,
      HasB = function() return hasB end,
      GetB = function() return id and {id = id} or nil end,
    }
    for _, args in ipairs({{true, true, 6, 11}, {false, true, nil, 11}, {true, false, 6, 5}}) do
      hasA, hasB, id = args[1], args[2], args[3]
      record(Apply(actor, args[4]))
    end
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn retains_a_while_latch_after_a_threaded_break() -> Result<()> {
  let sample = r#"
    function Scan(active, limit, note)
      local i = 0
      while true do
        note(i)
        if active then return i, 'active' end
        if i == 2 then return i, 'finished' end
        i = i + 1
        if i > limit then break end
      end
      return i, 'limit'
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(i) trace[#trace + 1] = i end
    for _, args in ipairs({{true, 0}, {false, 0}, {false, 3}}) do
      local i, why = Scan(args[1], args[2], note)
      trace[#trace + 1] = i .. ':' .. why
    end
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &["while true do", "break"])
}

#[test]
fn groups_break_operands_when_the_final_test_restarts_the_loop() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = value end
    local cases = {{false, 5}, {3, nil}, {0, 5}, {3, 0}, {3, 5}}
    for row, stop in ipairs(cases) do
      local function read(key, index)
        record(key .. index)
        assert(index <= 2, "loop continued after a failed term")
        local values = index == 1 and stop or {false, 0}
        return values[key == "kind" and 1 or 2]
      end
      local function accept(id) record("accept" .. id); return id ~= 0 end
      assert(Scan(read, accept) == (row == #cases and 1 or 0))
    end
    return table.concat(trace, ",")
  "#;
  for guard in [
    "if not (kind and id and kind ~= 0 and id ~= 0) then break end",
    "if not (kind and id and kind ~= 0) then break end\nif id == 0 then break end",
    "if not (kind and id and kind ~= 0 and accept(id)) then break end",
    "if not (kind and id and kind ~= 0 and id ~= 0) then break end\nif accept(id) then index = index + 1; break end",
  ] {
    let sample = format!(
      r#"
        function Scan(read, accept)
          local index = 0
          while true do
            index = index + 1
            local kind = read("kind", index)
            local id = read("id", index)
            {guard}
          end
          return index - 1
        end
      "#
    );
    check_executable_roundtrip(&sample).with_context(|| guard)?;
    check(&sample, exercise, &["break"]).with_context(|| guard)?;
  }
  Ok(())
}

#[test]
fn retains_a_while_condition_before_a_break_that_shares_its_exit() -> Result<()> {
  let sample = r#"
    function Advance(state, item, step)
      while state.item == item and item.done < item.limit do
        if not step(item) then break end
      end
      return item.done
    end
  "#;
  let exercise = r#"
    local calls = {}
    local function step(item)
      calls[#calls + 1] = item.done
      if item.done == 2 then return false end
      item.done = item.done + 1
      return true
    end
    local item = {done = 0, limit = 4}
    assert(Advance({}, item, step) == 0 and #calls == 0)
    assert(Advance({item = item}, item, step) == 2 and #calls == 3)
    item.limit = 2
    assert(Advance({item = item}, item, step) == 2 and #calls == 3)
    return table.concat(calls, ",")
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &["while ", "break"])
}

#[test]
fn retains_else_break_after_a_nested_loop() -> Result<()> {
  let sample = r#"
    function Scan(root)
      local out = {}
      local row = 1
      while true do
        local item = root:lookup(row)
        if item then
          local count = 0
          while item do
            count = count + 1
            item = item.next
          end
          out[row] = count
        else
          break
        end
        row = row + 1
      end
      return table.concat(out, ',')
    end
  "#;
  let exercise = r#"
    local rows = {{next = {}}, {}}
    local function lookup(self, row) return rows[row] end
    return Scan({lookup = lookup}) .. ':' .. Scan({lookup = function() end})
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &["while true do", "else\n      break"])
}

#[test]
fn preserves_guard_bindings_across_allocations_on_the_continuing_edge() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = value end
    local function visit(result)
      local function probe()
        record("probe")
        return result
      end
      local receiver = setmetatable({ Probe = probe }, { __index = probe })
      Exercise("captured", probe, receiver, record)
    end
    visit(false)
    visit(nil)
    visit("truthy")
    return table.concat(trace, ",")
  "#;
  for producer in ["probe()", "receiver:Probe()", "receiver.ready"] {
    for continuation in [
      r#"local function emit() record(prefix) end; emit()"#,
      r#"local values = { prefix, "tail" }; record(values[1]); record(values[2])"#,
      r#"for index = 1, 2 do record(prefix .. index) end"#,
    ] {
      for guard in [
        format!("local ready = {producer}; if not ready then return end"),
        format!("if not {producer} then return end"),
      ] {
        let sample =
          format!("function Exercise(prefix, probe, receiver, record) {guard}; {continuation} end");
        check_executable_roundtrip(&sample)?;
        check(&sample, exercise, &[])?;
      }
    }
  }
  Ok(())
}

#[test]
fn keeps_comparison_locals_below_allocations_inside_the_branch() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = tostring(value) end
    local function watched(name, values)
      return setmetatable({}, { __index = function(_, key)
        record(name .. "." .. key)
        return values[key]
      end })
    end
    Options = watched("options", {disabled = 3})
    Entries = watched("entries", {items = watched("items", {first = 7})})
    Defaults = watched("defaults", {answer = false})
    local row = watched("row", {key = "first"})
    CurrentMode = 3
    Select(row, record)
    CurrentMode = 5
    Select(row, record)
    Choose(function() record("ready"); return nil end, record)
    Choose(function() record("ready"); return true end, record)
    local result = table.concat(trace, ",")
    assert(result == "options.disabled,options.disabled,entries.items,row.key,items.first,7,ready,nil,ready,defaults.answer,false")
    return result
  "#;
  for [mode_setup, mode, ready_setup, ready] in [
    [
      "local mode = CurrentMode",
      "mode",
      "local ready = probe()",
      "ready",
    ],
    ["", "CurrentMode", "", "probe()"],
  ] {
    let sample = format!(
      r#"
      function Select(row, record)
        {mode_setup}
        if {mode} ~= Options.disabled then
          local entry = Entries.items[row.key]
          record(entry)
        end
      end
      function Choose(probe, record)
        local value
        {ready_setup}
        if {ready} then value = Defaults.answer end
        record(value)
      end
      "#
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn preserves_assignments_to_locals_before_a_test_or_return() -> Result<()> {
  let sample = r#"
    function IsAvailable(find, key)
      local available = false
      local entry = find(key)
      if not entry then
        available = true
        return available
      end
      if entry.ready then
        available = true
      end
      return available
    end

    function IsEditable(load)
      local editable = false
      local document = load()
      if not document then
        return
      end
      editable = document.stage == "draft" or document.stage == "review"
      return editable
    end

    function Classify(read, limits, row)
      local category = 0
      local low = limits.low
      local current = row.value
      local high = limits.high
      if not current then
        return
      end
      current = read(row).value
      if current <= low then
        category = 1
      elseif low <= high then
        category = 2
      else
        category = 3
      end
      return category
    end
  "#;
  let exercise = r#"
    local entries = { empty = {}, ready = {ready = true} }
    local function find(key) return entries[key], "unused result" end
    assert(IsAvailable(find, "missing") == true)
    assert(IsAvailable(find, "empty") == false)
    assert(IsAvailable(find, "ready") == true)
    assert(select('#', IsEditable(function() end)) == 0)
    for _, stage in ipairs({"draft", "review", "closed"}) do
      local reads = 0
      local document = setmetatable({}, {__index = function(_, key)
        assert(key == "stage")
        reads = reads + 1
        return stage
      end})
      assert(IsEditable(function() return document end) == (stage ~= "closed"))
      assert(reads == (stage == "draft" and 1 or 2))
    end
    local row = { value = 5 }
    local function read(actual)
      assert(actual == row)
      return {value = 4}, "unused result"
    end
    assert(Classify(read, {low = 5, high = 10}, row) == 1)
    assert(Classify(read, {low = 3, high = 10}, row) == 2)
    assert(Classify(read, {low = 3, high = 2}, row) == 3)
    row.value = nil
    assert(select('#', Classify(read, {low = 5, high = 10}, row)) == 0)
    return "checked"
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_arithmetic_operands_together_across_a_new_capture() -> Result<()> {
  let sample = r#"
    local output = {}
    local prefix = Seed() + 1
    output.compute = Factory("make") * (Other() / Convert()) / function(input)
      return prefix, input
    end
    local metadata = { ready = true }
    local function reader()
      return output, metadata
    end
    CheckResult = reader
  "#;
  let exercise = r#"
    local output, metadata = CheckResult()
    local prefix, input = output.compute("argument")
    assert(prefix == 12 and input == "argument" and metadata.ready)
    return table.concat(trace, ",")
  "#;
  let setup = r#"
    trace = {}
    local function note(event) trace[#trace + 1] = event end
    local ops = {}
    local function operand() return setmetatable({}, ops) end
    function ops.__mul() note("multiply"); return operand() end
    function ops.__div(_, right) note("divide"); return right end
    function Seed() note("seed"); return 11 end
    function Factory(key) note(key); return operand() end
    function Other() note("other"); return operand() end
    function Convert() note("convert"); return operand() end
  "#;
  let execute = |code: &[u8]| {
    let lua = Lua::new();
    lua.load(setup).exec()?;
    lua.load(code).exec()?;
    lua.load(exercise).eval::<String>()
  };
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let expected = "seed,make,other,convert,divide,multiply,divide";
  assert_eq!(execute(&original.encode(original.layout)?)?, expected);
  for optimization in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut source = Vec::new();
    reconstruct_with_optimization(&original, &mut source, optimization)?;
    assert_eq!(execute(&source)?, expected);
    assert!(String::from_utf8_lossy(&source).contains(".compute = Factory("));
  }
  check_executable_roundtrip(sample)
}

#[test]
fn places_nil_locals_before_guarded_returns() -> Result<()> {
  let sample = r#"
    function Adjust(t, base, change, duration, first, second)
      local tail
      if t == 0 then return base end
      t = t / duration
      if t == 1 then return base + change end
      first, second, tail = Prepare(first, second, base, duration)
      return first + second + tail
    end

    function AdjustLater(t, base, change, duration, first, second)
      if t == 0 then return base end
      t = t / duration
      if t == 1 then return base + change end
      local tail
      first, second, tail = Prepare(first, second, base, duration)
      return first + second + tail
    end
  "#;
  let exercise = r#"
    local calls = 0
    function Prepare(first, second, base, duration)
      calls = calls + 1
      assert(first == 5 and second == 6 and base == 2 and duration == 4)
      return first + second, base, duration
    end
    for _, adjust in ipairs({Adjust, AdjustLater}) do
      assert(adjust(0, 2, 3, 4, 5, 6) == 2)
      assert(adjust(4, 2, 3, 4, 5, 6) == 5)
      assert(adjust(2, 2, 3, 4, 5, 6) == 17)
    end
    assert(calls == 2)
    return tostring(calls)
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_recovers_boolean_conversion_after_short_circuiting() -> Result<()> {
  let sample = r#"
    function Includes(class, mixin)
      CheckClass(class)
      return not not (class.mixins[mixin] or class.super and class.super:includes(mixin))
    end

    function Notify(view, enabled, ready)
      view:Enable(not not (enabled and ready))
    end
  "#;
  let exercise = r#"
    local trace = {}
    function CheckClass(class) trace[#trace + 1] = "check" end
    local super = {includes = function(_, key)
      trace[#trace + 1] = key
      if key == "empty" then return "" end
      return false
    end}
    local class = setmetatable({mixins = {present = 0}}, {__index = function(_, key)
      assert(key == "super")
      trace[#trace + 1] = key
      return super
    end})
    local view = {Enable = function(self, value, extra)
      assert(type(value) == "boolean" and extra == nil)
      trace[#trace + 1] = tostring(value)
    end}
    assert(Includes(class, "present") == true)
    assert(Includes(class, "empty") == true)
    assert(Includes(class, "missing") == false)
    assert(Includes({mixins = {}}, "absent") == false)
    Notify(view, false, "")
    Notify(view, 0, "")
    local result = table.concat(trace, ",")
    assert(result == "check,check,super,super,empty,check,super,super,missing,check,false,true")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  assert_eq!(run(source.as_bytes(), exercise)?, run(&original, exercise)?);
  Ok(())
}

#[test]
fn solver_keeps_field_receivers_reserved_before_calls_and_iterators() -> Result<()> {
  let sample = r#"
    function Apply(row, destination, callback)
      local receiver = destination[row.group] or {}
      receiver[row.slot] = row.value
      callback(row, row.slot)
    end

    function Import(entries, group, key, records)
      local receiver = entries[group]
      receiver[key] = {first = records[1], count = #records}
      for i, entry in ipairs(records) do
        Visit(i, entry)
      end
    end
  "#;
  let exercise = r#"
    local trace, results = {}, {}
    local function record(event) trace[#trace + 1] = event end
    local target = setmetatable({}, {__newindex = function(_, key, value)
      record('store:' .. key)
      results[key] = value
    end})
    local entries = setmetatable({}, {__index = function(_, key)
      record('get:' .. key)
      if key == 'known' then return target end
    end})
    local function use(group)
      local row = {group = group, slot = 'slot', value = 7}
      Apply(row, entries, function(value, slot)
        assert(value == row and slot == 'slot')
        record('callback')
      end)
    end
    use('known')
    use('missing')
    assert(results.slot == 7)
    function Visit(index, entry) record(index .. ':' .. entry) end
    Import(entries, 'known', 'batch', {'a', 'b'})
    assert(results.batch.first == 'a' and results.batch.count == 2)
    local actual = table.concat(trace, ',')
    assert(actual == 'get:known,store:slot,callback,get:missing,callback,get:known,store:batch,1:a,2:b')
    return actual
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn solver_keeps_guard_locals_before_calls_in_nested_branches() -> Result<()> {
  let sample = r#"
    function Dispatch(entries, notifications, emit)
      local count = 0
      for i = 1, #entries do
        local entry = entries[i]
        local enabled = entry.enabled or 0
        if enabled == 0 then
          if i == 1 then
            emit(entry, notifications[1])
          else
            emit(entry, notifications[2])
          end
        end
        local ready = Check(entry)
        if ready and count < 3 then
          count = count + 1
          emit(entry, count)
        end
      end
      return count
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(event) trace[#trace + 1] = event end
    local function entry(name, enabled, ready)
      return setmetatable({name = name, ready = ready}, {__index = function(_, key)
        assert(key == 'enabled')
        record('read:' .. name)
        return enabled
      end})
    end
    local entries = {entry('first', false, true), entry('second', 0, false), entry('third', 9, true)}
    function Check(row) record('check:' .. row.name); return row.ready end
    local count = Dispatch(entries, {'one', 'other'}, function(row, value)
      record(row.name .. ':' .. value)
    end)
    assert(count == 2)
    local actual = table.concat(trace, ',')
    assert(actual == 'read:first,first:one,check:first,first:1,read:second,second:other,check:second,read:third,check:third,third:2')
    return actual
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn solver_keeps_arithmetic_operands_reserved_before_later_calls() -> Result<()> {
  let sample = r#"
    function Update(values, notify)
      local total = 0
      for _, row in ipairs(values) do
        local price = Lookup(row.item) * row.count
        total = total + price
        notify(row)
      end
      return total
    end

    function Count(left, right)
      local count, step = 0, 1
      while left > 0 or right > 0 do
        local last_left, last_right = left % 2, right % 2
        if last_left ~= last_right then
          count = count + step
        end
        step = step * 2
        left = math.floor(left / 2)
        right = math.floor(right / 2)
      end
      return count
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(event) trace[#trace + 1] = event end
    local function entry(name, count)
      return setmetatable({}, {__index = function(_, key)
        record(name .. ':' .. key)
        if key == 'item' then return name end
        assert(key == 'count')
        return count
      end})
    end
    local first, second = entry('one', 3), entry('two', 4)
    function Lookup(name)
      record('lookup:' .. name)
      return name == 'one' and 2 or 5
    end
    local total = Update({first, second}, function(row)
      assert(row == first or row == second)
      record('notify')
    end)
    assert(total == 26 and Count(12, 10) == 6 and Count(13, 7) == 10 and Count(0, 0) == 0)
    local actual = table.concat(trace, ',')
    assert(actual == 'one:item,lookup:one,one:count,notify,two:item,lookup:two,two:count,notify')
    return actual
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn solver_groups_boolean_guards_that_store_the_same_value() -> Result<()> {
  let sample = r#"
    function Select(source, text)
      local result = false
      if not source or not text or text == "" then
        result = true
      else
        result = Lookup(source, text)
      end
      return result
    end
  "#;
  let exercise = r#"
    local calls = 0
    function Lookup(source, text)
      calls = calls + 1
      assert(source == "source" and text == "valid")
      return 0, "unused"
    end
    assert(Select(nil, "valid") == true)
    assert(Select("source", nil) == true)
    assert(Select("source", "") == true)
    local value, extra = Select("source", "valid")
    assert(value == 0 and extra == nil and calls == 1)
    return tostring(calls)
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  assert_eq!(run(source.as_bytes(), exercise)?, run(&original, exercise)?);
  Ok(())
}

#[test]
fn solver_compiles_each_rendered_guard_once() -> Result<()> {
  let lua = Lua::new();
  let sample = r#"
    function Select(source, text)
      local result = false
      if not source or not text or text == "" then
        result = true
      else
        result = Lookup(source, text)
      end
      return result
    end
  "#;
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(true))?;
  // Exhaust the layout choices even after finding the original guard.
  chunk.main.children[0]
    .constants
    .push(Constant::String(b"unused constant".to_vec()));
  let mut tried = std::collections::HashSet::new();
  let result = solve_roundtrip(&chunk, |source| {
    assert!(
      tried.insert(source.to_vec()),
      "{}",
      String::from_utf8_lossy(source)
    );
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  assert!(!result.solved);
  assert!(result.attempts >= 2);
  assert_eq!(tried.len(), result.attempts + 1);
  Ok(())
}

#[test]
fn prepares_array_values_before_the_returned_constructor() -> Result<()> {
  let sample = r#"
    function Prepared(read, input)
      local first = read("first")
      local second = read("second")
      local last = input + 1
      return { first, second, last }
    end

    function Inline(read)
      return { read("first"), read("second") }
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function read(name)
      trace[#trace + 1] = name
      if name == "first" then return nil, "discarded" end
      return false, "extra"
    end
    local prepared = Prepared(read, 41)
    assert(prepared[1] == nil and prepared[2] == false and prepared[3] == 42)
    local inline = Inline(read)
    assert(inline[1] == nil and inline[2] == false and inline[3] == "extra")
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn shares_early_returns_across_nested_guards() -> Result<()> {
  let sample = r#"
    function Apply(record, mode)
      local now = Now()
      if not mode or record.pending and now < (record.deadline or 0) then
        return false
      end
      record.mode = mode
      return true
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Now()
      trace[#trace + 1] = "now"
      return 20
    end
    local function source(pending, deadline)
      return setmetatable({}, {
        __index = function(_, key)
          trace[#trace + 1] = key
          if key == "pending" then return pending end
          return deadline
        end
      })
    end
    assert(Apply(source(true, 50), false) == false)
    local record = source(false, 50)
    assert(Apply(record, 0) == true and record.mode == 0)
    assert(Apply(source(true, 50), "later") == false)
    assert(Apply(source(true, 10), "now") == true)
    assert(Apply(source(true, nil), "default") == true)
    local result = table.concat(trace, ",")
    assert(result == "now,now,pending,now,pending,deadline,now,pending,deadline,now,pending,deadline")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_nested_loop_breaks_after_setup() -> Result<()> {
  let sample = r#"
    function Find(source, fallback)
      local name
      local index = 1
      while true do
        name = Entries.read(source, index)
        if not name or name == "stop" then
          break
        end
        index = index + 1
      end
      if name then
        Entries.save(source, index, function() return fallback end)
      end
      return source
    end
  "#;
  let exercise = r#"
    local trace = {}
    Entries = {
      read = function(source, index)
        trace[#trace + 1] = index
        return source[index], "unused"
      end,
      save = function(source, index, read)
        assert(source[index] == "stop" and read() == "saved")
        trace[#trace + 1] = read()
      end
    }
    local missing = {""}
    local stopped = {"step", "stop", "unreachable"}
    assert(Find(missing, "absent") == missing)
    assert(Find(stopped, "saved") == stopped)
    local result = table.concat(trace, ",")
    assert(result == "1,2,1,2,saved")
    return result
  "#;
  check(sample, exercise, &[" or "])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_joins_a_leading_break_into_the_while_header() -> Result<()> {
  let sample = r#"
    function Merge(left, right)
      local result = {}
      local i = 1
      local j = 1
      while i <= #(left or {}) and j <= #(right or {}) do
        local a = left[i]
        local b = right[j]
        local start = math.max(a.first, b.first)
        local finish = math.min(a.last, b.last)
        if start < finish then
          result[#result + 1] = {first = start, last = finish, length = finish - start}
        end
        if a.last < b.last then i = i + 1 else j = j + 1 end
      end
      return result
    end
  "#;
  let exercise = r#"
    local reads = {}
    local function interval(name, first, last)
      return setmetatable({}, {__index = function(_, key)
        reads[#reads + 1] = name .. ":" .. key
        if key == "first" then return first end
        assert(key == "last")
        return last
      end})
    end
    assert(#Merge(nil, 42) == 0)
    local ranges = Merge({interval("a", 0, 4), interval("b", 5, 8)},
      {interval("c", 2, 6), interval("d", 6, 9)})
    assert(#ranges == 3)
    assert(ranges[1].first == 2 and ranges[1].last == 4 and ranges[1].length == 2)
    assert(ranges[2].first == 5 and ranges[2].last == 6 and ranges[2].length == 1)
    assert(ranges[3].first == 6 and ranges[3].last == 8 and ranges[3].length == 2)
    assert(#reads == 18)
    return table.concat(reads, ",")
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  assert!(result.solved, "{source}");
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn reuses_a_branch_slot_before_declaring_a_captured_local() -> Result<()> {
  let sample = r#"
    function Schedule(widget, mode, delay)
      if mode == "long" then
        local group = widget:Lookup(1)
        local child = group:Lookup(2)
        child:Show()
        local shadow = widget:Lookup(2)
        shadow:Hide()
      end
      Mark("scheduled")
      local group = widget:Lookup(widget:GetRowCount() - 1)
      local scale = widget.scale / 6
      local current = group:Lookup(math.floor(scale))
      Delay(delay, function() current:Show() end)
    end

    function ScheduleTip(widget, delay)
      if widget.hasTip then
        local group = widget:Lookup(widget:GetRowCount() - 1)
        local tooltip = group:Lookup(7)
        tooltip:Show()
        Delay(delay, function() tooltip:Hide() end)
      end
    end
  "#;
  let exercise = r#"
    local trace, pending = {}, {}
    function Mark(name) trace[#trace + 1] = name end
    local function widget(name)
      return {
        scale = 18, hasTip = true,
        GetRowCount = function() Mark("count:" .. name); return 5 end,
        Lookup = function(_, key)
          Mark("lookup:" .. name .. ":" .. key)
          return widget(name .. "." .. key)
        end,
        Show = function() Mark("show:" .. name) end,
        Hide = function() Mark("hide:" .. name) end,
      }
    end
    function Delay(millis, callback)
      Mark("delay:" .. millis)
      pending[#pending + 1] = callback
    end
    local root = widget("root")
    Schedule(root, "long", 25)
    ScheduleTip(root, 50)
    pending[2]()
    pending[1]()
    local result = table.concat(trace, ",")
    local expected = "hide:root.4.7,show:root.4.3"
    assert(result:sub(-#expected) == expected)
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_unused_nil_declarations_at_the_start_of_an_iteration() -> Result<()> {
  let sample = r#"
    function Update(widget, entries, selectLabel)
      for key, entry in pairs(entries) do
        local reserved
        if key == Modes.Active then
          CurrentLabel = widget:Lookup("", entry[3])
        else
          CurrentLabel = widget:Lookup("", entry)
        end
        CurrentLabel:SetText(selectLabel(key))
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    Modes = {Active = 3}
    local widget = {Lookup = function(_, scope, key)
      assert(scope == "")
      trace[#trace + 1] = key
      return {SetText = function(_, name) trace[#trace + 1] = name end}
    end}
    local selectLabel = function(key) return "mode " .. key end
    Update(widget, {[3] = {[3] = "active"}}, selectLabel)
    Update(widget, {[5] = "inactive"}, selectLabel)
    local result = table.concat(trace, ",")
    assert(result == "active,mode 3,inactive,mode 5")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_unread_locals_below_if_and_while_operands() -> Result<()> {
  let sample = r#"
    function ReadEntries(source, output)
      local index = 1
      local reserved = true
      while source["entry" .. index] do
        output[index] = source["entry" .. index]
        index = index + 1
      end
    end

    function ClearEntry(source, output, key)
      local reserved = 7
      if source[key] and source[key].stale then
        output[key] = false
      end
    end
  "#;
  let exercise = r#"
    local reads = {}
    local source = setmetatable({}, {__index = function(_, key)
      reads[#reads + 1] = key
      if key == "entry1" or key == "drop" then return {stale = true} end
    end})
    local result = {}
    ReadEntries(source, result)
    ClearEntry(source, result, "keep")
    ClearEntry(source, result, "drop")
    assert(result[1].stale and result.keep == nil and result.drop == false)
    return table.concat(reads, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_unread_fallback_results_above_stores_and_loop_controls() -> Result<()> {
  let sample = r#"
    function ApplyFallback(limit, output)
      local reserved = Lookup() or {}
      output.enabled = true
      output.value = Values.current
      local count = 0
      for index = 1, limit do
        count = count + index
      end
      return count
    end

    function CountWithFallback(limit)
      local reserved = Lookup() or {}
      for index = 1, limit do
        Mark(index)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Lookup()
      trace[#trace + 1] = "lookup"
      if #trace > 1 then return true end
    end
    function Mark(index) trace[#trace + 1] = index end
    Values = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return 19
    end})
    local result = {}
    assert(ApplyFallback(3, result) == 6 and result.enabled and result.value == 19)
    CountWithFallback(2)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn reuses_a_tested_local_in_the_following_while_body() -> Result<()> {
  let sample = r#"
    function Walk(input, last, read)
      local index = 1
      local value = read(input, index)
      if value == "-" then
        index = index + 1
      end
      while index <= last do
        value = read(input, index)
        if value == "!" then
          break
        end
        Record(value)
        index = index + 1
      end
      return index, true
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Record(value) trace[#trace + 1] = "record:" .. value end
    local function read(input, index)
      trace[#trace + 1] = index
      return string.sub(input, index, index)
    end
    local index, valid = Walk("-ab!c", 5, read)
    assert(index == 4 and valid)
    assert(Walk("z", 0, read) == 1)
    local result = table.concat(trace, ",")
    assert(result == "1,2,record:a,3,record:b,4,1")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_the_break_arm_at_the_end_of_a_while_branch() -> Result<()> {
  let sample = r#"
    function Step(input, last, read)
      local index = 1
      local finished = false
      while index <= last do
        local value = read(input, index)
        if value == "a" and index < last then
          index = index + 1
        elseif value == "b" then
          index = index + 1
        elseif (value == "c" or value == "d") and not finished then
          finished = true
          index = index + 1
          if read(input, index) == "+" then
            index = index + 1
          end
        else
          break
        end
      end
      return index, finished
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function read(input, index)
      trace[#trace + 1] = index
      return string.sub(input, index, index)
    end
    local index, finished = Step("ac+bd", 5, read)
    assert(index == 5 and finished)
    local last, repeated = Step("a", 1, read)
    assert(last == 1 and not repeated)
    local result = table.concat(trace, ",")
    assert(result == "1,2,3,4,5,1")
    return result
  "#;
  check(sample, exercise, &["while ", "break"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn reuses_private_slots_across_successive_iterators() -> Result<()> {
  let generic = r#"
    function Collect(records, checks)
      local result = {}
      for _, item in ipairs(records) do
        local label = tostring(item.label)
        if item.enabled then
          local key = label .. ":tag"
          Record(key)
          result[key] = item
        end
      end
      local stamp = Begin()
      for _, item in ipairs(checks) do
        local note = nil
        if item.ok then note = item.note end
        Check(stamp, note)
      end
      return result
    end
  "#;
  let numeric = generic
    .replace(
      "for _, item in ipairs(records) do",
      "for i = 1, #records do\n        local item = records[i]",
    )
    .replace(
      "for _, item in ipairs(checks) do",
      "for i = 1, #checks do\n        local item = checks[i]",
    );
  let exercise = r#"
    local trace = {}
    function Record(key) trace[#trace + 1] = key end
    function Begin() return 14 end
    function Check(stamp, note)
      assert(stamp == 14)
      trace[#trace + 1] = tostring(note)
    end
    local chosen = {label = "one", enabled = true}
    local result = Collect({chosen, {label = "two"}}, {{ok = true, note = 0}, {ok = false}})
    assert(result["one:tag"] == chosen and result["two:tag"] == nil)
    return table.concat(trace, ',')
  "#;
  for sample in [generic, &numeric] {
    check_executable_roundtrip(sample)?;
    check(sample, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn combines_a_reused_loop_binding_with_a_terminal_break_arm() -> Result<()> {
  let sample = r#"
    function Scan(input, first, last, read)
      local index = first
      local fraction = false
      local exponent = false
      local char = read(input, index)
      if char == "-" then
        index = index + 1
      end
      while index <= last do
        char = read(input, index)
        if "0" <= char and char <= "9" then
          index = index + 1
        elseif char == "." and not fraction and not exponent then
          fraction = true
          index = index + 1
        elseif (char == "e" or char == "E") and not exponent then
          fraction = true
          exponent = true
          index = index + 1
          local sign = read(input, index)
          if sign == "+" or sign == "-" then
            index = index + 1
          end
        else
          break
        end
      end
      return index, fraction
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function read(input, index)
      trace[#trace + 1] = index
      return string.sub(input, index, index)
    end
    local index, fraction = Scan("-12.3E-4.5", 1, 10, read)
    assert(index == 9 and fraction)
    local last, integer = Scan("12?", 1, 3, read)
    assert(last == 3 and not integer)
    local result = table.concat(trace, ",")
    assert(result == "1,2,3,4,5,6,7,8,9,1,1,2,3")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_keeps_a_guard_local_and_a_staged_arithmetic_initializer() -> Result<()> {
  let sample = r#"
    function Apply(id, option, offset)
      local index = FindIndex(id, option)
      if index ~= 0 then
        local entry = Settings.entries[index]
        if not entry then return end
        local start = Settings.start
        local handler = FindHandler(id)
        if not handler then return end
        local value = offset
        value = value + start
        handler.apply(0, value)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    Settings = {entries = {[2] = true, [3] = true}, start = 30}
    function FindIndex(id, option) assert(option == "walk"); return id end
    function FindHandler(id)
      trace[#trace + 1] = "find" .. id
      if id == 2 then
        return {apply = function(group, value)
          assert(group == 0)
          trace[#trace + 1] = "apply" .. value
        end}
      end
    end
    Apply(0, "walk", 11)
    Apply(1, "walk", 11)
    Apply(2, "walk", 11)
    Apply(3, "walk", 11)
    local result = table.concat(trace, ",")
    assert(result == "find2,apply41,find3")
    return result
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn keeps_a_comparison_local_before_a_field_value() -> Result<()> {
  let sample = r#"
    function SetStatus(out, expected)
      local matches = ReadLeader() == expected
      out.action = matches and Labels.confirm or Labels.cancel
    end
  "#;
  let exercise = r#"
    local trace, leader, confirm = {}, 4, "yes"
    function ReadLeader() trace[#trace + 1] = "leader"; return leader end
    Labels = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      if key == "confirm" then return confirm end
      return "no"
    end})
    local result = {}
    SetStatus(result, 4)
    assert(result.action == "yes")
    SetStatus(result, 3)
    assert(result.action == "no")
    confirm = false
    SetStatus(result, 4)
    assert(result.action == "no")
    local reads = table.concat(trace, ",")
    assert(reads == "leader,confirm,leader,cancel,leader,confirm,cancel")
    return reads
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_the_locals_and_key_order_of_stored_choices() -> Result<()> {
  let sample = r#"
    local registry

    function Install(entries)
      registry = entries
    end

    function Apply(target, key)
      local selected = registry.entries[key]
      local choice = selected and Theme.bright or Theme.dim
      target.mode = choice
    end

    function Label(rows)
      for _, row in ipairs(rows) do
        local title = Resolve().title(row.key) or "unlisted"
        row.label = title
      end
    end

    function Commit(row)
      do
        local value = row.preferred or row.fallback
        row.result = value
      end
      if row.result then return row.result end
      return row.default
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(event) trace[#trace + 1] = event end
    local items = setmetatable({}, {__index = function(_, key)
      record(key)
      return key == "selected"
    end})
    Install({entries = items})
    Theme = setmetatable({}, {__index = function(_, key)
      record(key)
      if key == "bright" then return false end
      return "grey"
    end})
    local target = setmetatable({}, {__newindex = function(_, key, value)
      record(key .. "=" .. value)
    end})
    Apply(target, "selected")
    Apply(target, "inactive")
    function Resolve()
      record("resolve")
      return { title = function(key)
        record(key)
        if key == "known" then return "title" end
        return nil
      end }
    end
    local rows = {{key = "known"}, {key = "unknown"}}
    Label(rows)
    assert(rows[1].label == "title" and rows[2].label == "unlisted")
    local row = {preferred = false, fallback = "saved", default = "default"}
    assert(Commit(row) == "saved" and row.result == "saved")
    row.fallback = nil
    assert(Commit(row) == "default" and row.result == nil)
    local result = table.concat(trace, ",")
    assert(result == "selected,bright,dim,mode=grey,inactive,dim,mode=grey,resolve,known,resolve,unknown")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_the_receiver_and_table_locals_after_a_field_store() -> Result<()> {
  let sample = r#"
    function Install(widget, refresh)
      local target = widget:GetBindings()
      local options = {text = "", Modes.Consume}
      target.accept = options
      Reset()
      if refresh then Update(widget) end
    end
  "#;
  let exercise = r#"
    local trace, binding = {}, {}
    Modes = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return 19
    end})
    function Reset() trace[#trace + 1] = "reset" end
    local widget = {GetBindings = function()
      trace[#trace + 1] = "bindings"
      return binding
    end}
    function Update(arg)
      assert(arg == widget and binding.accept[1] == 19 and binding.accept.text == "")
      trace[#trace + 1] = "update"
    end
    Install(widget, true)
    Install(widget, false)
    local result = table.concat(trace, ",")
    assert(result == "bindings,Consume,reset,update,bindings,Consume,reset")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_preserves_the_original_signed_zero_constant() -> Result<()> {
  let sample = r#"
    function ReadZero(negative)
      if negative then return -0.0 end
      return 0
    end
  "#;
  let exercise = r#"
    local first, second = 1 / ReadZero(true), 1 / ReadZero(false)
    assert(first < 0 and first == second)
    return tostring(first)
  "#;
  check_solved_roundtrip(sample, exercise)?;

  // A chunk loaded from another producer can carry both zero constants.
  let lua = Lua::new();
  let original = lua.load("return 0, 1").into_function()?.dump(true);
  let mut chunk = Chunk::decode(&original)?;
  chunk.main.constants[1] = Constant::Number(1 << (chunk.layout.number * 8 - 1));
  let selected = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let signs = lua
    .load("local read = ...; local a, b = read(); return a == 0 and b == 0 and 1/a > 0 and 1/b < 0")
    .into_function()?;
  assert!(signs.call::<_, bool>(lua.load(&selected.source).into_function()?)?);
  Ok(())
}

#[test]
fn retains_the_first_assigned_call_result_for_a_following_guard() -> Result<()> {
  let sample = r#"
    function ChooseAllocator(factory)
      local allocate
      do
        local loaded
        loaded, allocate = pcall(factory)
        if not loaded then
          allocate = function() return {kind = "fallback"} end
        end
      end
      local function decorate()
        local obj = allocate()
        obj.valid = true
        return obj
      end
      return decorate()
    end
  "#;
  let exercise = r#"
    local loads = 0
    local normal = ChooseAllocator(function()
      loads = loads + 1
      return function() return {kind = "loaded"} end
    end)
    local fallback = ChooseAllocator(function()
      loads = loads + 1
      error("unavailable")
    end)
    assert(loads == 2 and normal.valid and fallback.valid)
    assert(normal.kind == "loaded" and fallback.kind == "fallback")
    return normal.kind .. "," .. fallback.kind
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_declares_a_fresh_local_for_alternative_closures() -> Result<()> {
  let sample = r#"
    function MakeFormatter(prefix, force)
      local format
      if force or UseModern() then
        format = function(value) return prefix .. "[" .. value .. "]" end
      else
        format = function(value) return prefix .. ":" .. value end
      end
      local function apply(value)
        return format(value)
      end
      return apply
    end
  "#;
  let exercise = r#"
    local calls = 0
    function UseModern() calls = calls + 1; return calls == 2 end
    local legacy = MakeFormatter("L", false)
    local modern = MakeFormatter("M", false)
    local forced = MakeFormatter("F", true)
    assert(calls == 2 and legacy("one") == "L:one")
    assert(modern("two") == "M[two]" and forced("three") == "F[three]")
    return legacy("left") .. modern("right")
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn scoped_field_assignments_release_receivers_and_keep_close_bases() -> Result<()> {
  let sample = r#"
    local backing = Fallback
    function Recover()
      Note("begin")
      local first, second
      do
        local receiver = Primary
        first, second = receiver.left, receiver.right
      end
      local third, fourth, fifth
      do
        local receiver = backing
        third, fourth, fifth = receiver.left, receiver.middle, receiver.right
      end
      local output
      do
        local temporary
        local base = {first, second, third, fourth, fifth}
        temporary = Make(base, function() return base end)
        base.owner = temporary
        output = temporary
      end
      return {value = output, first = first}
    end
  "#;
  let setup = r#"
    trace = {}
    function Note(event) trace[#trace + 1] = event end
    local function source(prefix)
      return setmetatable({}, {__index = function(_, key)
        local value = prefix .. "." .. key
        Note(value)
        return value
      end})
    end
    Primary = source("primary")
    Fallback = source("fallback")
    function Make(base, read)
      assert(read() == base and #base == 5)
      Note("construct")
      return {read = read}
    end
  "#;
  let exercise = r#"
    local output = Recover()
    local base = output.value.read()
    assert(base.owner == output.value and base[1] == output.first)
    assert(table.concat(base, ",") == "primary.left,primary.right,fallback.left,fallback.middle,fallback.right")
    return table.concat(trace, ",")
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let expected =
    "begin,primary.left,primary.right,fallback.left,fallback.middle,fallback.right,construct";
  for optimization in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut source = Vec::new();
    reconstruct_with_optimization(&chunk, &mut source, optimization)?;
    let vm = Lua::new();
    vm.load(setup).exec()?;
    vm.load(&source).exec()?;
    assert_eq!(vm.load(exercise).eval::<String>()?, expected);
  }
  check_executable_roundtrip(sample)
}

#[test]
fn solver_reuses_a_continuation_after_branch_local_updates() -> Result<()> {
  let sample = r#"
    function Scan(source, skip, emit)
      local pos = 0
      for _, value in ipairs(source) do
        local continued = false
        repeat
          pos = pos + 1
          if skip then
            if pos <= skip then
              continued = true
              break
            end
            skip = nil
          end
          if value == "stop" then
            return "done"
          end
          emit(value)
          continued = true
        until true
        if not continued then
          break
        end
      end
      return "end"
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function emit(value) trace[#trace + 1] = value end
    assert(Scan({"stop", "discard", "kept", "stop", "unreachable"}, 2, emit) == "done")
    assert(Scan({"first", "second"}, nil, emit) == "end")
    assert(Scan({"unseen"}, 2, emit) == "end")
    local result = table.concat(trace, ",")
    assert(result == "kept,first,second")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  assert_eq!(run(source.as_bytes(), exercise)?, run(&original, exercise)?);
  Ok(())
}

#[test]
fn solver_rebinds_a_register_after_its_closure_scope_ends() -> Result<()> {
  let sample = r#"
    local read, write
    do
      local first = Open("first")
      local second = Open("second")
      read = function(key) return first[key], second[key] end
      write = function(key, value) second[key] = value; return first[key] end
      local function reset()
        first.value, second.value = nil, nil
      end
      Register(reset)
    end
    local flags = { enabled = true }
    local function format(value) return tostring(value) end
    local current
    function Exchange(key, value)
      local previous = current
      current = value
      return flags.enabled, format(previous), write(key, value), read(key)
    end
  "#;
  let setup = r#"
    function Open(name)
      return {value = name}
    end
    function Register(reset)
      Reset = reset
    end
  "#;
  let exercise = r#"
    local active, previous, written, first, second = Exchange("value", "new")
    assert(active and previous == "nil" and written == "first" and first == "first" and second == "new")
    Reset()
    active, previous, written, first, second = Exchange("value", "later")
    assert(active and previous == "new" and written == nil and first == nil and second == "later")
    return previous
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  let vm = Lua::new();
  vm.load(setup).exec()?;
  vm.load(&source).exec()?;
  assert_eq!(vm.load(exercise).eval::<String>()?, "new");
  Ok(())
}

#[test]
fn reserves_nil_locals_below_a_series_of_closures() -> Result<()> {
  let sample = r#"
    function MakeReaders()
      local base = Begin()
      local unused, late
      local function one(n) return base + n end
      local function two(n) return one(n) * 2 end
      late = function(n) return two(n) - 1 end
      return one, late
    end
  "#;
  let exercise = r#"
    local calls = 0
    function Begin()
      calls = calls + 1
      return calls * 10
    end
    local first, later = MakeReaders()
    local other, another = MakeReaders()
    assert(first(3) == 13 and later(3) == 25)
    assert(other(3) == 23 and another(3) == 45 and calls == 2)
    return tostring(first(7))
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_nil_slots_between_captured_bindings() -> Result<()> {
  let sample = r#"
    function Setup()
      Prepare()
      local first, unused, last
      function Read()
        return first, last
      end
      function Write(a, b)
        first, last = a, b
      end
    end
  "#;
  let exercise = r#"
    local prepared = 0
    function Prepare() prepared = prepared + 1 end
    Setup()
    local first, last = Read()
    assert(prepared == 1 and first == nil and last == nil)
    Write(17, false)
    first, last = Read()
    assert(first == 17 and last == false)
    Write(nil, 42)
    first, last = Read()
    assert(first == nil and last == 42)
    return last
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_nil_slots_below_a_discarded_call_frame() -> Result<()> {
  let exercise = r#"
    local trace, panel = {}, {}
    local function record(message) trace[#trace + 1] = message end
    function panel:GetRowCount() return 3 end
    function panel:Clear(count, sentinel)
      assert(self == panel and (count == nil or count == 2) and sentinel == nil)
      record("clear:" .. tostring(count))
    end
    function panel:Append(card)
      record(card.name)
      return {Show = function(self, visible) record(self.index .. ":" .. tostring(visible)) end}
    end
    function panel:Format() record("format") end
    function panel:Send(...)
      local a, b = ...
      assert(select('#', ...) == 2 and a == nil and b == nil)
      record("send")
    end
    local function clear(target, count, sentinel) target:Clear(count, sentinel) end
    local enabled = true
    local source = {
      Lookup = function() return panel end,
      Items = function() return {{name = "one", match = enabled}, {name = "two"}} end,
    }
    assert(Show(source, clear) == 2)
    enabled = false
    assert(Show(source, clear) == 2)
    return table.concat(trace, ",")
  "#;
  for call in [
    "panel:Clear()",
    "panel:Clear(count, nil)",
    "clear(panel, count, nil)",
  ] {
    let sample = format!(
      r#"
        function Show(source, clear)
          local panel = source:Lookup()
          local count = panel:GetRowCount() - 1
          local selected, unused, target
          {call}
          local cards = source:Items()
          local length = #cards
          for index = 1, length do
            local card = cards[index]
            selected = panel:Append(card)
            selected.index = index
            if card.match then
              target = selected
              target:Show(false)
            end
          end
          panel:Format()
          if target then target:Show(true) end
          panel:Send(nil, nil)
          return count
        end
      "#
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn recovers_parallel_field_stores_before_a_method_reuses_the_frame() -> Result<()> {
  let sample = r#"
    local target
    function Bind(value)
      target = value
    end
    function Copy(source)
      local width, height = Metrics()
      Trace(target.right, target.left)
      target.left, target.right = source.x, source.y
      width, height = target:Measure()
      return width, height
    end
  "#;
  let exercise = r#"
    local trace, writes = {}, {}
    local original = setmetatable({id = "old"}, {__newindex = function(_, key, value)
      trace[#trace + 1] = key
      writes[key] = value
    end})
    local replacement = {id = "new", Measure = function(self)
      trace[#trace + 1] = self.id
      return 11, 23
    end}
    function Metrics()
      trace[#trace + 1] = "metrics"
      return 1, 2
    end
    function Trace(right, left)
      assert(right == nil and left == nil)
      trace[#trace + 1] = "trace"
    end
    local source = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      if key == "x" then
        Bind(replacement)
        return 3
      end
      return 4
    end})
    Bind(original)
    local w, h = Copy(source)
    assert(w == 11 and h == 23 and writes.left == 3 and writes.right == 4)
    assert(replacement.left == nil and replacement.right == nil)
    local result = table.concat(trace, ",")
    assert(result == "metrics,trace,x,y,right,left,new")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_an_unread_scalar_write_after_copying_a_call_result() -> Result<()> {
  let sample = r#"
    function Adjust(n)
      local value = Normalize(n)
      local direction = 1
      value = math.abs(value)
      if value > math.abs(255 - value) then
        value = math.abs(255 - value)
        direction = -1
      end
      if value < 6 then
        Record(value)
        return true
      end
      return false
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Normalize(value)
      trace[#trace + 1] = value
      return value
    end
    function Record(value)
      trace[#trace + 1] = value
    end
    assert(Adjust(252) == true and Adjust(2) == true and Adjust(30) == false)
    local result = table.concat(trace, ",")
    assert(result == "252,3,2,2,30")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_captured_table_receiver_below_later_calls() -> Result<()> {
  let sample = r#"
    local styleState = {}
    function BindStyle(value)
      styleState = value
    end
    function PreviewPattern(id, unused, color)
      local receiver = styleState
      receiver[STYLE_FIELDS.PATTERN] = id
      ReadVisibility(id, STYLE_FIELDS.VISIBILITY_MASK)
      ReadPalette(id, color)
      StyleEditor.Close()
    end
  "#;
  let exercise = r#"
    local original, replacement = {}, {}
    local trace = {}
    BindStyle(original)
    STYLE_FIELDS = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      if key == "PATTERN" then
        BindStyle(replacement)
        return 7
      end
      assert(original[7] == 21 and replacement[7] == nil)
      return 9
    end})
    function ReadVisibility(id, mask)
      assert(id == 21 and mask == 9)
      trace[#trace + 1] = "hide"
    end
    function ReadPalette(id, color)
      assert(id == 21 and color == 4)
      trace[#trace + 1] = "dye"
    end
    StyleEditor = { Close = function() trace[#trace + 1] = "close" end }
    PreviewPattern(21, nil, 4)
    return table.concat(trace, ",")
  "#;
  let inline = sample.replace(
    "local receiver = styleState\n      receiver[",
    "styleState[",
  );
  for source in [sample, &inline] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &["STYLE_FIELDS.PATTERN"])?;
  }
  Ok(())
}

#[test]
fn retains_unused_capture_before_field_store_and_guarded_call() -> Result<()> {
  let sample = r#"
    local previous = {}
    local preview = { item = { id = 17 }, attachment = 42 }
    function GetPreviousStyle()
      return previous
    end
    function GetPreviewState()
      return preview
    end
    function ClearPreviewEntry(notify)
      local oldStyle = previous
      preview[OPTIONS_FIELDS.ITEM] = {}
      if notify then
        EmitEvent("OPTIONS_ENTRY_CLEARED")
      end
    end
  "#;
  let exercise = r#"
    OPTIONS_FIELDS = { ITEM = "item" }
    local preview, prior = GetPreviewState(), GetPreviousStyle()
    local initial, events = preview.item, 0
    function EmitEvent(event)
      assert(event == "OPTIONS_ENTRY_CLEARED")
      assert(preview.item ~= initial and next(preview.item) == nil)
      events = events + 1
    end
    ClearPreviewEntry(false)
    assert(events == 0 and preview.item ~= initial and next(preview.item) == nil)
    initial = preview.item
    ClearPreviewEntry(true)
    assert(events == 1 and GetPreviousStyle() == prior and preview.attachment == 42)
    return "cleared"
  "#;
  let without_capture = sample.replace("      local oldStyle = previous\n", "");
  for source in [sample, &without_capture] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &["OPTIONS_FIELDS.ITEM"])?;
  }
  Ok(())
}

#[test]
fn recovers_parallel_nil_field_assignments_before_slot_reuse() -> Result<()> {
  let sample = r#"
    function Clear(state)
      if not state.timerId or not state.timerFrame then return end
      state.timerId, state.timerFrame = nil, nil
      for key in pairs(state.watchedEntries) do
        state.watchedEntries[key] = nil
      end
    end
  "#;
  let exercise = r#"
    function ClearEntries(targets)
      for key in pairs(targets) do targets[key] = nil end
      return true
    end
    local entries = { timerId = 7, timerFrame = 41, watchedEntries = { sampleKey = true } }
    local writes = {}
    local state = setmetatable({}, {
      __index = entries,
      __newindex = function(_, name, value)
        writes[#writes + 1] = name
        entries[name] = value
      end,
    })
    Clear(state)
    assert(entries.timerFrame == nil and entries.timerId == nil)
    assert(next(entries.watchedEntries) == nil)
    return table.concat(writes, ",")
  "#;
  let with_local = sample.replace(
    "state.timerId, state.timerFrame = nil, nil",
    "local prior = nil\n      state.timerFrame = nil\n      state.timerId = prior",
  );
  let before_call = sample.replace(
    "for key in pairs(state.watchedEntries) do\n        state.watchedEntries[key] = nil\n      end",
    "local cleared = ClearEntries(state.watchedEntries)\n      if cleared then return cleared end",
  );
  check_executable_roundtrip(sample)?;
  check_executable_roundtrip(&with_local)?;
  check_executable_roundtrip(&before_call)?;
  check(sample, exercise, &[".timerFrame = nil, nil"])?;
  check(&before_call, exercise, &[".timerFrame = nil, nil"])?;
  check(&with_local, exercise, &["local "])
}

#[test]
fn retains_scalar_writes_below_guard_call_base() -> Result<()> {
  let sample = r#"
    function Apply(actor)
      local marker = actor.GetMarker(29, 0)
      if not marker then return end
      local charges = marker.customValue % 4
      local limit = 1
      local reserved = 1
      if actor.GetOptionLevel(73) == 1 then
        limit = 2
        reserved = 2
      end
      if charges >= limit then return end
      return Collect(actor, charges)
    end
  "#;
  let exercise = r#"
    local actor = {}
    function actor.GetMarker(id, level)
      assert(id == 29 and level == 0)
      return actor.marker
    end
    local seen = {}
    function actor.GetOptionLevel(id)
      assert(id == 73 and actor.marker)
      seen[#seen + 1] = actor.level
      return actor.level
    end
    function Collect(target, charges)
      assert(target == actor)
      return charges
    end
    assert(Apply(actor) == nil and #seen == 0)
    actor.marker = { customValue = 5 }
    actor.level = 0
    assert(Apply(actor) == nil)
    actor.level = 1
    assert(Apply(actor) == 1)
    actor.marker.customValue = 6
    assert(Apply(actor) == nil)
    return table.concat(seen, ",")
  "#;
  let without_write = sample.replace("        reserved = 2\n", "");
  for source in [sample, &without_write] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &[])?;
  }

  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let mut readable = Vec::new();
  reconstruct_with_optimization(&chunk, &mut readable, OptimizationLevel::Readable)?;
  let source = String::from_utf8(readable)?;
  assert_eq!(
    source.lines().filter(|line| line.ends_with(" = 2")).count(),
    1
  );
  Ok(())
}

#[test]
fn generated_parallel_assignments_preserve_lookup_and_store_order() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(label) trace[#trace + 1] = label end
    local function receiver(name)
      return setmetatable({}, {
        __index = function(_, key) record("read " .. name .. "." .. key); return 17 end,
        __newindex = function(_, key, value) record("write " .. name .. "." .. key .. "=" .. value) end,
      })
    end
    local receivers = {
      size = receiver("size"), width = receiver("width"), height = receiver("height"),
      first = receiver("first"), second = receiver("second"), alternate = receiver("alternate"),
    }
    local function get(_, key)
      record("get " .. key)
      return receivers[key]
    end
    local frame = setmetatable({}, {
      __index = get,
      __newindex = function(_, key, value) record("write frame." .. key .. "=" .. value) end,
    })
    receivers.GetInstance = function() record("instance"); return 11 end
    receivers.GetPosition = function() record("position"); return 23 end
    receivers.UpdateSize = function() record("update") end
    local nextKey = "first"
    function SizeKey()
      local key = nextKey
      nextKey = "second"
      record("key " .. key)
      return key
    end
    function Dimensions(table)
      assert(table == frame)
      record("dimensions")
      receivers.size, receivers.first, receivers.second = receivers.alternate, receivers.alternate, receivers.alternate
      return 31, 47
    end
    local a, b, c, d = Resize(frame, 5, 7)
    if a == frame then assert(b == nil) else assert(a == 11 and b == 17 and c == 17) end
    if d then assert(d == 23) end
    return table.concat(trace, ",")
  "#;
  for destinations in [
    "frame.w, frame.h",
    "frame.size.w, frame.size.h",
    "frame.width.value, frame.height.value",
    "frame[SizeKey()].w, frame[SizeKey()].h",
  ] {
    for (prefix, result) in [
      ("", "frame"),
      (
        "local instance = frame:GetInstance()\nlocal w0, h0 = frame.size.w, frame.size.h",
        "instance, w0, h0",
      ),
      (
        "local instance = frame:GetInstance()\nlocal w0, h0 = frame.size.w, frame.size.h",
        "instance, w0, h0, frame:GetPosition()",
      ),
    ] {
      for values in ["w, h", "h, w", "Dimensions(frame)"] {
        let sample = format!(
          r#"
          function Resize(frame, w, h)
            {prefix}
            {destinations} = {values}
            frame:UpdateSize()
            return {result}
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Resize("]).with_context(|| sample.clone())?;
      }
    }
  }
  Ok(())
}

#[test]
fn generated_parallel_assignments_keep_conflicting_indexed_operands() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function indexed(name)
      return setmetatable({}, {
        __newindex = function(_, key, value) trace[#trace + 1] = name .. "." .. key .. "=" .. value end,
      })
    end
    local frame, replacement = indexed("old"), indexed("new")
    rawset(frame, "size", indexed("size"))
    function Replacement(table, key)
      assert(table == frame and key == "w")
      trace[#trace + 1] = "results"
      return 31, replacement, "newKey"
    end
    function Update(table, key)
      trace[#trace + 1] = (table == frame and "old" or "new") .. ":" .. key
    end
    local actual, key = UpdateFields(frame, "w", 5, 7, replacement, "newKey")
    if actual then Update(actual, key) end
    return table.concat(trace, ",")
  "#;
  for assignment in [
    "frame.w, frame = w, replacement",
    "frame[key], key = w, newKey",
    "frame[key], frame, key = w, replacement, newKey",
    "frame[key], frame, key = Replacement(frame, key)",
    "frame[key], frame.w, frame, key = w, h, replacement, newKey",
    "frame.size[key], frame.size.w, key = w, h, newKey",
  ] {
    for after in ["return frame, key", "Update(frame, key)", ""] {
      let sample = format!(
        r#"
        function UpdateFields(frame, key, w, h, replacement, newKey)
          {assignment}
          {after}
        end
        "#,
      );
      check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
      check(&sample, exercise, &["function UpdateFields("]).with_context(|| sample.clone())?;
    }
  }
  Ok(())
}

#[test]
fn generated_parallel_assignments_with_three_to_five_destinations() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(event) trace[#trace + 1] = event end
    local function write(name, key, value) record(name .. "." .. key .. "=" .. tostring(value)) end
    local frame = setmetatable({}, {
      __index = function(_, key)
        record("read " .. key)
        return setmetatable({}, {__newindex = function(_, field, value) write(key, field, value) end})
      end,
      __newindex = function(_, key, value) write("frame", key, value) end,
    })
    function Pick(index)
      record("pick " .. index)
      return "slot" .. index
    end
    function Values(table, key)
      assert(table == frame and key == "initial")
      record("values")
      return 31, 37, 41, 43, 47
    end
    local actual, key = Probe(frame, "initial", 11, 13, 17, 19, 23)
    record(actual == frame and "frame" or tostring(actual))
    record(tostring(key))
    return table.concat(trace, ",")
  "#;
  for count in 3..=5 {
    for computed in [false, true] {
      for replaced in [None, Some("frame"), Some("key")] {
        let field_count = count - usize::from(replaced.is_some());
        let destinations = (0..field_count)
          .map(|index| {
            if computed {
              format!("frame[Pick({})].value", index + 1)
            } else if index == 0 {
              "frame[key]".into()
            } else {
              format!("frame.slot{index}.value")
            }
          })
          .chain(replaced.into_iter().map(str::to_owned))
          .collect::<Vec<_>>()
          .join(", ");
        let scalars = ["a", "b", "c", "d", "e"][..count].join(", ");
        for values in [&scalars, "Values(frame, key)"] {
          let sample = format!(
            r#"
            function Probe(frame, key, a, b, c, d, e)
              {destinations} = {values}
              return frame, key
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn recovers_parallel_field_pair_before_call_guard() -> Result<()> {
  let sample = r#"
    function RecordQuota(actor, record, cap)
      record.initialLeft = 0
      record.lastLeft = 0
      local left = actor.GetRemainingQuota(7)
      if cap >= left then return end
      record.initialLeft, record.lastLeft = left, left
      if not Extend(actor, record, cap) then
        Discard(actor, record)
        return
      end
      return record
    end
  "#;
  let exercise = r#"
    local values, trace = {}, {}
    local record = setmetatable({}, {
      __index = values,
      __newindex = function(_, key, value)
        values[key] = value
        trace[#trace + 1] = key .. "=" .. value
      end,
    })
    local actor = { accepts = true }
    function actor.GetRemainingQuota(id)
      assert(id == 7)
      return 160
    end
    function Extend(owner, data, cap)
      assert(owner == actor and data == record and cap == 140)
      assert(data.initialLeft == 160 and data.lastLeft == 160)
      trace[#trace + 1] = "extend"
      return owner.accepts
    end
    function Discard(owner, data)
      assert(owner == actor and data == record)
      trace[#trace + 1] = "discard"
    end
    assert(RecordQuota(actor, record, 140) == record)
    actor.accepts = false
    assert(RecordQuota(actor, record, 140) == nil)
    assert(RecordQuota(actor, record, 160) == nil)
    return table.concat(trace, ",")
  "#;
  let with_local = sample.replace(
    "record.initialLeft, record.lastLeft = left, left",
    "local initial = left\n      record.lastLeft = left\n      record.initialLeft = initial",
  );
  check_executable_roundtrip(sample)?;
  check_executable_roundtrip(&with_local)?;
  check(sample, exercise, &[".initialLeft, "])?;
  check(&with_local, exercise, &[])
}

#[test]
fn scalar_assignment_slots_follow_the_next_allocation() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local source = { first = 17, second = 23 }
    local function mark(event)
      trace[#trace + 1] = event
    end
    local input = setmetatable({}, {__index = function(_, key)
      mark("read:" .. key)
      return source[key]
    end})
    local function store(key, value)
      mark("write:" .. key .. "=" .. tostring(value))
      if key == "second" or key == "Right" then source.first = 91 end
    end
    local output = setmetatable({}, {__newindex = function(_, key, value) store(key, value) end})
    local env = setmetatable({}, {
      __index = function(_, key)
        assert(key == "Check")
        return function(owner, a, b)
          assert(owner == output)
          mark("check:" .. tostring(a) .. "/" .. tostring(b))
        end
      end,
      __newindex = function(_, key, value) store(key, value) end,
    })
    setfenv(Probe, env)
    local a, b, c, d = Probe(output, input, 7, 11)
    mark("return:" .. tostring(a) .. "/" .. tostring(b) .. "/" .. tostring(c) .. "/" .. tostring(d))
    return table.concat(trace, ",")
  "#;
  for (left, right) in [
    ("dst.first", "dst.second"),
    ("Left", "Right"),
    ("leftValue", "rightValue"),
    ("dst.first", "Right"),
    ("dst.first", "dst.first"),
  ] {
    for (first, second) in [
      ("src.first", "src.second"),
      ("left + 1", "right * 2"),
      ("src.first", "right"),
    ] {
      for assignment in [
        format!("{left}, {right} = {first}, {second}"),
        format!("local a, b = {first}, {second}\n{right} = b\n{left} = a"),
      ] {
        let sample = format!(
          r#"
            local leftValue, rightValue = 0, 0
            function Probe(dst, src, left, right)
              if src.first then
                {assignment}
                Check(dst, left, right)
              end
              return leftValue, rightValue, left, right
            end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &[]).with_context(|| sample.clone())?;
      }
    }
  }

  let sample = r#"
    function Probe(dst, src, left, right)
      dst.first, right = left, right
      Check(dst, left, right)
      return 0, 0, left, right
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn retains_captured_receiver_across_consecutive_field_stores() -> Result<()> {
  let sample = r#"
    local styleState = {}
    local preview = {}
    local last
    function SetSelectionState(profile, data, selected)
      styleState = profile
      preview = data
      last = selected
    end
    function LastSelection() return last end
    function ClearSelection(sub, notify)
      local index = GetFieldIndex(sub)
      local item = {}
      local wrapper = {}
      item.index = 0
      item.selectionIndex = 0
      wrapper.entry = item
      local receiver = styleState
      receiver[sub] = 0
      preview[index] = wrapper
      if notify then
        EmitEvent("OPTIONS_SELECTION_CHANGED")
      end
      if FindTableValue(GetTrackedSlots(), index) and last == index then
        last = nil
      end
    end
  "#;
  let exercise = r#"
    local trace, profile, data = {}, {}, {}
    local function observe(target, name)
      return setmetatable({}, {__newindex = function(_, key, value)
        trace[#trace + 1] = name
        target[key] = value
      end})
    end
    function GetFieldIndex(sub) return sub + 1 end
    function GetTrackedSlots() return {8} end
    function FindTableValue(values, index) return values[1] == index end
    function EmitEvent(event)
      assert(event == "OPTIONS_SELECTION_CHANGED")
      assert(profile[7] == 0 and data[8].entry.selectionIndex == 0 and LastSelection() == 8)
      trace[#trace + 1] = "notify"
    end
    local styleState, preview = observe(profile, "styleState"), observe(data, "preview")
    SetSelectionState(styleState, preview, 8)
    ClearSelection(7, true)
    assert(LastSelection() == nil)
    SetSelectionState(styleState, preview, 10)
    ClearSelection(9, false)
    assert(profile[9] == 0 and data[10].entry.index == 0 and LastSelection() == 10)
    return table.concat(trace, ",")
  "#;
  let inline = sample.replace(
    "local receiver = styleState\n      receiver[",
    "styleState[",
  );
  for source in [sample, &inline] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn recovers_the_else_join_after_a_return_in_a_loop() -> Result<()> {
  let sample = r#"
    function ChooseUnit(bytes)
      local factor, index = 1, 1
      while true do
        local value = bytes / factor
        if index >= 4 then
          return value, index
        else
          if value < 1024 then return value, index end
          factor = factor * 1024
          index = index + 1
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local kb, unitsKB = ChooseUnit(2500)
      local gb, unitsGB = ChooseUnit(2048 * 1024 ^ 3)
      local bytes, unitsBytes = ChooseUnit(32)
      assert(kb == 2500 / 1024 and unitsKB == 2)
      assert(gb == 2048 and unitsGB == 4)
      assert(bytes == 32 and unitsBytes == 1)
      return table.concat({unitsKB, unitsGB, unitsBytes}, "/")
    "#,
    &["while true do", "else\n"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_combines_iterator_rebindings_with_a_scope_exit() -> Result<()> {
  let sample = r#"
    local function title() return "title" end
    local function measure() return "measure" end
    local function count() return Count() end
    Entries = {}
    local labels = {TITLE = title, MEASURE = measure}
    local rows = LoadRows()
    for _, row in ipairs(rows) do
      local key = row.key or ""
      if row.id ~= "" and key ~= "" then Entries[row.id] = key end
    end
    local prefix = "first"
    local suffix = "second"
    local max = 202
    local step = 5
    local wait = 10
    local path = "debug"
    local target = Entries
    local pending
    local callbacks = {Ready = CheckReady, Count = count}
    local messages
    messages = {}
    do
      local rows = LoadRows()
      for _, row in ipairs(rows) do
        local kind = row.kind or ""
        local gate = row.gate or ""
        table.insert(messages, {
          id = row.id,
          hasKind = kind ~= "",
          kind = kind ~= "" and kind or nil,
          test = gate ~= "" and callbacks[gate] or nil,
        })
      end
    end
    local notes = {}
    local flags = {}
    local first, last = nil
    local ready = false
    function Snapshot()
      return target, max, step, wait, path, messages, notes, flags, first, last, ready, pending, prefix, suffix
    end
    local previous, latest = nil
    local function difference(a, b) return a - b end
    function Record(value)
      local saved = latest
      previous = saved
      latest = value
      pending = value
    end
    function Difference() return difference(latest, previous) end
  "#;
  let setup = r#"
    local loads = 0
    function LoadRows()
      loads = loads + 1
      if loads == 1 then return {{id = "title", key = "TITLE"}, {id = "empty"}} end
      assert(loads == 2)
      return {{id = "t1", kind = "currency", gate = "Ready"}, {id = "t2", gate = "Count"}}
    end
    function CheckReady() return true end
    function Count() return 202 end
  "#;
  let exercise = r#"
    local entries, maximum, step, delay, path, messages, notes, flags, first, last, ready, pending, prefix, suffix = Snapshot()
    assert(entries.title == "TITLE" and entries.empty == nil)
    assert(maximum == 202 and step == 5 and delay == 10 and path == "debug")
    assert(prefix == "first" and suffix == "second" and not ready)
    assert(first == nil and last == nil and pending == nil and #notes == 0 and #flags == 0)
    assert(#messages == 2 and messages[1].kind == "currency" and messages[1].test())
    assert(not messages[2].hasKind and messages[2].test() == 202)
    Record(12)
    Record(20)
    assert(Difference() == 8 and select(12, Snapshot()) == 20)
    return tostring(Difference())
  "#;
  let lua = Lua::new();
  let bytes = lua.load(sample).into_function()?.dump(true);
  let original = Chunk::decode(&bytes)?;
  let rebuilt = solve_roundtrip(&original, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(rebuilt.source)?;
  assert!(rebuilt.solved, "{source}");
  compare_executable(&original.main, &rebuilt.compiled.main, &source);
  let run_after_setup = |code: &[u8]| -> Result<String> {
    let lua = Lua::new();
    lua.load(setup).exec()?;
    lua.load(code).exec()?;
    Ok(lua.load(exercise).eval()?)
  };
  assert_eq!(
    run_after_setup(&bytes)?,
    run_after_setup(source.as_bytes())?
  );
  Ok(())
}

#[test]
fn ends_local_scope_before_reusing_iterator_slots() -> Result<()> {
  let sample = r#"
    function CheckGroups(groups, report)
      local found = nil
      do
        local needle = ReadNeedle()
        ObserveNeedle(needle)
        local result = ReadResult(needle)
        for key, group in pairs(groups) do
          for _, value in pairs(group) do
            if value == needle then
              found = key
              break
            end
          end
        end
        if found then report(found, result) end
      end
      found = false
      for _, group in pairs(groups) do
        for _, _ in pairs(group) do found = true end
      end
      return found
    end

    function CheckLimit(values, emit)
      local count = 0
      do
        local needle = ReadNeedle()
        for i = 1, #values do
          if values[i] == needle then count = count + 1 end
        end
        if count > 0 then emit(needle, count) end
      end
      for i = 1, #values do
        if values[i] ~= 0 then count = count + 1 end
      end
      return count
    end
  "#;
  check(
    sample,
    r#"
      local events, reports = {}, {}
      function ReadNeedle()
        events[#events + 1] = "read"
        return 7
      end
      function ObserveNeedle(value) events[#events + 1] = "observe:" .. value end
      function ReadResult(value)
        events[#events + 1] = "result:" .. value
        return "selected"
      end
      local function report(key, result) reports[#reports + 1] = key .. ":" .. result end
      assert(CheckGroups({ari = {7}}, report))
      assert(CheckGroups({bo = {3}}, report))
      assert(not CheckGroups({empty = {}}, report))
      assert(CheckLimit({7, 0, 7, 2}, report) == 5)
      assert(table.concat(reports, ",") == "ari:selected,7:2")
      return table.concat(events, ",")
    "#,
    &["\n  do\n", "ObserveNeedle("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_capture_when_a_later_loop_reuses_the_slot() -> Result<()> {
  check(
    r#"
      function KeepCapture(values)
        local read
        do
          local needle = ReadNeedle()
          for _, value in ipairs(values) do
            if value == needle then
              read = function() return needle end
              break
            end
          end
        end
        for i = 1, #values do values[i] = values[i] + 1 end
        return read
      end
    "#,
    r#"
      local nextNeedle = 7
      function ReadNeedle() return nextNeedle end
      local values = {2, 7, 9}
      local first = assert(KeepCapture(values))
      nextNeedle = 3
      local second = assert(KeepCapture(values))
      assert(not KeepCapture({0}))
      assert(first() == 7 and second() == 3 and values[2] == 9)
      return table.concat({first(), second(), values[2]}, "/")
    "#,
    &[],
  )
}

#[test]
fn keeps_a_computed_store_key_below_the_next_assignment() -> Result<()> {
  let sample = r#"
    function Update(slots, owner)
      local item = Fetch(owner)
      local offset = GetOffset(item.kind, item.style)
      slots[offset] = item.value
      slots[Indices.sample] = 0
    end
  "#;
  let exercise = r#"
    local trace = {}
    local item = {kind = 5, style = 8, value = 13}
    function Fetch(owner)
      assert(owner == "Ari")
      trace[#trace + 1] = "item"
      return setmetatable({}, {__index = function(_, key)
        trace[#trace + 1] = key
        return item[key]
      end})
    end
    function GetOffset(kind, style)
      trace[#trace + 1] = "offset"
      return kind + style
    end
    Indices = setmetatable({}, {__index = function(_, key)
      assert(key == "sample")
      trace[#trace + 1] = "index"
      return 21
    end})
    local slots = setmetatable({}, {__newindex = function(target, key, value)
      trace[#trace + 1] = "store" .. key
      rawset(target, key, value)
    end})
    Update(slots, "Ari")
    assert(slots[13] == 13 and slots[21] == 0)
    assert(table.concat(trace, ",") == "item,kind,style,offset,value,store13,index,store21")
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_computed_store_key_below_a_short_circuit_assignment() -> Result<()> {
  let sample = r#"
    local styleState = {}
    function SetStyle(value) styleState = value end
    function UpdateItemOffset(position, item)
      local activeMember = GetActiveMember()
      if not activeMember then return end
      local receiver = styleState
      local key = GetStyleSlot(item.partition, item.detail)
      receiver[key] = item.styleId
      receiver[STYLE_FIELDS.ITEM_OFFSET] = position.offset or 0
    end
  "#;
  let exercise = r#"
    local current, rawPosition
    local trace = {}
    function GetActiveMember() return current end
    function GetStyleSlot(sub, detail)
      trace[#trace + 1] = "key"
      return sub + detail
    end
    local slots = setmetatable({}, {__newindex = function(_, key, value)
      trace[#trace + 1] = key .. "=" .. value
    end})
    local position = setmetatable({}, {__index = function(_, key)
      assert(key == "offset")
      trace[#trace + 1] = "position"
      return rawPosition
    end})
    STYLE_FIELDS = setmetatable({}, {__index = function(_, key)
      assert(key == "ITEM_OFFSET")
      trace[#trace + 1] = "position-key"
      return "slot"
    end})
    local item = {partition = 10, detail = 2, styleId = 31}
    SetStyle(slots)
    UpdateItemOffset(position, item)
    assert(#trace == 0)
    current, rawPosition = {}, 4
    UpdateItemOffset(position, item)
    rawPosition = nil
    UpdateItemOffset(position, item)
    local expected = "key,12=31,position-key,position,slot=4,key,12=31,position-key,position,slot=0"
    assert(table.concat(trace, ",") == expected)
    return expected
  "#;
  let inline = sample.replace(
    "local key = GetStyleSlot(item.partition, item.detail)\n      receiver[key]",
    "receiver[GetStyleSlot(item.partition, item.detail)]",
  );
  for source in [sample, &inline] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn keeps_a_nil_local_below_an_upvalue_write_and_call() -> Result<()> {
  let sample = r#"
    local busy = false
    function InitProfile()
      local member = GetActiveMember()
      if not member then return end
      local manager = GetFaceLiftManager()
      if not manager then return end
      local reserved
      busy = true
      local profile = member.GetRepresentID()
      Refresh(profile)
      busy = false
      return profile
    end
    function IsBusy() return busy end
  "#;
  let exercise = r#"
    local member, manager
    local styleState = {}
    local trace = {}
    function GetActiveMember()
      assert(not IsBusy())
      trace[#trace + 1] = "member"
      return member
    end
    function GetFaceLiftManager()
      assert(not IsBusy())
      trace[#trace + 1] = "manager"
      return manager
    end
    function Refresh(profile)
      assert(profile == styleState and IsBusy())
      trace[#trace + 1] = "refresh"
    end
    assert(InitProfile() == nil)
    member = {GetRepresentID = function()
      assert(IsBusy())
      trace[#trace + 1] = "styleState"
      return styleState
    end}
    assert(InitProfile() == nil)
    manager = {}
    assert(InitProfile() == styleState and not IsBusy())
    local result = table.concat(trace, ",")
    assert(result == "member,member,manager,member,manager,styleState,refresh")
    return result
  "#;
  let without_reservation = sample.replace("      local reserved\n", "");
  for source in [sample, &without_reservation] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn preserves_implicit_nil_locals_across_a_parameter_guard() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = tostring(value) end
    local function probe(key)
      record(key)
      return 31, "second"
    end
    local function collect(...)
      record(select('#', ...))
      for i = 1, select('#', ...) do record(select(i, ...)) end
    end
    for _, ready in ipairs({false, true}) do
      for _, flag in ipairs({false, true}) do
        for _, override in ipairs({false, true}) do
          collect(Visit(ready, flag, override, probe, record))
        end
      end
    end
    return table.concat(trace, ",")
  "#;
  for guard in [
    "not ready",
    "flag == false",
    "not ready or not flag",
    "not ready and flag",
    "(not ready or not flag) and not override",
  ] {
    for (declaration, target) in [
      ("", "local result"),
      ("local result", "result"),
      ("local spare, result", "result"),
    ] {
      let sample = format!(
        "function Visit(ready, flag, override, probe, record)
           {declaration}
           if {guard} then return nil, nil end
           {target} = probe('after')
           record(result)
           return result
         end"
      );
      check_executable_roundtrip(&sample)?;
      check(&sample, exercise, &[])?;
    }
  }
  let branch_initializes_local = r#"
    function Visit(ready, flag, override, probe, record)
      local spare, result
      if ready and flag then
        local marker
        marker, result = probe("then")
        record(marker)
      else
        result = probe("else")
      end
      return result
    end
  "#;
  check_executable_roundtrip(branch_initializes_local)?;
  check(branch_initializes_local, exercise, &[])
}

#[test]
fn solver_releases_guarded_entry_locals_before_a_single_result_call() -> Result<()> {
  let sample = r#"
    function Visit(ready, label, probe, record)
      do
        local spare, result
        if not ready then return nil end
        record(label)
      end
      local next_result = probe("outside")
      return next_result
    end
  "#;
  let exercise = r#"
    local events = {}
    local function record(value) events[#events + 1] = value end
    local function probe(key) record(key); return "first", "unused" end
    assert(select('#', Visit(false, "skip", probe, record)) == 1)
    local value, extra = Visit(true, "ready", probe, record)
    assert(value == "first" and extra == nil)
    return table.concat(events, ",")
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn keeps_an_entry_local_assigned_after_a_returning_guard() -> Result<()> {
  let sample = r#"
    function OnShow()
      local frame
      if IsActive() then return end
      frame = Windows.OpenPanelView("Queue")
      frame:SelectPage("Enter")
      RequestEntries()
    end
  "#;
  let exercise = r#"
    local frame
    local trace = {}
    function IsActive() return frame ~= nil end
    Windows = {OpenPanelView = function(name)
      assert(name == "Queue" and not frame)
      trace[#trace + 1] = "open"
      frame = {SelectPage = function(self, page)
        assert(self == frame and page == "Enter")
        trace[#trace + 1] = "select"
      end}
      return frame
    end}
    function RequestEntries() trace[#trace + 1] = "request" end
    OnShow()
    OnShow()
    local outcome = table.concat(trace, ",")
    assert(outcome == "open,select,request")
    return outcome
  "#;
  let later = sample
    .replace("      local frame\n", "")
    .replace("      frame = Windows", "      local frame = Windows");
  for source in [sample, &later] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn generated_nil_declarations_roundtrip_with_register_reuse() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(name, value)
      trace[#trace + 1] = name
      return value
    end
    local function view(enabled)
      local function load(value) return enabled and value + 11 or nil end
      return setmetatable({
        Open = function(value) return record('function:' .. value, load(value)) end,
        Load = function(_, value) return record('method:' .. value, load(value)) end,
        Offset = function(_, value) return record('offset method:' .. value, value + 40) end,
      }, {__index = function(_, key)
        if key == 'enabled' then return record('enabled', enabled) end
        if key == 'offset' then return record('offset field', 30) end
        error(key)
      end})
    end
    function Open(panel, value)
      return record('global:' .. value, panel.enabled and value + 9 or nil)
    end
    if SetFactory then
      SetFactory({Open = function(panel, value)
        return record('upvalue:' .. value, panel.enabled and value + 8 or nil)
      end})
    end
    function Use(value) record('use:' .. tostring(value)) end
    function Final(value)
      return record('final:' .. value, value * 2), nil, value * 3
    end
    local function summarize(...)
      local n, fields = select('#', ...), {}
      for index = 1, n do fields[index] = tostring(select(index, ...)) end
      return n .. ':' .. table.concat(fields, ',')
    end
    local first = summarize(Step(view(false), 2))
    local second = summarize(Step(view(true), 7))
    return first .. '|' .. second .. '|' .. table.concat(trace, ',')
  "#;
  let initializers = [
    ("", "Open(view, value)"),
    ("", "view.Open(value)"),
    ("", "view:Load(value)"),
    (
      "local factory = {}\n    function SetFactory(value) factory = value end",
      "factory.Open(view, value)",
    ),
    ("", "view.enabled"),
    ("", "value + 3"),
  ];
  for (setup, init) in initializers {
    let declarations = ["local saved", "local saved, spare"];
    for declaration in ["", declarations[0], declarations[1]] {
      for body in [
        format!("{declaration}\n      local data = {init}\n      if not data then return end\n      return data"),
        format!("do\n        {declaration}\n        local data = {init}\n        if not data then return end\n        Use(data)\n      end\n      return Final(value)"),
      ] {
        let source = format!("{setup}\n    function Step(view, value)\n      {body}\n    end");
        check_executable_roundtrip(&source)?;
        check(&source, exercise, &[]).with_context(|| source.clone())?;
      }
    }
    for declaration in declarations {
      for (before, after) in [(declaration, ""), ("", declaration)] {
        for assignment in ["view.offset", "view:Offset(value)"] {
          let source = format!(
            r#"
    {setup}
    function Step(view, value)
      {before}
      local data = {init}
      if not data then return end
      {after}
      saved = {assignment}
      return saved, data
    end
  "#
          );
          check_executable_roundtrip(&source)?;
          check(&source, exercise, &[]).with_context(|| source.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn keeps_nil_arguments_in_a_call_before_return_slot_reuse() -> Result<()> {
  let sample = r#"
    local baseX, baseY, limit = 3, 5, 16
    function Measure(px, py, scale)
      local x, y = Map.Convert(px, py, nil, nil, scale)
      local dx = math.abs(x - baseX)
      local dy = math.abs(y - baseY)
      local distance = dx ^ 2 + dy ^ 2
      return distance <= limit, distance
    end
  "#;
  let exercise = r#"
    local trace = {}
    Map = {Convert = function(...)
      assert(select('#', ...) == 5)
      local x, y, ox, oy, scale = ...
      assert(ox == nil and oy == nil)
      trace[#trace + 1] = x .. ':' .. y .. ':' .. scale
      return x * scale, y * scale
    end}
    local first, near = Measure(3, 5, 1)
    local second, far = Measure(5, 5, 2)
    assert(first and near == 0 and not second and far == 74)
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn keeps_an_arithmetic_update_below_its_call_operands() -> Result<()> {
  let sample = r#"
    local step = 3
    function Adjust(view, target, offsets, key)
      local width, height = view:bounds()
      width = Round(width / step) * step
      target = width + offsets[key]
      local entry = view:find()
      if entry == nil then return end
      Report(target, height, entry)
    end
  "#;
  let literal = sample
    .replace("local step = 3", "")
    .replace(" / step) * step", " / 3) * 3");
  let exercise = r#"
    local trace, found = {}, true
    function Round(value)
      trace[#trace + 1] = "round"
      return math.floor(value + 0.5)
    end
    function Report(value, height, entry)
      assert(value == 13 and height == 5 and entry == "entry")
      trace[#trace + 1] = "report"
    end
    local view = {
      bounds = function() trace[#trace + 1] = "bounds"; return 8, 5 end,
      find = function() trace[#trace + 1] = "find"; if found then return "entry" end end,
    }
    local offsets = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return 4
    end})
    Adjust(view, -1, offsets, "offset")
    found = false
    Adjust(view, -1, offsets, "offset")
    return table.concat(trace, ',')
  "#;
  for variant in [sample, &literal] {
    check_executable_roundtrip(variant)?;
    check(variant, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn keeps_a_call_result_copied_before_field_arithmetic() -> Result<()> {
  let sample = r#"
    local minH, padding = 96, 32
    function Resize(frame, delta, apply)
      if IsRemoteViewEnabled() then return end
      if not apply then
        local height = frame.originalHeight + delta
        local width, maxHeight = Desktop.GetViewportSize()
        height = math.max(minH, math.min(height, maxHeight - frame:GetAbsoluteY() - padding))
        delta = height - frame.originalHeight
        Resize(frame, delta, true)
      else
        frame:SetHeight(frame.originalHeight + delta)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local blocked = false
    function IsRemoteViewEnabled() return blocked end
    Desktop = {GetViewportSize = function()
      trace[#trace + 1] = 'size'
      return 1920, 200
    end}
    local frame = setmetatable({
      GetAbsoluteY = function() trace[#trace + 1] = 'position'; return 20 end,
      SetHeight = function(self, height) trace[#trace + 1] = 'height:' .. height end,
    }, {__index = function(_, key)
      assert(key == 'originalHeight')
      trace[#trace + 1] = 'original'
      return 120
    end})
    Resize(frame, 80, false)
    blocked = true
    Resize(frame, 90, false)
    local outcome = table.concat(trace, ',')
    assert(outcome == 'original,size,position,original,original,height:148')
    return outcome
  "#;
  let inline = sample
    .replace("        height = math.max", "        delta = math.max")
    .replace("))\n        delta = height -", ")) -");
  for source in [sample, &inline] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn generated_call_assignments_roundtrip_across_arithmetic_operands() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(name, value)
      trace[#trace + 1] = name
      return value
    end
    local layout = setmetatable({}, {__index = function(_, key)
      assert(key == 'offset')
      return record('layout offset', 5)
    end})
    local panel = setmetatable({
      GetValue = function(_, input) return record('value:' .. input, input + 7) end,
      GetSize = function(_, input) return record('size:' .. input, input + 9), nil, 10 end,
      GetOffset = function() return record('offset method', 3) end,
    }, {__index = function(_, key)
      if key == 'start' then return record('start', 12) end
      if key == 'offset' then return record('offset field', 6) end
      if key == 'layout' then return record('layout', layout) end
      error(key)
    end})
    setmetatable(_G, {__index = function(_, key)
      assert(key == 'Offset')
      return record('global offset', 4)
    end})
    local function summarize(...)
      local values = {n = select('#', ...), ...}
      local fields = {tostring(values.n)}
      for index = 1, values.n do fields[#fields + 1] = tostring(values[index]) end
      return table.concat(fields, '/')
    end
    local first = summarize(Step(panel, 1))
    local second = summarize(Step(panel, 7))
    return first .. '|' .. second .. '|' .. table.concat(trace, ',')
  "#;
  let assignments = [
    ("saved = panel:GetValue(saved)", "saved", ""),
    (
      "local padding = 0\n      saved, padding = panel:GetSize(saved)",
      "saved",
      "",
    ),
    (
      "local middle, depth = 0, 1\n      saved, middle, depth = panel:GetSize(saved)",
      "saved",
      ", middle, depth",
    ),
    ("", "panel:GetValue(saved)", ""),
  ];
  let operands = [
    "panel.offset",
    "panel.layout.offset",
    "Offset",
    "offset",
    "panel:GetOffset()",
    "2",
    "-panel.offset",
    "(panel.offset + 2)",
  ];
  for (assignment, selected, additional_results) in assignments {
    for other in operands {
      for (left, right) in [(selected, other), (other, selected)] {
        for (target, result) in [("value", "value"), ("local result", "result")] {
          let sample = format!(
            r#"
    local offset = 4
    function Step(panel, value)
      local saved = panel.start + value
      {assignment}
      {target} = {left} - {right}
      return {result}{additional_results}
    end
  "#
          );
          check_executable_roundtrip(&sample)?;
          check(&sample, exercise, &[]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn keeps_a_call_before_the_first_reference_to_a_direct_field_key() -> Result<()> {
  let sample = r#"
    function UpdateBody(result, index)
      if index <= 0 then return end
      local body = GetBody(index)
      result.payload = body
    end
  "#;
  let exercise = r#"
    local trace = {}
    function GetBody(index)
      trace[#trace + 1] = "fetch:" .. index
      return 13
    end
    local result = setmetatable({}, {__newindex = function(target, key, value)
      trace[#trace + 1] = "store:" .. key .. "=" .. value
      rawset(target, key, value)
    end})
    UpdateBody(result, 0)
    UpdateBody(result, 7)
    assert(result.payload == 13)
    local calls = table.concat(trace, ",")
    assert(calls == "fetch:7,store:payload=13")
    return calls
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn folds_a_global_callback_receiver_with_a_loaded_field_key() -> Result<()> {
  let numbers = (200..460)
    .map(|n| n.to_string())
    .collect::<Vec<_>>()
    .join(", ");
  let sample = format!(
    r#"
      Handlers = {{}}
      local credits = {{{numbers}}}
      local resultValues = {{function() return 9 end}}
      function Handlers.GetCredit() return credits[3] end
      function Handlers.GetBonus() return credits[4] + resultValues[1]() end
      function Handlers.Next() return 71 end
      local last = 5
      function Handlers.Last() return last end
    "#
  );
  check(
    &sample,
    r#"
      assert(Handlers.GetCredit() == 202 and Handlers.GetBonus() == 212)
      assert(Handlers.Next() == 71 and Handlers.Last() == 5)
      return "ok"
    "#,
    &[
      "function Handlers.GetCredit(",
      "function Handlers.GetBonus(",
    ],
  )?;
  check_executable_roundtrip(&sample)
}

#[test]
fn generated_record_literals_and_field_stores_roundtrip() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(event, value)
      trace[#trace + 1] = event
      return value
    end
    setmetatable(_G, {__index = function(_, key)
      assert(key == 'Default')
      return record('global', 13)
    end})
    function SelectKey(input) return record('key:' .. input.key, input.key) end
    function Build(input) return record('build:' .. input.value, input.value * 2), nil, 61 end
    function Element(input) return record('list:' .. input.value, input.value * 3), nil, 62 end
    function Tail(input) return record('tail:' .. input.value, input.value + 7) end
    function Finish(value)
      if type(value) == 'table' then value = value.value end
      return record('finish:' .. value, value + 1), nil
    end
    local function input(key, value)
      return setmetatable({key = key, count = 2}, {__index = function(_, field)
        assert(field == 'value')
        return record('field:' .. value, value)
      end})
    end
    local function describe(...)
      local items = {}
      for index = 1, select('#', ...) do
        local value = select(index, ...)
        if type(value) == 'table' then
          local fields = {}
          for key, field in pairs(value) do fields[#fields + 1] = key .. '=' .. field end
          items[index] = table.concat(fields, ',')
        else
          items[index] = tostring(value)
        end
      end
      return #items .. ':' .. table.concat(items, '/')
    end
    local numeric = describe(Step(input(1, 5)))
    local named = describe(Step(input('ready', 7)))
    return numeric .. '|' .. named .. '|' .. table.concat(trace, ',')
  "#;
  let check_constructor = |setup: &str, initialization: &str, consume: &str| {
    let sample = format!(
      "{setup}\n    function Step(input)\n      {initialization}\n      {consume}\n    end"
    );
    check_executable_roundtrip(&sample)?;
    check(&sample, exercise, &[]).with_context(|| sample.clone())
  };
  let fields = [
    ("ready", ".ready"),
    ("[1]", "[1]"),
    ("[SelectKey(input)]", "[SelectKey(input)]"),
  ];
  let initializers = [
    ("", "Default"),
    ("local preset = 19", "preset"),
    ("", "input.value"),
    ("", "Build(input)"),
  ];
  for (literal_key, store_key) in fields {
    for (setup, value) in initializers {
      for element in ["", "Element(input)"] {
        let separator = if element.is_empty() { "" } else { ", " };
        let literal = format!("local result = {{{element}{separator}{literal_key} = {value}}}");
        let stores = format!("local result = {{{element}}}\n      result{store_key} = {value}");
        let scoped = format!("do\n      {stores}\n      end");
        for (initialization, consumers) in [
          (
            &literal,
            &[
              "return input.value",
              "return result[1], result.ready",
              "return result",
            ][..],
          ),
          (
            &stores,
            &[
              "return input.value",
              "return result[1], result.ready",
              "return result",
            ][..],
          ),
          (&scoped, &["return input.value"][..]),
        ] {
          for consume in consumers {
            check_constructor(setup, initialization, consume)?;
          }
        }
      }
    }
  }
  // The compiler rounds larger record counts and packs list fields in
  // batches of 50. Exercise both sides of those boundaries.
  let returns = ["return input.value", "return result"];
  for count in [0, 1, 7, 8, 15, 16, 17, 18, 31, 32, 33] {
    let mut entries: Vec<_> = (0..count)
      .map(|index| format!("key{index} = {}", index + 101))
      .collect();
    if let Some(last) = entries.last_mut() {
      *last = format!("key{} = Build(input)", count - 1);
    }
    let initial = entries.join(", ");
    for late in 0..=2 {
      let stores: String = (0..late)
        .map(|index| format!("\n      result.extra{index} = Tail(input)"))
        .collect();
      let source = format!("local result = {{{initial}}}{stores}");
      for consume in returns {
        check_constructor("", &source, consume)?;
      }
    }
  }
  for count in [49, 50, 51, 99, 100, 101] {
    let entries = (101..101 + count)
      .map(|value| value.to_string())
      .collect::<Vec<_>>()
      .join(", ");
    for (literal_key, store_key) in [fields[0], fields[2]] {
      for source in [
        format!("local result = {{{entries}, {literal_key} = Build(input)}}"),
        format!("local result = {{{entries}}}\n      result{store_key} = Build(input)"),
      ] {
        for consume in returns {
          check_constructor("", &source, consume)?;
        }
      }
    }
  }
  for element in ["", "Element(input)"] {
    let stores =
      format!("local result = {{{element}}}\n      result[SelectKey(input)] = Build(input)");
    let scoped = format!("do\n        {stores}\n      end");
    for continuation in [
      "Finish(input)",
      "return Finish(input)",
      "local other = input.value\n      Finish(other)",
      "for index = 1, input.count do Finish(index) end",
    ] {
      for initialization in [&stores, &scoped] {
        check_constructor("", initialization, continuation)?;
      }
    }
  }
  Ok(())
}

#[test]
fn reuses_a_nil_field_operand_slot_for_a_later_local() -> Result<()> {
  let sample = r#"
    function LoadItems(items, handlers, publish)
      for _, item in ipairs(items) do
        if item.display then
          local index = item.index or ""
          local view = {
            hasIndex = index ~= "",
            index = index ~= "" and index or nil,
            visible = item.visible or nil,
          }
          if item.frame > 0 then
            view.frame = item.frame
          end
          local name = item.handler or ""
          if name ~= "" then
            view.handler = handlers[name]
          end
          publish(view)
        end
      end
    end
  "#;
  let exercise = r#"
    local trace, views = {}, {}
    local function item(fields)
      return setmetatable({}, {__index = function(_, key)
        trace[#trace + 1] = key
        return fields[key]
      end})
    end
    local handler = function() return 42 end
    LoadItems({
      item({display = false}),
      item({display = true, frame = 0}),
      item({display = true, index = 0, visible = true, frame = 2, handler = "show"}),
    }, {show = handler}, function(view) views[#views + 1] = view end)
    assert(#views == 2)
    assert(views[1].index == nil and not views[1].hasIndex and views[1].frame == nil)
    assert(views[2].index == 0 and views[2].hasIndex and views[2].frame == 2)
    assert(views[2].visible and views[2].handler == handler)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn scopes_tables_before_a_later_binding_captures_the_same_register() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function IsVisible()
      trace[#trace + 1] = "default"
      return true
    end
    local key = {}
    function ReadItems()
      trace[#trace + 1] = "read"
      return {{group = 1, title = "first", handler = "default"},
              {group = 1, title = "skipped", handler = "missing"},
              {group = 2, title = "second", handler = "missing"}}
    end
    Settings = setmetatable({}, {__index = function(_, field)
      trace[#trace + 1] = field
      return field == "first" and 1 or 2
    end})
    Setup()
    assert(PanelVisible(1) == 42 and PanelVisible(2) == 43 and PanelVisible(key) == nil)
    if OldHandler then assert(OldHandler()) end
    return table.concat(trace, ",")
  "#;
  for escape in ["", "OldHandler = function() return handlers.default() end"] {
    let sample = format!(
      r#"
        function Setup()
          local function DefaultVisible() return IsVisible() end
          local views
          do
            local handlers = {{default = DefaultVisible}}
            views = {{}}
            local group = -1
            local items = ReadItems()
            for _, item in ipairs(items) do
              if group ~= item.group then
                group = item.group
                table.insert(views, {{title = item.title, handler = handlers[item.handler]}})
              end
            end
            table.insert(views, {{title = "default", handler = DefaultVisible}})
            {escape}
          end
          local amounts = {{}}
          local enabled = {{[Settings.first] = true, [Settings.second] = true}}
          local function Visible(view)
            return not view.handler or view.handler()
          end
          amounts[1], amounts[2] = 42, 43
          function PanelVisible(item)
            return enabled[item] and Visible(views[item]) and amounts[item]
          end
        end
      "#
    );
    check(&sample, exercise, &[])?;
    // The escaping-handler variant also exercises CLOSE recovery. Check
    // that it keeps the old table observable after the new captures.
    if escape.is_empty() {
      check_executable_roundtrip(&sample)?;
    }
  }
  Ok(())
}

#[test]
fn closes_a_table_scope_after_its_loop_and_final_consumer() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function read()
      trace[#trace + 1] = 'read'
      return 65, 66, 67
    end
    local function send(value)
      trace[#trace + 1] = 'send:' .. value
      return value + 1
    end
    local function finish(output, joined)
      assert(table.concat(output, ',') == '66,67,68' and joined == 'ABC')
      trace[#trace + 1] = 'finish:' .. joined
      return 'done'
    end
    local status, joined, count = Visit(read, send, finish)
    assert((status == nil or status == 'done') and joined == 'ABC' and count == 3)
    local result = table.concat(trace, ',')
    assert(result == 'read,send:65,send:66,send:67,finish:ABC')
    return tostring(status) .. ':' .. result
  "#;
  let lua = Lua::new();
  for (header, value) in [
    ("index = 1, #snapshot", "snapshot[index]"),
    ("_, item in ipairs(snapshot)", "item"),
  ] {
    for finish in [
      "local status = finish(output, joined); return status, joined, #output",
      "finish(output, joined); return nil, joined, #output",
    ] {
      let sample = format!(
        "function Visit(read, send, finish)
           local output = {{}}
           local joined
           do
             local snapshot = {{read()}}
             for {header} do
               output[#output + 1] = send({value})
             end
             joined = string.char(unpack(snapshot))
           end
           {finish}
         end"
      );
      check_executable_roundtrip(&sample)?;
      check(&sample, exercise, &["do\n    local "])?;
      let chunk = Chunk::decode(&lua.load(&sample).into_function()?.dump(true))?;
      let mut source = Vec::new();
      reconstruct_with_optimization(&chunk, &mut source, OptimizationLevel::Readable)?;
      let source = String::from_utf8(source)?;
      assert!(source.contains("do\n    local "), "{source}");
    }
  }
  Ok(())
}

#[test]
fn closes_an_iterator_local_before_a_later_call_reuses_its_slot() -> Result<()> {
  let sample = r#"
    function Visit(rows, measure)
      local total = 0
      do
        local position
        for index, row in ipairs(rows) do
          for column = 1, #row do
            position = (index - 1) * 2 + column
            total = total + measure(row[column], position)
          end
        end
      end
      local result = measure(total, -1)
      return result
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
      local trace = {}
      local result = Visit({{2, 5}, {}, {7}}, function(value, position)
        trace[#trace + 1] = value .. ':' .. position
        return value + position
      end)
      assert(result == 21)
      local actual = table.concat(trace, ',')
      assert(actual == '2:1,5:2,7:5,22:-1')
      return actual
    "#,
    &[],
  )
}

#[test]
fn separates_successive_frame_lifetimes_in_the_same_registers() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function emit(value, extra)
      if type(value) == 'table' then
        trace[#trace + 1] = 'list:' .. table.concat(value, ':')
      else
        local event = 'emit:' .. value
        trace[#trace + 1] = extra and event .. ':' .. extra or event
        return value + 1
      end
    end
    local function pair(value)
      trace[#trace + 1] = 'encode:' .. table.concat(value, ':')
      return 11, 22
    end
    local encode = setmetatable({pair = function(_, value) return pair(value) end},
      {__call = function(_, value) return pair(value) end})
    local result, count = Build('AB', {8, 9}, emit, encode)
    assert(table.concat(result, ',') == '66,67,9,10' and count == 152)
    local events = table.concat(trace, ',')
    assert(events == 'emit:65,emit:66,list:66:67,emit:8,emit:9,emit:9:8,emit:9:9,' ..
      'encode:66:67:9:10,emit:11,emit:22,list:66:67:9:10')
    return events
  "#;
  for encode in ["encode(result)", "encode:pair(result)"] {
    let sample = format!(
      "function Build(code, ranges, emit, encode)
         local result = {{}}
         do
           local scratch = {{string.byte(code, 1, #code)}}
           for index = 1, #scratch do
             result[index] = emit(scratch[index])
           end
         end
         emit(result)
         do
           local first = #result + 1
           for index = 1, #ranges do
             result[first + index - 1] = emit(ranges[index])
           end
           for _, item in ipairs(ranges) do
             emit(result[first], item)
           end
         end
         do
           local left, right = {encode}
           emit(left)
           emit(right)
         end
         emit(result)
         local count = 0
         for _, entry in ipairs(result) do
           count = count + entry
         end
         return result, count
       end"
    );
    check_executable_roundtrip(&sample)?;
    check(&sample, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn releases_an_inner_frame_while_the_outer_binding_is_live() -> Result<()> {
  let sample = r#"
    function Visit(make, observe)
      local count = 0
      do
        local scratch = {make(2)}
        do
          local first, last = make(scratch[1])
          observe(first, last, scratch[2])
        end
        observe(scratch[1])
        count = count + #scratch
      end
      observe(count)
      return count
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
      local trace = {}
      local count = Visit(function(value) return value + 1, value * 10 end,
        function(a, b, c) trace[#trace + 1] = a .. ':' .. tostring(b) .. ':' .. tostring(c) end)
      local result = table.concat(trace, ',')
      assert(count == 2 and result == '4:30:20,3:nil:nil,2:nil:nil')
      return result
    "#,
    &[],
  )
}

#[test]
fn table_scopes_follow_the_next_register_allocation() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function Record(event, value)
      trace[#trace + 1] = event .. ':' .. tostring(value)
      return value, nil, 'tail'
    end
    function Observe(value) Record('observe', value) end
    function Audit(row)
      Record('audit', row.before or row[1])
      setmetatable(row, {__newindex = function(self, key, value)
        Record(key, value)
        rawset(self, key, value)
      end})
    end
    for _, mode in ipairs({false, true, 0}) do
      Other = false
      local result = Run(mode, {}, 7, 'argument')
      Record('result', result == Other)
    end
    return table.concat(trace, ',')
  "#;
  let rounded = (0..17)
    .map(|i| format!("field{i} = {i}"))
    .collect::<Vec<_>>()
    .join(", ");
  for initializer in [
    "".to_owned(),
    "step('first', id), before = step('record', id), step('last', mode)".to_owned(),
    rounded,
  ] {
    for stores in [
      "row.next = not mode",
      "row.next = id; row.other = step('other', mode)",
      "Audit(row); row.next = id",
    ] {
      let setup = format!("local row = {{{initializer}}}; {stores}");
      for scoped in [false, true] {
        let setup = if scoped {
          format!("do {setup} end")
        } else {
          setup.clone()
        };
        for continuation in ["Observe(id)", "return Other", "return step('finish', id)"] {
          let sample = format!(
            "local function step(event, value) return Record(event, value) end\n\
             function Run(mode, source, id, ...)\n{setup}\n{continuation}\nend"
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &[]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  for setup in [
    "local row = {}; row.ready = { id = id, visible = not mode }",
    "do local row = {}; row.ready = { id = id, visible = not mode } end",
    "local row = { step('first', id), ready = step('record', id), step('last', mode) }",
  ] {
    let sample = format!(
      "local function step(event, value) return Record(event, value) end\n\
       function Run(mode, source, id, ...)\n{setup}\n\
       if not Other then Other = {{}} end\nObserve(id)\nend"
    );
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, exercise, &[]).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn keeps_nested_records_in_a_large_table_constructor() -> Result<()> {
  use std::fmt::Write;

  let mut constructor = String::from("{\n");
  let record = |base| {
    format!(
      "{{ base={base}, spread=0, heal=0, healSpread=0, size=10, mode=4, damage=1, healing=1 }}"
    )
  };
  for id in 1..2250 {
    writeln!(
      constructor,
      "[{id}] = {{ {}, {} }},",
      record(id + 3000),
      record(id + 6000)
    )?;
  }
  constructor.push('}');
  let lua = Lua::new();
  for sample in [
    format!("local target = _G\nlocal options = {constructor}\ntarget.generatedOptions = options"),
    format!("local target = _G\ntarget.generatedOptions = {constructor}"),
    format!("generatedOptions = {constructor}"),
  ] {
    let mut original = Chunk::decode(&lua.load(&sample).into_function()?.dump(false))?;
    strip_debug(&mut original.main);
    let foreign = Layout {
      little_endian: !original.layout.little_endian,
      int: 8,
      size_t: 4,
      ..original.layout
    };
    for layout in [original.layout, foreign] {
      let chunk = Chunk::decode(&original.encode(layout)?)?;
      let mut recovered = Vec::new();
      reconstruct(&chunk, &mut recovered)?;
      let mut rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
      strip_debug(&mut rebuilt.main);
      assert!(!recovered.windows(13).any(|text| text == b"__lua_setlist"));
      assert!(
        rebuilt.encode(layout)? == chunk.encode(layout)?,
        "nested constructor changed executable bytecode"
      );
    }
  }
  Ok(())
}

#[test]
fn folds_a_call_with_a_final_closure_before_its_slots_are_captured_later() -> Result<()> {
  let sample = r#"
    function Initialize()
      local function enter()
        Report("entered")
      end
      Register("ready", function() enter() end)
      local modes = {"gallery", "workspace"}
      local current = 1
      return function(index)
        current = index
        return modes[current]
      end
    end
  "#;
  check(
    sample,
    r#"
      local registered, report = nil, nil
      function Register(name, callback)
        assert(name == "ready" and registered == nil)
        registered = callback
      end
      function Report(value) report = value end
      local selectMode = Initialize()
      assert(selectMode(2) == "workspace" and selectMode(1) == "gallery")
      registered()
      assert(report == "entered")
      return report
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn releases_table_arguments_before_declaring_captured_call_results() -> Result<()> {
  let sample = r#"
    function Install(fetch)
      local lookup = fetch("first")
      Cache = setmetatable({}, {
        __index = function(_, key) return lookup[key] end
      })
      local later = fetch("second")
      function ReadLater(key) return later[key] end
      function Replace(value) lookup = value end
    end
  "#;
  let exercise = r#"
    local calls = {}
    local function fetch(name)
      calls[#calls + 1] = name
      return { key = name }, "discarded"
    end
    Install(fetch)
    assert(Cache.key == "first" and ReadLater("key") == "second")
    Replace({key = "updated"})
    assert(Cache.key == "updated" and ReadLater("key") == "second")
    return table.concat(calls, ",")
  "#;
  check(sample, exercise, &["Cache = setmetatable("])?;
  check_executable_roundtrip(sample)
}

#[test]
fn closes_a_call_result_and_preceding_locals_after_their_first_capture() -> Result<()> {
  let sample = r#"
    function Install(provider, load, fallback)
      do
        local current = provider.initial
        local ok, overrides = load()
        if ok then current = overrides.read end
        local options = setmetatable({}, {
          __index = function(_, key) return fallback(key) end
        })
        function Read(key) return current(), options[key] end
      end
      local function decorate(value) return value .. "!" end
      function ReadAgain(key)
        local latest, option = Read(key)
        return decorate(latest) .. option
      end
    end
  "#;
  let exercise = r#"
    local log = {}
    local function call(name, result)
      return function() log[#log + 1] = name; return result end
    end
    local provider = {initial = call("initial", "init")}
    local fallback = function(key) log[#log + 1] = key; return key end
    Install(provider, function() return true, {read = call("override", "value")} end, fallback)
    assert(ReadAgain("one") == "value!one")
    Install(provider, function() return false, {read = false} end, fallback)
    assert(ReadAgain("two") == "init!two")
    return table.concat(log, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_the_local_destination_of_a_returned_choice() -> Result<()> {
  let sample = r#"
    function Stored(row, flag)
      local info = ""
      if flag then Notify(row) end
      info = row.info or ""
      return info
    end

    function Inline(row, flag)
      local info = ""
      if flag then Notify(row) end
      return row.info or ""
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Notify(row)
      trace[#trace + 1] = "notify"
      row.info = "updated"
    end
    local row = setmetatable({}, { __index = function(_, key)
      trace[#trace + 1] = key
      return false
    end })
    for _, run in ipairs({Stored, Inline}) do
      row.info = nil
      assert(run(row, false) == "")
      assert(run(row, true) == "updated")
      row.info = 0
      assert(run(row, false) == 0)
    end
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_negation_that_is_tested_before_its_slot_is_updated() -> Result<()> {
  let sample = r#"
    function ChooseAnd(value, fallback, observe)
      local selected = not value
      selected = selected and fallback
      observe(selected)
      return selected
    end

    function ChooseOr(value, fallback, observe)
      local selected = not value
      selected = selected or fallback
      observe(selected)
      return selected
    end

    function Inline(value, fallback, observe)
      local selected = not value and fallback
      observe(selected)
      return selected
    end
  "#;
  let exercise = r#"
    local marker = {}
    local calls = 0
    local function check_choice(choose, value, fallback, expected)
      local result = choose(value, fallback, function(...)
        assert(select('#', ...) == 1 and (...) == expected)
        calls = calls + 1
      end)
      assert(result == expected)
    end
    for _, choose in ipairs({ChooseAnd, Inline}) do
      check_choice(choose, nil, marker, marker)
      check_choice(choose, false, nil, nil)
      check_choice(choose, 0, marker, false)
    end
    check_choice(ChooseOr, false, marker, true)
    check_choice(ChooseOr, marker, marker, marker)
    check_choice(ChooseOr, marker, false, false)
    return tostring(calls)
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_a_literal_true_choice_with_a_single_result_fallback() -> Result<()> {
  let lua = Lua::new();
  let sample = "function Choose(flag, fallback) return flag and true or fallback() end";
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let jump = |distance: u32| 22 | ((131_071 + distance) << 14);
  for (sense, accepts, rejects) in [(0, "true", "false"), (1, "false", "true")] {
    // Lua 5.1.2 jumps over the fallback to the true load. The bundled
    // compiler emits the literal before the fallback, so supply the older layout.
    let child = &mut chunk.main.children[0];
    child.code = vec![
      abc(26, 0, 0, sense),
      jump(1),
      jump(4),
      abc(0, 2, 1, 0),
      abc(28, 2, 1, 2),
      jump(2),
      abc(2, 2, 0, 1),
      abc(2, 2, 1, 0),
      abc(30, 2, 2, 0),
      abc(30, 0, 1, 0),
    ];
    let exercise = format!(
      r#"
      local calls = 0
      local marker = {{}}
      local function fallback(value)
        return function()
          calls = calls + 1
          return value, "extra"
        end
      end
      assert(Choose({accepts}, fallback(marker)) == true and calls == 0)
      assert(Choose({rejects}, fallback(marker)) == marker)
      assert(Choose({rejects}, fallback(false)) == false)
      assert(select('#', Choose({rejects}, fallback(nil))) == 1)
      assert(Choose({rejects}, fallback(nil)) == nil and calls == 4)
      return tostring(calls)
      "#
    );
    let expected = run(&chunk.encode(chunk.layout)?, &exercise)?;
    for layout in [chunk.layout, foreign] {
      let decoded = Chunk::decode(&chunk.encode(layout)?)?;
      let mut recovered = Vec::new();
      reconstruct(&decoded, &mut recovered)?;
      let recovered = String::from_utf8(recovered)?;
      assert!(recovered.contains(" and true or "), "{recovered}");
      assert_eq!(run(recovered.as_bytes(), &exercise)?, expected);
      let mut readable = Vec::new();
      reconstruct_with_optimization(&decoded, &mut readable, OptimizationLevel::Readable)?;
      assert_eq!(run(&readable, &exercise)?, expected);
    }
  }
  Ok(())
}

#[test]
fn callback_call_frames_end_before_later_locals_reuse_their_slots() -> Result<()> {
  let mut sample = String::from(
    r#"
      local Items, Selection
      function Configure(items, selection) Items, Selection = items, selection end
      function BuildMenu(menu, target, choice, mode)
        if mode == "close" then
          Close()
        elseif mode == "other" then
          Other()
        elseif mode == "items" then
          local target = Target(choice)
          local menu = Menu(choice)
    "#,
  );
  for kind in ["material", "special", "general", "remaining"] {
    let declare = if kind == "material" { "local " } else { "" };
    sample.push_str(&format!(
      r#"
          local {kind} = Items.{kind}[Selection.index]
          {declare}title = RenderLabel(Labels.{kind}, #{kind})
          {kind}.title = title
          Callbacks.insert(menu, {{
            title = title,
            disabled = #{kind} == 0,
            action = function() OpenItems(target, {kind}, true) end,
          }})
      "#,
    ));
  }
  sample.push_str("ShowMenu(menu)\nend\nend\n");
  let exercise = r#"
    local trace, result = {}, nil
    local function record(value) trace[#trace + 1] = value end
    function Target(choice) record("target"); return choice + 10 end
    function Menu() record("menu"); return {} end
    function RenderLabel(label, count) return label .. count end
    function ShowMenu(menu) result = menu end
    function Close() record("close") end
    function Other() record("other") end
    function OpenItems(target, items, grouped)
      assert(target == 12 and grouped)
      record(items.title .. ":" .. tostring(items[1]))
    end
    Callbacks = setmetatable({}, {__index = function(_, key)
      record("lookup:" .. key)
      return table[key]
    end})
    Labels = {material = "m", special = "s", general = "g", remaining = "r"}
    local items = {material = {{1}}, special = {{}}, general = {{3}}, remaining = {{4}}}
    Configure(items, {index = 1})
    for _, mode in ipairs({"close", "other", "unknown", "items"}) do
      BuildMenu(nil, nil, 2, mode)
    end
    assert(#result == 4 and result[2].disabled and not result[1].disabled)
    items.material[1][1] = 10
    for i = #result, 1, -1 do result[i].action() end
    return table.concat(trace, ",")
  "#;
  check_solved_roundtrip(&sample, exercise)
}

#[test]
fn generated_callback_factories_keep_inline_and_saved_callables() -> Result<()> {
  let exercise = r#"
    local trace, readers = {}, {}
    local function record(value) trace[#trace + 1] = value end
    local context
    local function register(a, b)
      if b then assert(a == context); record("self") end
      local cb = b or a
      local name, id = cb()
      record("register:" .. tostring(name) .. ":" .. tostring(id))
      return {name = name or "empty"}
    end
    local fields = {Control = {Name = "control"}, ID = 41, Register = register}
    context = setmetatable({}, {__index = function(_, key)
      record("context:" .. key)
      return fields[key]
    end})
    Register = register
    Publisher = setmetatable({}, {__index = function(_, key)
      record("publisher:" .. key)
      return register
    end})
    function Remember(reader)
      record("remember")
      readers[#readers + 1] = type(reader) == "table" and reader.read or reader
    end
    function Result(handle, branch)
      record("result:" .. handle.name .. ":" .. tostring(branch))
      return handle.name
    end
    for _, enabled in ipairs({true, false}) do
      local factory, handle = Setup(context, enabled, register)
      if handle then assert(factory == register and handle.name == "control") end
    end
    for _, read in ipairs(readers) do assert(type(read()) == "string") end
    return table.concat(trace, ",")
  "#;
  let check_setup = |factory: &str, prepare: &str, argument: &str, tail: &str| -> Result<()> {
    let sample = format!(
      r#"
      function Setup(context, enabled, register)
        local control = context.Control
        {prepare}
        local handle = {factory}(function() {argument} end)
        {tail}
      end
      "#,
    );
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, exercise, &["function Setup("]).with_context(|| sample.clone())
  };
  for callable in [
    "Register",
    "Publisher.Register",
    "context:Register",
    "register",
  ] {
    for callback in ["", "return control.Name", "return control.Name, context.ID"] {
      for tail in [
        "Remember(function() return Result(handle) end)",
        "if enabled then Remember(function() return Result(handle, 1) end) else Remember(function() return Result(handle, 2) end) end",
        "Remember({count = 1, read = function() return Result(handle) end})",
      ] {
        check_setup(callable, "", callback, tail)?;
      }
    }
  }
  for callable in ["Register", "Publisher.Register", "register"] {
    let prepare = format!("local factory = {callable}");
    for callback in ["return control.Name", "return control.Name, context.ID"] {
      for returned in ["", "return factory, handle"] {
        let tail = format!("Remember(function() return Result(handle) end)\n{returned}");
        check_setup("factory", &prepare, callback, &tail)?;
      }
    }
  }
  Ok(())
}

#[test]
fn generated_callback_arguments_preserve_evaluation_order_and_result_arity() -> Result<()> {
  let exercise = r#"
    local trace, reader = {}, nil
    local function record(value) trace[#trace + 1] = tostring(value) end
    local control = {Name = "first"}
    local context
    function Make(...)
      record("make")
      for i = 1, select('#', ...) do
        local value = select(i, ...)
        if value == context then record("self")
        elseif type(value) == "function" then record(value())
        else record(value) end
      end
      return 31, 37, 41
    end
    local fields = {Control = control, ID = 53, Make = Make}
    context = setmetatable({}, {__index = function(_, key)
      record("context:" .. key)
      return fields[key]
    end})
    Publisher = setmetatable({}, {__index = function(_, key)
      record("publisher:" .. key)
      return Make
    end})
    function Before(received)
      assert(received == context)
      record("before")
      control.Name = "before"
      return 11, 13
    end
    function After(received)
      assert(received == context)
      record("after")
      control.Name = "after"
      return 17, 19
    end
    function Extra(received)
      assert(received == context)
      record("extra")
      control.Name = "extra"
      return 23, 29
    end
    function Remember(get) reader = get end
    local results = {Register(context)}
    if reader then results = {reader()} end
    record("results:" .. table.concat(results, "/"))
    return table.concat(trace, ",")
  "#;
  for callable in ["Make", "context:Make", "Publisher.Make"] {
    for arguments in [
      "function() return control.Name end, Before(context), context.ID",
      "Before(context), function() return control.Name end, After(context)",
      "Before(context), After(context), function() return control.Name end",
      "function() return control.Name end, function() return context.ID end",
      "function() return control.Name end, Extra(context)",
    ] {
      for (target, tail) in [
        ("", ""),
        ("local result = ", "Remember(function() return result end)"),
        ("local a, b = ", "Remember(function() return a, b end)"),
        ("return ", ""),
      ] {
        let sample = format!(
          r#"
          function Register(context)
            local control = context.Control
            {target}{callable}({arguments})
            {tail}
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Register("]).with_context(|| sample.clone())?;
      }
    }
  }
  Ok(())
}

#[test]
fn keeps_a_guard_local_below_a_call_with_a_captured_argument() -> Result<()> {
  let sample = r#"
    local interval = 6
    local function report(value) Report(value) end
    function Install(value)
      Prepare(value)
      local ready = GetReady()
      if not ready then return end
      Register("ready", interval * 1000, function() report(value) end)
    end
  "#;
  let exercise = r#"
    local ready, trace, pending = false, {}, {}
    function Prepare(value) trace[#trace + 1] = "prepare:" .. value end
    function GetReady() trace[#trace + 1] = "check"; return ready end
    function Register(label, delay, callback)
      trace[#trace + 1] = label .. ":" .. delay
      pending[#pending + 1] = callback
    end
    function Report(value) trace[#trace + 1] = "report:" .. value end
    Install(7)
    ready = true
    Install(11)
    Install(13)
    assert(#pending == 2)
    pending[2]()
    pending[1]()
    return table.concat(trace, ",")
  "#;
  let inline = sample.replace(
    "local ready = GetReady()\n      if not ready then return end",
    "if not GetReady() then return end",
  );
  for source in [sample, inline.as_str()] {
    check_executable_roundtrip(source)?;
    check(source, exercise, &["Register("])?;
  }
  Ok(())
}

#[test]
fn folds_the_field_receiver_before_a_later_capture_of_its_slot() -> Result<()> {
  let sample = r#"
    function Install()
      local shared = Fetch()
      function Directory.Read()
        return shared
      end
      function Directory.Ping()
        return 1
      end
      local later = FetchLater()
      function ReadLater()
        return later
      end
    end
  "#;
  let exercise = r#"
    local trace, receiver = {}, {}
    setmetatable(_G, {__index = function(_, key)
      assert(key == "Directory")
      trace[#trace + 1] = key
      return receiver
    end})
    function Fetch() trace[#trace + 1] = "shared"; return 7 end
    function FetchLater() trace[#trace + 1] = "later"; return 11 end
    Install()
    assert(receiver.Read() == 7 and receiver.Ping() == 1 and ReadLater() == 11)
    local result = table.concat(trace, ",")
    assert(result == "shared,Directory,Directory,later")
    return result
  "#;
  check(sample, exercise, &["function Directory.Read()"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn releases_the_field_guard_before_capturing_a_branch_local() -> Result<()> {
  let sample = r#"
    local state, callbacks
    function Configure(storage, handlers)
      state, callbacks = storage, handlers
    end

    function SelectCell(cell)
      if not cell then return end
      local row, column = cell.row, cell.column
      if not state.selected then
        state.selected = {row = row, column = column}
        callbacks.Refresh()
      else
        local oldRow = state.selected.row
        local oldColumn = state.selected.column
        callbacks.Delay(row, column, function() return oldRow, oldColumn end)
      end
    end
  "#;
  let exercise = r#"
    local current, pending, trace = nil, {}, {}
    local function mark(action) trace[#trace + 1] = action end
    local storage = setmetatable({}, {
      __index = function(_, key)
        assert(key == "selected")
        mark("get")
        return current
      end,
      __newindex = function(_, key, value)
        assert(key == "selected")
        mark("set")
        current = value
      end,
    })
    Configure(storage, {
      Refresh = function() mark("refresh") end,
      Delay = function(row, column, callback)
        mark("delay:" .. row .. ":" .. column)
        pending[#pending + 1] = callback
      end,
    })
    SelectCell(nil)
    SelectCell({row = 2, column = 3})
    SelectCell({row = 4, column = 5})
    current = {row = 6, column = 7}
    SelectCell({row = 8, column = 9})
    current.row = 10
    local a, b = pending[1]()
    local c, d = pending[2]()
    assert(a == 2 and b == 3 and c == 6 and d == 7)
    local result = table.concat(trace, ",")
    assert(result == "get,set,refresh,get,get,get,delay:4:5,get,get,get,delay:8:9")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_terminal_store_separate_from_a_later_capture() -> Result<()> {
  let sample = r#"
    function Handle(first)
      if first then
        if View.ignore then
          View.ignore = nil
          return
        end
        if not View:Enabled() then return end
        local receiver = View
        Queue(function() return receiver end)
      end
    end
  "#;
  let exercise = r#"
    local callbacks, enabled, checks = {}, false, 0
    local original = {ignore = true}
    function original:Enabled()
      assert(self == original)
      checks = checks + 1
      return enabled
    end
    function Queue(callback) callbacks[#callbacks + 1] = callback end
    View = original
    Handle(false)
    assert(original.ignore and checks == 0 and #callbacks == 0)
    Handle(true)
    assert(original.ignore == nil and checks == 0 and #callbacks == 0)
    Handle(true)
    assert(checks == 1 and #callbacks == 0)
    enabled = true
    Handle(true)
    assert(checks == 2 and #callbacks == 1)
    View = {}
    assert(callbacks[1]() == original)
    return checks
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_nil_declaration_before_a_guard_using_lower_locals() -> Result<()> {
  let sample = r#"
    function UpdateMode(mode, count)
      local label = mode
      local line
      if label == "left" then label = "right" end
      local remaining = count
      local steps = 0
      while remaining > 0 do
        remaining = remaining - 1
        steps = steps + 1
      end
      if count > 0 then
        line = Format(label, count, steps)
        Display(line)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Format(label, count, steps)
      assert(count == steps)
      trace[#trace + 1] = "format"
      return label .. ":" .. count
    end
    function Display(line) trace[#trace + 1] = line end
    UpdateMode("left", 0)
    UpdateMode("left", 3)
    UpdateMode("stay", 2)
    local result = table.concat(trace, ",")
    assert(result == "format,right:3,format,stay:2")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_declares_captured_call_results_in_register_order() -> Result<()> {
  let sample = r#"
    local visible, sent = true, true
    function QueueWork(view, mode)
      if not view or not mode then return end
      if not view.locked then
        local left = view:Lookup("left")
        local right = view:Lookup("right")
        local first = view:Lookup("first")
        local second = view:Lookup("second")
        visible = false
        sent = false
        Queue(left, function() return left.name end, false)
        Queue(right, function() return right.name end, false)
        local function reset()
          return first.name, second.name
        end
        Defer(reset)
      end
      view.active = false
    end
  "#;
  let exercise = r#"
    local trace, callbacks = {}, {}
    local function mark(event) trace[#trace + 1] = event end
    local view = {active = true}
    function view:Lookup(name)
      assert(self == view)
      mark(name)
      return {name = name}, "extra result"
    end
    function Queue(item, callback, flag)
      assert(flag == false)
      mark("queue:" .. item.name)
      callbacks[#callbacks + 1] = callback
    end
    function Defer(callback)
      mark("defer")
      callbacks[#callbacks + 1] = callback
    end
    QueueWork(nil, true)
    QueueWork(view, false)
    assert(view.active and #trace == 0)
    QueueWork(view, true)
    assert(not view.active and #callbacks == 3)
    view.locked = true
    QueueWork(view, true)
    local first, second = callbacks[3]()
    assert(first == "first" and second == "second")
    assert(callbacks[2]() == "right" and callbacks[1]() == "left")
    local result = table.concat(trace, ",")
    assert(result == "left,right,first,second,queue:left,queue:right,defer")
    return result
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn solver_keeps_a_negation_inside_its_guarded_update() -> Result<()> {
  let sample = r#"
    function WhenAvailable(row, guest, private)
      local owner = not guest
      local result = owner and row.owner or guest and row.guest
      if result then
        local common = not private
        result = common and row.common or private and row.private
      end
      if result then Commit(result) end
      return result
    end

    function WhenMissing(row, usePreferred, private)
      local result = usePreferred and row.preferred
      if not result then
        local common = not private
        result = common and row.common or private and row.private
      end
      if result then Commit(result) end
      return result
    end
  "#;
  let exercise = r#"
    local trace, committed
    local token = {}
    function Commit(value)
      trace[#trace + 1] = "commit"
      committed = value
    end
    local function check(selectValue, values, flag, private, expected, accesses)
      trace, committed = {}, nil
      local record = setmetatable({}, {__index = function(_, field)
        trace[#trace + 1] = field
        return values[field]
      end})
      assert(selectValue(record, flag, private) == expected)
      assert(committed == (expected or nil))
      assert(table.concat(trace, ",") == accesses)
    end
    check(WhenAvailable, {owner = nil}, nil, false, nil, "owner")
    check(WhenAvailable, {guest = false}, true, true, false, "guest")
    check(WhenAvailable, {owner = "ready", common = 0}, false, nil, 0, "owner,common,commit")
    check(WhenAvailable, {guest = true, private = false}, true, true, false, "guest,private")
    check(WhenAvailable, {owner = true}, nil, nil, nil, "owner,common")
    check(WhenMissing, {preferred = token}, true, false, token, "preferred,commit")
    check(WhenMissing, {preferred = false, private = "ok"}, true, 0, "ok", "preferred,private,commit")
    check(WhenMissing, {common = "fallback"}, nil, nil, "fallback", "common,commit")
    return "checked"
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn reuses_branch_slots_before_declaring_captured_results() -> Result<()> {
  let sample = r#"
    function Configure(device)
      local binding
      if Mode.enabled() then
        local selected, context = Mode.select(device)
        if not selected then
          ReportMissing(device)
          return
        end
        device = selected
        binding = context
      else
        binding = Mode.default(device)
      end
      local width, height = Display.size()
      local panel = CreatePanel()
      panel:resize(width, height)
      panel:callback(function() return device, binding, width, height end)
    end
  "#;
  let literals = sample.replace(
    "local width, height = Display.size()",
    "Remember(device)\n      local width, height = 12, 18",
  );
  let exercise = r#"
    local trace, callbacks, enabled, valid = {}, {}, true, true
    Mode = {
      enabled = function() return enabled end,
      select = function(device) if valid then return device .. "-selected", "primary" end end,
      default = function(device) return device .. "-default" end,
    }
    Display = {size = function() return 12, 18 end}
    function ReportMissing(device) trace[#trace + 1] = "missing:" .. device end
    function Remember(device) trace[#trace + 1] = "remember:" .. device end
    function CreatePanel()
      return {
        resize = function(_, w, h) assert(w == 12 and h == 18) end,
        callback = function(_, fn) callbacks[#callbacks + 1] = fn end,
      }
    end
    Configure("first")
    valid = false
    Configure("second")
    enabled = false
    Configure("third")
    assert(#callbacks == 2)
    for _, callback in ipairs(callbacks) do
      trace[#trace + 1] = table.concat({callback()}, ':')
    end
    return table.concat(trace, ',')
  "#;
  for variant in [sample, &literals] {
    check_executable_roundtrip(variant)?;
    check(variant, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn preserves_outer_declarations_across_a_recursive_closure_scope() -> Result<()> {
  let sample = r#"
    function Install()
      local exports = {}
      local transform, walk, pick, read
      do
        local apply = Preferred or Fallback
        local function bracket(value) return "[" .. value .. "]" end
        local function format(value) return bracket(value * 2) end
        local function applyFormat(value) return apply(format(value)) end
        function transform(value) return applyFormat(value) end
        local function repeatFormat(n)
          if n <= 1 then return format(n) end
          return repeatFormat(n - 1) .. format(n)
        end
        function walk(n) return apply(repeatFormat(n)) end
      end
      exports.transform = transform
      exports.walk = walk
      local config = MakeConfig()
      function pick() return config.key end
      function read() return config.name end
      exports.pick = pick
      exports.read = read
      return exports
    end
  "#;
  let exercise = r#"
    Preferred = function(value) return "preferred:" .. value end
    Fallback = function(value) return "fallback:" .. value end
    local config = {key = 3, name = "first"}
    function MakeConfig() return config end
    local first = Install()
    Preferred = nil
    config = {key = 7, name = "second"}
    local second = Install()
    assert(first.transform(8) == "preferred:[16]")
    assert(first.walk(3) == "preferred:[2][4][6]")
    assert(second.transform(4) == "fallback:[8]")
    assert(second.walk(2) == "fallback:[2][4]")
    config.key = 11
    assert(first.pick() == 3 and first.read() == "first")
    assert(second.pick() == 11 and second.read() == "second")
    return first.walk(4) .. "/" .. second.read()
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_unused_locals_before_field_closures() -> Result<()> {
  let sample = r#"
    function InstallGlobal(prefix)
      Notify(prefix)
      local width, height = 1920, 1080
      function Receiver.describe(value) return prefix .. value end
      function Receiver.greet(value) return prefix .. " hello " .. value end
    end

    local captured = {}
    function InstallCaptured(suffix)
      Notify(suffix)
      local discarded = "unused"
      function captured.describe(value) return value .. suffix end
      return captured
    end
  "#;
  let exercise = r#"
    Receiver = {}
    local events = {}
    function Notify(value) events[#events + 1] = value end
    InstallGlobal("first:")
    local receiver = InstallCaptured(":last")
    assert(Receiver.describe("value") == "first:value")
    assert(Receiver.greet("value") == "first: hello value")
    assert(events[1] == "first:" and events[2] == ":last")
    return receiver.describe("value")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_keeps_field_allocation_above_a_lower_store() -> Result<()> {
  let sample = r#"
    function Install()
      local receiver = {}
      Publish(receiver)
      local unused = 5
      receiver.flag = 17
      function receiver.finish(value) return value + 2 end
      return receiver
    end
  "#;
  let exercise = r#"
    local published
    function Publish(receiver) published = receiver end
    local result = Install()
    assert(result == published and result.flag == 17)
    return tostring(result.finish(result.flag))
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn solver_combines_register_lifetimes_with_capture_scopes() -> Result<()> {
  let sample = r#"
    local style = "row"
    function Populate(panel, list)
      local controller = panel:Lookup("items")
      local unused = false
      panel.selection = {}
      panel.flags = {}
      controller:Clear()
      for group = 1, 2 do
        local rows = list[group]
        if rows then
          local title = controller:Add(style, "title")
          panel.flags[group] = true
          for _, row in ipairs(rows) do
            if row.valid then
              local line = controller:Add(style, "entry")
              function line.report()
                local target = line:Lookup(1)
                if target then return target.count end
              end
              local content = line:Lookup("content")
              content.count = row.count
              content:Show()
              line.group = group
            end
          end
        end
      end
      controller:Finish()
    end
  "#;
  let exercise = r#"
    local controller, events, entries = {}, {}, {}
    local panel = {}
    function panel:Lookup(name)
      assert(self == panel and name == "items")
      return controller
    end
    function controller:Clear()
      assert(self == controller and next(panel.selection) == nil and next(panel.flags) == nil)
      events[#events + 1] = "clear"
    end
    function controller:Add(style, kind)
      assert(self == controller and style == "row")
      events[#events + 1] = kind
      local line, content = {}, {}
      function line:Lookup(key)
        assert(self == line and (key == 1 or key == "content"))
        return content
      end
      function content:Show()
        assert(self == content)
        events[#events + 1] = tostring(self.count)
      end
      if kind == "entry" then entries[#entries + 1] = line end
      return line
    end
    function controller:Finish()
      assert(self == controller)
      events[#events + 1] = "finish"
    end
    Populate(panel, {{{valid = true, count = 6}, {valid = false, count = 9}},
                     {{valid = true, count = 11}}})
    assert(#entries == 2 and panel.flags[1] and panel.flags[2])
    assert(entries[1].report() == 6 and entries[1].group == 1)
    assert(entries[2].report() == 11 and entries[2].group == 2)
    return table.concat(events, ",")
  "#;
  check_solved_roundtrip(sample, exercise)
}

#[test]
fn preserves_an_unread_initializer_before_a_local_function() -> Result<()> {
  let sample = r#"
    function Build()
      Notify()
      local size = 5
      local ignored = 188
      local function convert(value)
        return value + 3
      end
      return size, function(value) return convert(value) end
    end
  "#;
  let exercise = r#"
    local calls = 0
    function Notify() calls = calls + 1 end
    local first, read_first = Build()
    local second, read_second = Build()
    assert(first == 5 and second == 5 and calls == 2)
    assert(read_first(2) == 5 and read_second(10) == 13)
    return tostring(read_first(read_second(10)))
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_call_operand_local_after_assigning_a_comparison() -> Result<()> {
  let direct = r#"
    function Compare(pool, index)
      local changed = false
      if index > 0 then
        local actual = pool.read(index)
        changed = actual ~= pool.expected
        local result = pool.advance(index)
        Record(not result)
      end
      return changed
    end
  "#;
  let method = direct.replace("pool.read(index)", "pool:read(index)");
  let exercise = r#"
    local trace = {}
    local meta = {__eq = function(left, right)
      trace[#trace + 1] = "compare"
      return left.value == right.value
    end}
    local fields = {
      read = function(first, second)
        return setmetatable({value = second or first}, meta)
      end,
      expected = setmetatable({value = 2}, meta),
      advance = function(index) return index == 2 end,
    }
    local pool = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return fields[key]
    end})
    function Record(value) trace[#trace + 1] = tostring(value) end
    assert(Compare(pool, 0) == false)
    assert(Compare(pool, 1) == true)
    assert(Compare(pool, 2) == false)
    return table.concat(trace, ',')
  "#;
  for sample in [direct, &method] {
    check_executable_roundtrip(sample)?;
    check(sample, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn keeps_a_call_result_below_the_nested_comparison_operands() -> Result<()> {
  let sample = r#"
    function Arrive(world, guest)
      local flag = guest.ReadFlag()
      if flag == 0 then
        if guest.division ~= 214 then
          world.Spawn("first")
        else
          world.Spawn("second")
        end
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local flag, division = 1, 213
    local guest = setmetatable({ReadFlag = function()
      trace[#trace + 1] = "flag"
      return flag
    end}, {__index = function(_, key)
      assert(key == "division")
      trace[#trace + 1] = key
      return division
    end})
    local world = {Spawn = function(name) trace[#trace + 1] = name end}
    Arrive(world, guest)
    flag = 0
    Arrive(world, guest)
    division = 214
    Arrive(world, guest)
    local result = table.concat(trace, ",")
    assert(result == "flag,flag,division,first,flag,division,second")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_fixed_method_results_together_before_capturing_them() -> Result<()> {
  let sample = r#"
    function SelectMenu()
      local name = Current:GetName()
      if name == "friend" then
        local x, y = Current:GetAbsolutePosition()
        local width, height = Current:GetSize()
        Remember(function() return x, y, height end)
        return true
      elseif name == "self" then
        local menu = {
          onClose = function() return not IsOpen() end,
          {optionName = Labels.copy, fnAction = CopyAccount(Current.info)},
        }
        Popup(menu)
        return true
      end
    end
  "#;
  let exercise = r#"
    local trace, remembered, menu = {}, nil, nil
    local function record(value) trace[#trace + 1] = value end
    local function window(name, x, y, width, height)
      return setmetatable({info = name}, {__index = function(_, key)
        record("lookup:" .. key)
        if key == "GetName" then return function(self) assert(self.info == name); return name end end
        if key == "GetAbsolutePosition" then return function(self) assert(self.info == name); return x,y end end
        if key == "GetSize" then return function(self) assert(self.info == name); return width,height end end
      end})
    end
    function Remember(fn) record("remember"); remembered = fn end
    function IsOpen() return false end
    function CopyAccount(info) record("copy:" .. info); return function() return info end end
    function Popup(entries) record("popup"); menu = entries end
    Labels = {copy = "Copy"}
    Current = window("friend", 20, 35, 50, 15)
    assert(SelectMenu())
    Current = window("self", 60, 70, 90, 10)
    assert(SelectMenu())
    local x, y, height = remembered()
    assert(x == 20 and y == 35 and height == 15)
    assert(menu.onClose() and menu[1].optionName == "Copy" and menu[1].fnAction() == "self")
    local result = table.concat(trace, ",")
    assert(result == "lookup:GetName,lookup:GetAbsolutePosition,lookup:GetSize,remember,lookup:GetName,copy:self,popup")
    return result
  "#;
  check(sample, exercise, &[":GetAbsolutePosition()", ":GetSize()"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_capture_declarations_with_a_guarded_initializer() -> Result<()> {
  let sample = r#"
    function RegisterRows(rows, labels, register, strings)
      for _, item in ipairs(rows) do
        if item.name and item.name ~= "" then
          local name = item.name
          local key = name:upper()
          local title = labels[key] or "MSG_" .. key
          local update = "UPDATE_" .. key
          register(update, function()
            return key, name, item, title
          end)
          local notice = "MAX_" .. key .. "_NOTIFY"
          if #notice <= 31 then
            local description = strings["STR_CURRENT_" .. key] or item.description or name
            register(notice, function()
              return title, description
            end)
          end
        end
      end
    end
  "#;
  let exercise = r#"
    local trace, callbacks = {}, {}
    local function record(value) trace[#trace + 1] = value end
    local function row(name, description)
      return setmetatable({}, {__index = function(_, key)
        record(name .. ":" .. key)
        if key == "name" then return name end
        if key == "description" then return description end
      end})
    end
    local longName = string.rep("x", 32)
    local rows = {row("", ""), row("medium", "Medium points"), row("large"), row(longName)}
    local labels = setmetatable({LARGE = "Largest"}, {__index = function(_, key) record(key) end})
    RegisterRows(rows, labels, function(event, callback)
      record(event)
      assert(not callbacks[event])
      callbacks[event] = callback
    end, {STR_CURRENT_LARGE = "Large"})
    local key, name, item, label = callbacks.UPDATE_MEDIUM()
    assert(key == "MEDIUM" and name == "medium" and item == rows[2] and label == "MSG_MEDIUM")
    local medium, description = callbacks.MAX_MEDIUM_NOTIFY()
    assert(medium == "MSG_MEDIUM" and description == "Medium points")
    local large, goldName = callbacks.MAX_LARGE_NOTIFY()
    assert(large == "Largest" and goldName == "Large")
    assert(not callbacks.UPDATE_ and not callbacks["MAX_" .. longName:upper() .. "_NOTIFY"])
    return table.concat(trace, ",")
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn distinguishes_a_branch_capture_from_its_guard_temporary() -> Result<()> {
  let sample = r#"
    local maximum = 10
    function Pick(key, window, register)
      if key == "save" then
        local root = window:GetRoot()
        if #Presets and #Presets < maximum then
          local index = #Presets + 1 or 1
          local function callback() root.index = index end
          register(index, nil, nil, callback)
        end
      end
    end

    function KeepGuard(window, register)
      local root = window:GetRoot()
      local index = #Presets
      if index and index < maximum then
        index = index + 1
        local function callback() root.index = index end
        register(index, nil, nil, callback)
      end
      return index
    end
  "#;
  let exercise = r#"
    local root, queued = {}, nil
    local window = {GetRoot = function() return root end}
    local function register(index, first, second, callback)
      assert(index == 3 and first == nil and second == nil)
      queued = callback
    end
    Presets = {"first", "second"}
    Pick("close", window, function() error("unexpected registration") end)
    Pick("save", window, register)
    assert(root.index == nil and queued)
    Presets = {"changed"}
    queued()
    assert(root.index == 3)
    root.index, queued = nil, nil
    Presets = {"first", "second"}
    assert(KeepGuard(window, register) == 3)
    queued()
    assert(root.index == 3)
    return tostring(root.index)
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn keeps_terminal_branch_captures_after_temporary_method_operands() -> Result<()> {
  let terminal = r#"
    function Play(panel, enabled)
      if panel and enabled then
        local handle = panel:Lookup("", "")
        local effect = handle:Lookup("effect")
        effect:Play()
        effect:Show()
        local image = handle:Lookup("image")
        Later(40, function()
          if image then image:Show() end
          if effect then effect:Hide() end
        end)
      end
    end
  "#;
  let nested = r#"
    function PlayNested(panel, enabled)
      if panel and enabled then
        local handle = panel:Lookup("", "")
        local effect = handle:Lookup("effect")
        effect:Play()
        do
          local image = handle:Lookup("image")
          Later(40, function()
            if image then image:Show() end
            if effect then effect:Hide() end
          end)
        end
      end
    end
  "#;
  let sample = format!("{terminal}\n{nested}");
  check(
    &sample,
    r#"
      local trace, pending = {}, {}
      local function panel(label)
        local effect, image, handle, root = {}, {}, {}, {}
        local function record(action) trace[#trace + 1] = label .. ":" .. action end
        function effect:Play() assert(self == effect); record("play") end
        function effect:Show() assert(self == effect); record("effect show") end
        function effect:Hide() assert(self == effect); record("effect hide") end
        function image:Show() assert(self == image); record("image show") end
        function handle:Lookup(name)
          assert(self == handle and (name == "effect" or name == "image"))
          record(name)
          if name == "effect" then return effect end
          return image
        end
        function root:Lookup(path, name)
          assert(self == root and path == "" and name == "")
          return handle
        end
        return root
      end
      function Later(delay, callback)
        assert(delay == 40)
        pending[#pending + 1] = callback
      end
      Play(panel("skipped"), false)
      Play(panel("Ari"), true)
      PlayNested(panel("Bo"), true)
      assert(#pending == 2)
      pending[2]()
      pending[1]()
      local actual = table.concat(trace, ",")
      assert(actual == "Ari:effect,Ari:play,Ari:effect show,Ari:image,Bo:effect,Bo:play,Bo:image,Bo:image show,Bo:effect hide,Ari:image show,Ari:effect hide", actual)
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(&sample)
}

#[test]
fn restores_captures_that_close_inside_branches_and_iterations() -> Result<()> {
  let sample = r#"
    function RememberBranch(enabled)
      if enabled then
        local label = First()
        do
          local inner = Second()
          Remember(function() return label, inner end)
        end
        label = Third()
        do
          local inner = Fourth()
          Remember(function() return label, inner end)
        end
        label = Fifth()
      end
    end

    function RememberNumeric(limit)
      for index = 1, limit do
        local copy = index
        Remember(function() return copy, index end)
      end
    end

    function RememberEach(values)
      for index, value in ipairs(values) do
        local copy = value
        Remember(function() return copy, index end)
      end
    end
  "#;
  check(
    sample,
    r#"
      local pending, trace = {}, {}
      function First() return "initial" end
      function Second() return "inner one" end
      function Third() return "updated" end
      function Fourth() return "inner two" end
      function Fifth() return "final" end
      function Remember(callback) pending[#pending + 1] = callback end
      RememberBranch(false)
      RememberBranch(true)
      RememberNumeric(2)
      RememberEach({"Ari", "Bo"})
      assert(#pending == 6)
      for index = #pending, 1, -1 do
        local first, second = pending[index]()
        trace[#trace + 1] = first .. ":" .. second
      end
      local actual = table.concat(trace, ",")
      assert(actual == "Bo:2,Ari:1,2:2,1:1,final:inner two,final:inner one", actual)
      return actual
    "#,
    &["for ", "do\n      local "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_branch_callbacks_with_nested_closes() -> Result<()> {
  let exercise = r#"
    local pending, calls = {}, 0
    local function present(kind, label, enabled)
      local detail = {label = label, enabled = enabled}
      Present(kind, function() return detail end, function() return 2, 7 end,
        function() calls = calls + 1; return 'unused' end, function(row)
          pending[#pending + 1] = row
        end)
      detail.label = label .. ':edited'
    end
    present(1, 'first', true)
    present(1, 'disabled', false)
    present(1, 'last', true)
    assert(#pending == 3 and pending[2].label == 'disabled:edited')
    present(2, 'sibling', true)
    if pending[4] then assert(pending[4].label == 'sibling:edited') end
    assert(pending[1].a == 2 and pending[1].b == 7)
    assert(pending[3][1].apply() == 'last:edited')
    assert(pending[1][1].apply() == 'first:edited')
    return pending[3][1].apply() .. ':' .. #pending .. ':' .. calls
  "#;
  let lua = Lua::new();
  for sibling in ["", "elseif kind == 2 then sink(make())"] {
    for initializer in ["", "local unused = fetch()", "local unused = 0"] {
      let sample = format!(
        "function Present(kind, make, next_data, fetch, sink)
           if kind == 1 then
             local detail = make()
             if not detail.enabled then
               sink(detail)
             else
               local a, b = next_data()
               {initializer}
               local function action() return detail.label end
               sink({{a = a, b = b, {{apply = function() return action() end}}}})
             end
           {sibling}
           end
         end"
      );
      check_executable_roundtrip(&sample)?;
      check(&sample, exercise, &["local function "])?;
      let optimized = Chunk::decode(&lua.load(&sample).into_function()?.dump(true))?;
      let mut source = Vec::new();
      reconstruct_with_optimization(&optimized, &mut source, OptimizationLevel::Readable)?;
      let source = String::from_utf8(source)?;
      assert!(!source.contains("Cell"), "{source}");
    }
  }
  Ok(())
}

#[test]
fn releases_the_entry_method_receiver_copy_before_branch_captures() -> Result<()> {
  let template = r#"
    function ShowMenu(PARAMETER)
      local name = RECEIVER:GetName()
      if name == "friend" then
        local info = FetchAccount()
        local note = FetchNote(info)
        Remember(function() return info, note end)
        return true
      elseif name == "self" then
        local menu = {
          onClose = function() return not IsOpen() end,
          {optionName = Labels.copy, fnAction = CopyAccount(Current.info)},
        }
        Popup(menu)
        return true
      end
    end
  "#;
  let exercise = r#"
    local trace, alias, captured, menu = {}
    local function record(value) trace[#trace + 1] = value end
    local name = "friend"
    Current = setmetatable({info = "self"}, {__index = function(_, key)
      assert(key == "GetName")
      record("lookup")
      return function(self)
        assert(self == Current)
        record("name:" .. name)
        return name
      end
    end})
    alias = Current
    function FetchAccount() record("fetch"); return "friend" end
    function FetchNote(info) record("note:" .. info); return "remembered" end
    function Remember(fn) record("remember"); captured = fn end
    function IsOpen() record("open"); return true end
    function CopyAccount(info) record(info); return function() return info end end
    function Popup(value) record("popup"); menu = value end
    Labels = {copy = "Copy"}
    assert(ShowMenu(alias) and captured() == "friend")
    assert(select(2, captured()) == "remembered")
    name = "self"
    assert(ShowMenu(alias) and captured() == "friend")
    assert(menu[1].optionName == "Copy" and menu[1].fnAction() == "self" and not menu.onClose())
    local result = table.concat(trace, ",")
    assert(result == "lookup,name:friend,fetch,note:friend,remember,lookup,name:self,self,popup,open")
    return result
  "#;
  for (parameter, receiver) in [("", "Current"), ("window", "window")] {
    let sample = template
      .replace("PARAMETER", parameter)
      .replace("RECEIVER", receiver);
    check(&sample, exercise, &["onClose = function("])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn keeps_captured_locals_inside_their_returning_arms() -> Result<()> {
  let sample = r#"
    function ShowMenu(name)
      if name == "friend" then
        local info = FetchAccount()
        Remember(function() return info end)
        return true
      elseif name == "self" then
        local menu = {
          onClose = function()
            if IsOpen() then return false else return true end
          end,
          {optionName = Labels.copy, fnAction = CopyAccount(Current.info)},
        }
        Popup(menu)
        return true
      end
    end

    function UpdateBeforeReturn(choose)
      local shared = FetchAccount()
      Remember(function() return shared end)
      if choose then
        shared = "updated"
        Observe(function() return shared end)
        return true
      end
      return false
    end
  "#;
  let exercise = r#"
    local trace, menu, remember, observe = {}
    local function record(value) trace[#trace + 1] = value end
    function FetchAccount() record("fetch"); return "friend" end
    function Observe(callback) record("observe"); observe = callback end
    function IsOpen() record("open"); return true end
    function CopyAccount(info)
      record(info)
      return function() return info end
    end
    function Popup(value) record("popup"); menu = value end
    Labels, Current = {copy = "Copy"}, {info = "self"}
    setmetatable(_G, {__index = function(_, key)
      assert(key == "Remember")
      record("lookup")
      return function(callback) record("remember"); remember = callback end
    end})
    assert(ShowMenu("unknown") == nil)
    assert(ShowMenu("friend") and remember() == "friend")
    assert(ShowMenu("self") and remember() == "friend")
    assert(menu[1].optionName == "Copy" and menu[1].fnAction() == "self" and not menu.onClose())
    assert(UpdateBeforeReturn(true) and remember() == "updated" and observe() == "updated")
    local result = table.concat(trace, ",")
    assert(result == "fetch,lookup,remember,self,popup,open,fetch,lookup,remember,observe")
    return result
  "#;
  check(sample, exercise, &["onClose = function("])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_explicit_boolean_writes_distinct_from_a_boolean_expression() -> Result<()> {
  let sample = r#"
    function Eligible(member, limit, allowed)
      if not allowed and limit then
        local score = member.GetScore()
        if score and score >= limit then
          allowed = true
        else
          allowed = false
        end
      end
      return allowed
    end

    function AlreadyFolded(member, limit, allowed)
      if not allowed and limit then
        local score = member.GetScore()
        allowed = not not (score and score >= limit)
      end
      return allowed
    end
  "#;
  let exercise = r#"
    local trace, score = {}, false
    local member = {GetScore = function()
      trace[#trace + 1] = tostring(score)
      return score
    end}
    for _, evaluate in ipairs{Eligible, AlreadyFolded} do
      score = false
      assert(evaluate(member, 4, nil) == false)
      score = 3
      assert(evaluate(member, 4, false) == false)
      score = 4
      assert(evaluate(member, 4, false) == true)
      assert(evaluate(member, 4, true) == true)
      assert(evaluate(member, nil, nil) == nil)
    end
    local result = table.concat(trace, ",")
    assert(result == "false,3,4,false,3,4")
    return result
  "#;
  check(sample, exercise, &[" = false", " = not not ("])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_tested_call_local_after_a_write_to_an_older_local() -> Result<()> {
  let sample = r#"
    function Evaluate(member, task, points)
      if task.task then
        local eligible = IsEligible(member, task.task)
        if eligible then
          points = 1
          if State(task.id) == 2 then points = Gain(task.id) end
        else
          points = 0
        end
      end
      return points
    end
    function EvaluateInline(member, task, points)
      if task.task then
        if IsEligible(member, task.task) then
          points = 1
          if State(task.id) == 2 then points = Gain(task.id) end
        else
          points = 0
        end
      end
      return points
    end
  "#;
  let exercise = r#"
    local trace = {}
    function IsEligible(member, task)
      trace[#trace + 1] = "check:" .. member
      return task == "task" and member == "Ari"
    end
    function State(id)
      trace[#trace + 1] = "state:" .. id
      return id
    end
    function Gain(id)
      trace[#trace + 1] = "gain:" .. id
      return 12
    end
    for _, evaluate in ipairs{Evaluate, EvaluateInline} do
      assert(evaluate("Ari", {task = "task", id = 2}, 8) == 12)
      assert(evaluate("Ari", {task = "task", id = 1}, 8) == 1)
      assert(evaluate("Bo", {task = "task", id = 2}, 8) == 0)
      assert(evaluate("Bo", {}, 8) == 8)
    end
    local result = table.concat(trace, ",")
    local expected = "check:Ari,state:2,gain:2,check:Ari,state:1,check:Bo"
    assert(result == expected .. "," .. expected)
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_unread_local_copies_in_loop_guards() -> Result<()> {
  let sample = r#"
    function Update(bundle, all)
      local previous = 0
      local greatest = 0
      for i = 1, #all do
        if bundle.Ready(i) then
          local item = all[i]
          previous = item
          greatest = i
          bundle:Record(item)
        end
      end
      return greatest
    end
    function FloorAll(actor, rows)
      for i = 1, #rows do
        local left, right = actor.Bounds(rows[i])
        local floor = actor.Floor(rows[i])
        if left < floor or right < floor then
          left = floor
          right = floor
        end
        actor.Report(right)
      end
    end
  "#;
  let exercise = r#"
    local bundle = {values = {}, Ready = function(i) return i ~= 2 end}
    function bundle:Record(item) self.values[#self.values + 1] = item end
    assert(Update(bundle, {7, 8, 9}) == 3)
    FloorAll({
      Bounds = function(n) return n, n + 4 end,
      Floor = function() return 5 end,
      Report = function(n) bundle:Record(n) end,
    }, {1, 6})
    return table.concat(bundle.values, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn marks_unread_generated_bindings_without_shadowing_globals() -> Result<()> {
  let sample = r#"
    function Report(flag)
      if flag then
        local discarded = Trace("discarded")
        Trace(_value2)
      else
        local current = Trace("current")
        Trace(current)
        return current
      end
    end
    function Capture()
      local held = Trace("held")
      return function() return held end
    end
    function Named()
      local unused = Trace("named")
      Trace("done")
    end
  "#;
  let exercise = r#"
    local log = {}
    _value2 = "global"
    function Trace(value)
      log[#log + 1] = value
      return value
    end
    Report(true)
    assert(Report(false) == "current")
    assert(Capture()() == "held")
    return table.concat(log, ",")
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(false);
  let mut named = Vec::new();
  reconstruct(&Chunk::decode(&original)?, &mut named)?;
  assert!(std::str::from_utf8(&named)?.contains("local unused = Trace(\"named\")"));

  let mut chunk = Chunk::decode(&original)?;
  strip_debug(&mut chunk.main);
  let mut output = Vec::new();
  reconstruct(&chunk, &mut output)?;
  let source = std::str::from_utf8(&output)?;
  assert!(
    source.contains("local _value2_2 = Trace(\"discarded\")"),
    "{source}"
  );
  assert!(
    source.contains("local value2 = Trace(\"current\")"),
    "{source}"
  );
  assert!(
    source.contains("local value1 = Trace(\"held\")"),
    "{source}"
  );
  assert_eq!(
    run(&output, exercise)?,
    "discarded,global,current,current,held"
  );
  let compiled = Chunk::decode(&lua.load(&output).into_function()?.dump(true))?;
  compare_executable(&chunk.main, &compiled.main, source);
  Ok(())
}

#[test]
fn keeps_a_nil_reservation_inside_the_branch_that_uses_it() -> Result<()> {
  let sample = r#"
    function Describe(mode, id, flag)
      local output = ""
      if mode == 0 then
        output = "none"
      elseif mode == 1 then
        if id == 0 then
          output = "zero"
        else
          local style
          if flag then
            style = Style.first[id]
            if not style then return "missing one" end
            output = output .. Format(style, id)
          else
            style = Style.second[id]
            if not style then return "missing two" end
            output = output .. Format(style, id)
          end
        end
      end
      return output
    end
  "#;
  let exercise = r#"
    Style = {first = {"first"}, second = {"second"}}
    function Format(label, id) return label .. id end
    assert(Describe(0, 13, true) == "none")
    assert(Describe(1, 0, false) == "zero")
    assert(Describe(1, 2, true) == "missing one")
    assert(Describe(1, 2, false) == "missing two")
    return Describe(1, 1, true) .. "/" .. Describe(1, 1, false)
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn folds_operands_before_scoping_a_captured_result_group() -> Result<()> {
  let sample = r#"
    function OnClick(window)
      local name = window:GetName()
      if name == "close" then
        Close()
      elseif name == "confirm" then
        local record = FindRecord()
        local detail, id = GetService().GetRecord(record)
        local view = GetFrame()
        local x, y = view:GetAbsolutePosition()
        local w = view:GetSize()
        x = x + w / 2
        local function confirm()
          StoreChoice(id, detail)
          Close()
        end
        Show(x, y, confirm)
      end
    end
  "#;
  let exercise = r#"
    local log, callback = {}
    function Close() log[#log + 1] = "closed" end
    function FindRecord() return 23 end
    function GetService()
      return {GetRecord = function(record) return "detail", record + 1 end}
    end
    function GetFrame()
      return {
        GetAbsolutePosition = function() return 3, 7 end,
        GetSize = function() return 4, 8 end,
      }
    end
    function StoreChoice(id, detail) log[#log + 1] = detail .. id end
    function Show(x, y, confirm)
      assert(x == 5 and y == 7)
      callback = confirm
    end
    OnClick({GetName = function() return "confirm" end})
    OnClick({GetName = function() return "close" end})
    callback()
    return table.concat(log, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn groups_open_call_operands_before_reusing_their_slots_for_captured_locals() -> Result<()> {
  let sample = r#"
    function Dispatch(window)
      local name = window:GetName()
      if name == "close" then
        Close()
      elseif name == "confirm" then
        local id = Find(GetId())
        local detail, action = GetService().Query(id)
        local count = GetCount()
        local function confirm()
          Use(detail, action, count)
        end
        Show({action = function() confirm() end})
      end
    end
    function Forward(...)
      return Finish("tail", Relay(First(...)))
    end
  "#;
  let exercise = r##"
    local calls, callback = {}
    local function Find(...)
      assert(select("#", ...) == 3)
      local a, b, c = ...
      assert(a == nil and b == 17 and c == nil)
      return b
    end
    local function GetId() return nil, 17, nil end
    function GetService()
      return {Query = function(id) return "detail", id * 2 end}
    end
    function Close() calls[#calls + 1] = "close" end
    function GetCount() return 9 end
    function Use(detail, action, count)
      calls[#calls + 1] = detail .. ":" .. action .. ":" .. count
    end
    function Show(options) callback = options.action end
    setfenv(Dispatch, setmetatable({}, {__index = function(_, key)
      if key == "Find" or key == "GetId" then
        calls[#calls + 1] = key
        if key == "Find" then return Find end
        return GetId
      end
      return _G[key]
    end}))
    Dispatch({GetName = function() return "confirm" end})
    Dispatch({GetName = function() return "close" end})
    callback()
    function First(...) return ... end
    function Relay(...) return ... end
    function Finish(label, ...)
      assert(label == "tail" and select("#", ...) == 3)
      local a, b, c = ...
      assert(a == nil and b == 4 and c == nil)
      return table.concat(calls, ",")
    end
    return Forward(nil, 4, nil)
  "##;
  check(sample, exercise, &["Find(GetId())"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_tested_call_result_copies_across_operand_and_store_setup() -> Result<()> {
  let sample = r#"
    function Compare(read, n)
      local found = 0
      local value
      local subject = read()
      for i = 1, n do
        value = subject.State(i)
        if value == Expected.state then
          found = i
          break
        end
      end
      return found == 0
    end
    function ComparePair(read, box, n)
      local older, mode, current, value
      for i = 1, n do
        older = box[i]
        if older.state then
          mode, current = older:Fetch()
          if mode == "active" and current then
            value, older.state = read(current)
            if value == 1 then older.state = nil end
          end
        end
      end
    end
    function ApplyFallback(read, revise, value, default)
      local selected = read(value)
      if not selected or selected == "" then selected = revise(value) end
      if not selected then selected = default end
      return selected
    end
  "#;
  let exercise = r#"
    local trace = {}
    Expected = setmetatable({}, {__index = function()
      trace[#trace + 1] = "expected"
      return 2
    end})
    assert(not Compare(function()
      return {State = function(i)
        trace[#trace + 1] = "read" .. i
        return i
      end}
    end, 3))
    local item = {
      Fetch = function() return "active", 1 end,
    }
    setmetatable(item, {
      __index = {state = true},
      __newindex = function(_, _, value)
        trace[#trace + 1] = tostring(value)
      end,
    })
    ComparePair(function(i) return i, 8 end, {item}, 1)
    local function identity(value) return value end
    local function empty() return false end
    assert(ApplyFallback(identity, empty, "kept", 42) == "kept")
    assert(ApplyFallback(identity, empty, "", 42) == 42)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_comparison_locals_below_the_short_circuit_result() -> Result<()> {
  let sample = r#"
    function Side(m, n, x, y)
      local determinant = m * y - n * x
      return determinant > 0 and 1 or 2
    end
    function InlineSide(m, n, x, y)
      return m * y - n * x > 0 and 1 or 2
    end
  "#;
  let exercise = r#"
    for _, side in ipairs{Side, InlineSide} do
      assert(side(1, 2, 3, 4) == 2)
      assert(side(2, 1, 3, 4) == 1)
      assert(side(1, 1, 2, 2) == 2)
    end
    return "verified"
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_reassigned_local_in_a_compound_loop_guard() -> Result<()> {
  let sample = r#"
    function Update(actor, party, shared)
      local phase = actor.GetPhase()
      if phase == 1 or phase == 2 then
        if shared then
          local map = actor.GetView().map
          for index = 1, #party do
            local member = party[index]
            if member then
              local other = member.GetView().map
              phase = member.GetPhase()
              if phase == 1 and map == other then
                member.AddCredit()
              end
            end
          end
        elseif phase == 1 then
          actor.AddCredit()
        end
      end
    end
    function Read(useFirst)
      local target
      if useFirst then
        target = FindFirst()
      else
        target = FindSecond()
      end
      local flag = target and target.GetFlag()
      return flag
    end
  "#;
  let exercise = r#"
    local log = {}
    local function actor(name, phase, map)
      return {
        GetPhase = function()
          log[#log + 1] = name .. ":phase"
          return phase
        end,
        GetView = function() return {map = map} end,
        AddCredit = function() log[#log + 1] = name .. ":credit" end,
      }
    end
    local owner = actor("owner", 1, 145)
    local peer = actor("peer", 1, 145)
    local otherMap = actor("other", 1, 146)
    local differentPhase = actor("phase", 2, 145)
    Update(owner, {peer, otherMap, differentPhase}, true)
    Update(owner, {}, false)
    function FindFirst() return false end
    function FindSecond() return {GetFlag = function() return 7 end} end
    assert(Read(true) == false and Read(false) == 7)
    local trace = table.concat(log, ",")
    assert(trace == "owner:phase,peer:phase,peer:credit,other:phase,phase:phase,owner:phase,owner:credit")
    return trace
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn completes_a_constructor_before_its_first_capture() -> Result<()> {
  let sample = r#"
    local function report(x) return x * 2 end
    local scale = 5
    local definitions = {
      make = function(n) return report(n) end,
      default = function() return scale end,
      empty = function() return 0 end,
    }
    function LookupDefinition(key) return definitions[key] end
  "#;
  let exercise = r#"
    assert(LookupDefinition("make")(9) == 18)
    assert(LookupDefinition("default")() == 5)
    return tostring(LookupDefinition("empty")())
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_the_old_binding_while_an_already_captured_table_is_replaced() -> Result<()> {
  let sample = r#"
    function ReplaceTable(remember, observe)
      local binding = { old = true }
      remember(function() return binding end)
      binding = {
        observed = observe(),
        read = function() return binding end,
      }
      return binding
    end
  "#;
  let exercise = r#"
    local saved
    local result = ReplaceTable(function(read) saved = read end, function()
      assert(saved().old)
      return 12
    end)
    assert(result.read() == result and saved() == result)
    return tostring(result.observed)
  "#;
  check(sample, exercise, &[])
}

#[test]
fn generated_loop_records_keep_fields_before_the_first_capture() -> Result<()> {
  let exercise = r#"
    local seen, trace = {}, {}
    function Record(entry)
      seen[#seen + 1] = entry
      trace[#trace + 1] = 'entry:' .. entry.label .. ':' .. tostring(entry.selected)
    end
    SetConfig(setmetatable({}, {__index = function(_, key)
      assert(key == 'current')
      local previous = seen[#seen]
      if previous and previous.update then
        trace[#trace + 1] = 'update:' .. previous.update(-previous.label)
      end
      trace[#trace + 1] = 'lookup'
      return 2
    end}))
    local entries = Choose({1, 2, 3})
    assert(#entries == 3)
    for index, entry in ipairs(entries) do
      assert(entry == seen[index] and entry.label == index and entry.ready)
      if entry.update then assert(entry.update() == (index < 3 and -index or index)) end
    end
    return table.concat(trace, ',')
  "#;
  let callback = "function(new) if new then item = new end; return item end";
  for loop_header in CAPTURE_TEST_LOOPS {
    for comparison in [
      "item == threshold",
      "item ~= threshold",
      "item < threshold",
      "threshold < item",
    ] {
      let inline = comparison.replace("threshold", "config.current");
      for capture in [false, true] {
        let field = if capture {
          format!(", update = {callback}")
        } else {
          String::new()
        };
        let store = if capture {
          format!("\n        entry.update = {callback}")
        } else {
          String::new()
        };
        for initialization in [
          format!("local entry = {{label = item, ready = true, selected = {inline}{field}}}"),
          format!(
            "local threshold = config.current\n        local entry = {{label = item, ready = true, selected = {comparison}{field}}}"
          ),
          format!(
            "local entry = {{label = item, ready = true}}\n        entry.selected = {inline}{store}"
          ),
        ] {
          let sample = format!(
            r#"
    local config = {{}}
    function SetConfig(value) config = value end
    function Choose(items)
      local results = {{}}
      {loop_header}
        {initialization}
        Record(entry)
        table.insert(results, entry)
      end
      return results
    end
  "#
          );
          check_executable_roundtrip(&sample)?;
          check(&sample, exercise, &[]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

const CAPTURE_TEST_LOOPS: [&str; 3] = [
  "for _, item in pairs(items) do",
  "for _, item in ipairs(items) do",
  "for item = 1, #items do",
];

#[test]
fn generated_rk_operands_distinguish_open_captures_from_snapshots() -> Result<()> {
  let callback = "function(new) if new then item = new end; return item end";
  let publications = [
    "local function update(new)\n          if new then item = new end\n          return item\n        end\n        Publish(update)".to_owned(),
    format!("Publish({callback})"),
    format!("Publish({{update = {callback}}})"),
  ];
  for loop_header in CAPTURE_TEST_LOOPS {
    for (expression, live_result, snapshot_result) in [
      ("operand == config.current", "false", "true"),
      ("operand - config.current", "5", "0"),
      ("config.current - operand", "-5", "0"),
      ("(operand + config.current) % 2", "1", "0"),
    ] {
      for (declaration, operand, expected) in [
        ("", "item", live_result),
        ("local snapshot = item", "snapshot", snapshot_result),
      ] {
        let expression = expression.replace("operand", operand);
        let exercise = format!(
          r#"
    local update, trace
    trace = {{}}
    function Publish(callback)
      update = type(callback) == 'table' and callback.update or callback
    end
    SetConfig(setmetatable({{}}, {{__index = function(_, key)
      assert(key == 'current')
      local old = update()
      update(old + 5)
      trace[#trace + 1] = tostring(old)
      return old
    end}}))
    local entries = Choose({{1, 2, 3}})
    assert(#entries == 3)
    for index, entry in ipairs(entries) do
      assert(entry.label == index and entry.read() == index + 5)
      assert(entry.selected == {expected})
    end
    return table.concat(trace, ',')
  "#
        );
        for publication in &publications {
          let sample = format!(
            r#"
    local config = {{}}
    function SetConfig(value) config = value end
    function Choose(items)
      local results = {{}}
      {loop_header}
        {publication}
        {declaration}
        local entry = {{ label = item, selected = {expression}, read = function() return item end }}
        table.insert(results, entry)
      end
      return results
    end
  "#
          );
          check_executable_roundtrip(&sample)?;
          check(&sample, &exercise, &[]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn recovers_table_fields_before_a_loop_reuses_the_closure_slot() -> Result<()> {
  let sample = r#"
    local name
    local function choose(key) name = key end

    function CraftFilter(region)
      local label = region:Lookup("image")
      local menu = {
        width = label:GetWidth(),
        x = label:GetAbsoluteX(),
        y = label:GetAbsoluteY() + label:GetHeight(),
      }
      table.insert(menu, {
        title = "all",
        checked = name == nil,
        action = function() choose(nil) end,
        autoclose = function() return true end,
      })
      for key in pairs(region.filters) do
        table.insert(menu, {
          title = key,
          checked = name == key,
          action = function() choose(key) end,
          autoclose = function() return true end,
        })
      end
      return menu
    end
  "#;
  let exercise = r#"
    local label = {
      GetWidth = function() return 12 end,
      GetAbsoluteX = function() return 3 end,
      GetAbsoluteY = function() return 4 end,
      GetHeight = function() return 5 end,
    }
    local region = {
      Lookup = function(_, key) assert(key == "image"); return label end,
      filters = { iron = true, silk = true },
    }
    local menu = CraftFilter(region)
    assert(menu.width == 12 and menu.x == 3 and menu.y == 9)
    assert(menu[1].title == "all" and menu[1].checked and menu[1].autoclose())
    for index = 2, #menu do
      assert(menu[index].autoclose())
      menu[index].action()
      for _, item in ipairs(CraftFilter(region)) do
        assert(item.checked == (item.title == menu[index].title))
      end
    end
    menu[1].action()
    assert(CraftFilter(region)[1].checked)
    return "checked"
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_explicit_table_choices_and_short_circuit_expressions() -> Result<()> {
  let sample = r#"
    function BuildExplicit(mark, suffix)
      local parts
      if mark == "" then
        parts = { "label", suffix }
      else
        parts = { "label", mark, suffix }
      end
      local result = table.concat(parts, "_")
      return result
    end
    function BuildInline(mark, suffix)
      local parts = mark == "" and { "label", suffix } or { "label", mark, suffix }
      local result = table.concat(parts, "_")
      return result
    end
  "#;
  let exercise = r#"
    assert(BuildExplicit("", "end") == "label_end")
    assert(BuildExplicit("mid", "end") == "label_mid_end")
    assert(BuildInline("", "end") == "label_end")
    return BuildInline("mid", "end")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_call_bindings_when_arithmetic_finishes_below_the_next_frame() -> Result<()> {
  let sample = r#"
    function Layout(list, frame)
      local width, height = list:MeasureEntries()
      list:SetHeight(height)
      local y = list:GetRelativeY()
      height = y + height
      frame:SetHeight(height)
      y = frame:GetRelativeY()
      height = y + height + 10
      return height
    end

    function Scale(read, finish, low, high)
      local total = low
      local scale = read()
      total = scale * (high - low)
      finish(total)
      return total
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = tostring(value) end
    local list = {
      MeasureEntries = function() note('size'); return 9, 12 end,
      GetRelativeY = function() note('list y'); return 2 end,
      SetHeight = function(_, height) note('list:' .. height) end,
    }
    local frame = {
      GetRelativeY = function() note('frame y'); return 5 end,
      SetHeight = function(_, height) note('frame:' .. height) end,
    }
    note(Layout(list, frame))
    note(Scale(function() note('scale'); return 3 end, note, 2, 9))
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn keeps_unread_scalar_slots_across_direct_guards() -> Result<()> {
  let sample = r#"
    function Describe(widget)
      local data = widget.data
      local reserved = ''
      if not data then return end
      local detail = data.detail
      local text = Format(detail.name)
      Send(text)
    end

    function Bound(count, cap, encode, suffix)
      local text = ''
      if not cap then cap = 20 end
      if count < 0 then
        count = 0
      elseif count > cap then
        count = cap
      end
      text = encode(count) .. suffix(count)
      return text
    end

    function Collect(row)
      local score, reserved = 0, 0
      if row then score = row.points / 2 end
      local variant = 0
      local a, b, c, d = Pick(row)
      if c == 0 then variant = 1 end
      Write(score, variant, a, b, d)
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = value end
    function Format(text) return 'format:' .. text end
    Send = note
    Describe({})
    Describe({data = {detail = {name = 'name'}}})
    local function encode(count) note('encode:' .. count); return tostring(count) end
    local function suffix(count) note('suffix:' .. count); return '!' end
    note(Bound(-2, nil, encode, suffix))
    note(Bound(11, 3, encode, suffix))
    function Pick(row) return 4, 7, row and 0 or 1, 9 end
    function Write(...) note(table.concat({...}, ':')) end
    Collect({points = 14})
    Collect(nil)
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn retains_unread_local_initializers_across_guards() -> Result<()> {
  let sample = r#"
    local values = { active = "ready" }
    function PrepareTag(mode, actor)
      if mode == 0 then
        Send(actor, "normal")
      elseif mode == 1 then
        local tag = "empty"
        if values[actor.key] then
          tag = values[actor.key]
        end
        Notify(actor)
      elseif mode == 2 then
        Send(actor, "other")
      end
    end

    function ChooseCard(index, seat, deck)
      local picked
      if deck[index] and deck[index][seat] then
        local reserved = {}
        if type(deck[index][seat]) == "table" then
          local count = #deck[index][seat]
          local chosen = math.random(count)
          picked = deck[index][seat][chosen]
          Announce(picked)
        end
      end
      return picked
    end
  "#;
  check(
    sample,
    r#"
      local trace, key = {}, "active"
      local actor = setmetatable({}, {__index = function(_, name)
        assert(name == "key")
        trace[#trace + 1] = key
        return key
      end})
      function Notify(member)
        assert(member == actor)
        trace[#trace + 1] = "notify"
      end
      function Send(member, mode)
        assert(member == actor)
        trace[#trace + 1] = mode
      end
      function Announce(card)
        assert(card == "queen")
        trace[#trace + 1] = card
      end
      PrepareTag(0, actor)
      PrepareTag(1, actor)
      key = "missing"
      PrepareTag(1, actor)
      PrepareTag(2, actor)
      assert(ChooseCard(2, 1, {}) == nil)
      assert(ChooseCard(1, 1, {{true}}) == nil)
      assert(ChooseCard(1, 1, {{{"queen"}}}) == "queen")
      local result = table.concat(trace, ",")
      assert(result == "normal,active,active,notify,missing,notify,other,queen")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_an_unused_table_before_an_iterator() -> Result<()> {
  let sample = r#"
    function Visit(rows, save)
      local unused = {}
      for index, value in pairs(rows) do
        save(index, value)
      end
    end
  "#;
  let exercise = r#"
    local seen = 0
    Visit({ alpha = 7 }, function(key, value) assert(key == "alpha"); seen = value end)
    return tostring(seen)
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_an_unused_scalar_before_an_iterator() -> Result<()> {
  let sample = r#"
    function FindFirst(rows)
      OnScan()
      local unused = 0
      for _, row in ipairs(rows) do
        if row.active then return row end
      end
    end
  "#;
  check(
    sample,
    r#"
      local scans = 0
      function OnScan() scans = scans + 1 end
      local ari, bo = {name = "Ari", active = true}, {name = "Bo", active = false}
      assert(FindFirst({bo, ari}) == ari)
      assert(FindFirst({bo}) == nil)
      assert(FindFirst({}) == nil and scans == 3)
      return ari.name
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_unused_literal_below_iterator_controls_after_a_store() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local row = setmetatable({}, {__newindex = function(_, key, value)
      trace[#trace + 1] = key .. ':' .. value
    end})
    local out = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return row
    end})
    assert(Summarize({{4, 7}, {}, {2}}, out) == 13)
    local result = table.concat(trace, ',')
    assert(result == '1,sum:0,2,sum:11,3,sum:11')
    return result
  "#;
  for initializer in ["0", "nil", "false"] {
    for (header, value) in [
      ("k = 1, #rows[j]", "rows[j][k]"),
      ("_, item in ipairs(rows[j])", "item"),
    ] {
      let sample = format!(
        "function Summarize(rows, out)
           local sum = 0
           for j = 1, #rows do
             local unused = {initializer}
             out[j].sum = sum
             for {header} do
               sum = sum + {value}
             end
           end
           return sum
         end"
      );
      check_executable_roundtrip(&sample)?;
      check(&sample, exercise, &["for "])?;
    }
  }
  Ok(())
}

#[test]
fn retains_a_copy_from_a_visible_iterator_to_an_outer_local() -> Result<()> {
  let sample = r#"
    function FindRecord(rows)
      local last
      for _, row in ipairs(rows) do
        last = row
        if row.active then return row end
      end
    end
  "#;
  check(
    sample,
    r#"
      local ari, bo = {name = "Ari", active = true}, {name = "Bo", active = true}
      assert(FindRecord({ari, bo}) == ari)
      ari.active = false
      assert(FindRecord({ari, bo}) == bo)
      assert(FindRecord({ari}) == nil)
      return bo.name
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_locals_used_as_table_assignment_operands() -> Result<()> {
  let sample = r#"
    function SetCached(readKey, readValue)
      local key = readKey()
      local value = readValue()
      local result = {stable = 5}
      result[key] = value
      return result
    end
    function SetInline(readKey, readValue)
      local result = {stable = 5}
      result[readKey()] = readValue()
      return result
    end
    function CreateCached(readKey, readValue)
      local key = readKey()
      local value = readValue()
      return {stable = 5, [key] = value}
    end
    function CreateInline(readKey, readValue)
      return {stable = 5, [readKey()] = readValue()}
    end
  "#;
  check(
    sample,
    r#"
    local calls = {}
    local function key() calls[#calls + 1] = 'key'; return 'selected' end
    local function value() calls[#calls + 1] = 'value'; return 7 end
    for _, build in ipairs({SetCached, SetInline, CreateCached, CreateInline}) do
      local result = build(key, value)
      assert(result.stable == 5 and result.selected == 7)
    end
    assert(table.concat(calls, ',') == 'key,value,key,value,key,value,key,value')
    return 'checked'
  "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_a_scalar_declared_in_a_single_statement_branch() -> Result<()> {
  let sample = r#"
    function Guard(read)
      if read() > 0 then
        local unused = 1
      end
    end
    function Choose(read)
      if read() then return true end
      return false
    end
  "#;
  check(
    sample,
    r#"
    local calls = 0
    Guard(function() calls = calls + 1; return 1 end)
    Guard(function() calls = calls + 1; return 0 end)
    assert(Choose(function() return 0 end))
    assert(not Choose(function() return nil end))
    assert(calls == 2)
    return 'checked'
  "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_the_local_initializer_when_every_branch_overwrites_it() -> Result<()> {
  let sample = r#"
    function ReadTotal(modern)
      local member = GetActiveMember()
      if not member then return end
      local total = 0
      if modern then
        local first, second = member.GetNewValues()
        total = first + second
      else
        local first, second = member.GetOldValues()
        total = first + second
      end
      return total
    end
  "#;
  check(
    sample,
    r#"
    GetActiveMember = function() return nil end
    assert(ReadTotal(true) == nil)
    local calls = {}
    local member = {
      GetNewValues = function() calls[#calls + 1] = 'new'; return 3, 4 end,
      GetOldValues = function() calls[#calls + 1] = 'old'; return 5, 6 end,
    }
    GetActiveMember = function() return member end
    assert(ReadTotal(true) == 7 and ReadTotal(false) == 11)
    assert(table.concat(calls, ',') == 'new,old')
    return 'checked'
  "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  let before = &original.main.children[0];
  let after = &compiled.main.children[0];
  assert_eq!(before.signature, after.signature, "{source}");
  assert_eq!(before.code, after.code, "{source}");
  assert!(before.constants == after.constants, "{source}");
  Ok(())
}

#[test]
fn scopes_repeated_branch_locals_and_locals_before_a_loop_break() -> Result<()> {
  let sample = r#"
    function ShowChanges(frame, info)
      if info.image and info.image ~= "" then
        local image = frame.Image
        image:Show(info.image)
      end
      if info.cover and info.cover ~= "" then
        local cover = frame.Cover
        cover:Show(info.cover)
        cover:Play()
      end
    end
    function FindLast(items, emit)
      for _, item in ipairs(items) do
        if item.active then
          local row = item:Read()
          emit(row.id)
        end
        if item.last then break end
      end
    end
  "#;
  check(
    sample,
    r#"
    local seen = {}
    local function emit(item) seen[#seen + 1] = item end
    local frame = {
      Image = {Show = function(_, image) emit(image) end},
      Cover = {Show = function(_, cover) emit(cover) end, Play = function() emit("play") end},
    }
    ShowChanges(frame, {image = "one", cover = "two"})
    ShowChanges(frame, {image = ""})
    FindLast({
      {active = true, Read = function() return {id = "first"} end},
      {last = true},
      {active = true, Read = function() error("passed stop item") end},
    }, emit)
    assert(table.concat(seen, ",") == "one,two,play,first")
    return "checked"
  "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_guard_locals_across_tests_of_lower_registers() -> Result<()> {
  let sample = r#"
    function ResetLocal(settings)
      if not settings then return end
      local aim = settings.aim
      local reset = settings.reset
      if reset and aim and aim ~= "" then TeachingAim.Reset() end
    end

    function ResetInline(settings)
      if not settings then return end
      local aim = settings.aim
      if settings.reset and aim and aim ~= "" then TeachingAim.Reset() end
    end

    local recording = true
    function SetRecording(value) recording = value end
    function RecordLocal()
      if not recording then return end
      local button = arg0
      local pressed = arg1
      if pressed and (button == "Left" or button == "Right" or button == "Middle") then
        SaveCursor()
      end
    end

    function RecordInline()
      if not recording then return end
      local button = arg0
      if arg1 and (button == "Left" or button == "Right" or button == "Middle") then
        SaveCursor()
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, aim, reset
      local settings = setmetatable({}, {__index = function(_, key)
        trace[#trace + 1] = key
        if key == "aim" then return aim end
        assert(key == "reset")
        return reset
      end})
      TeachingAim = {Reset = function() trace[#trace + 1] = "reset!" end}
      for _, run in ipairs({ResetLocal, ResetInline}) do
        trace, aim, reset = {}, "first", true
        run(settings)
        assert(table.concat(trace, ",") == "aim,reset,reset!")
        trace, aim = {}, ""
        run(settings)
        assert(table.concat(trace, ",") == "aim,reset")
        trace, aim, reset = {}, "first", false
        run(settings)
        assert(table.concat(trace, ",") == "aim,reset")
      end

      function SaveCursor() trace[#trace + 1] = arg0 end
      for _, run in ipairs({RecordLocal, RecordInline}) do
        trace = {}
        SetRecording(true)
        for _, button in ipairs({"Left", "Right", "Middle", "Other"}) do
          arg0, arg1 = button, true
          run()
        end
        arg0, arg1 = "Left", false
        run()
        arg1 = true
        SetRecording(false)
        run()
        assert(table.concat(trace, ",") == "Left,Right,Middle")
      end
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn guard_continuations_recover_the_original_local_frame() -> Result<()> {
  let exercise = r#"
    local trace, ready = {}, nil
    local function record(value) trace[#trace + 1] = value end
    local row = setmetatable({}, {__index = function(_, key)
      record(key)
      if key == "ready" then return ready end
      return "value"
    end})
    function Observe(value) record(value) end
    for _, event in ipairs({"ignore", "open", "close", "other"}) do
      for option = 0, 3 do
        ready = ({false, 0, ""})[option]
        Notify(event, row)
        record("done")
      end
    end
    return table.concat(trace, ",")
  "#;
  for (prepare, test) in [("local ready = row.ready", "ready"), ("", "row.ready")] {
    let dispatch = r#"
      if event == "ignore" then
      elseif event == "open" or event == "close" then Observe(row.value) end
    "#;
    for guard in [
      format!("if not {test} then return end\n{dispatch}"),
      format!("if not {test} then return else\n{dispatch}\nend"),
      format!("if {test} then\n{dispatch}\nend"),
    ] {
      let source = format!("function Notify(event, row)\n{prepare}\n{guard}\nend");
      check_executable_roundtrip(&source).with_context(|| source.clone())?;
      check(&source, exercise, &[]).with_context(|| source.clone())?;
    }
  }
  Ok(())
}

#[test]
fn writes_above_an_existing_local_preserve_its_result_slot() -> Result<()> {
  let exercise = r##"
    local trace, initial, saved = {}, nil, nil
    local function record(value) trace[#trace + 1] = value end
    local function show(value) return type(value) .. "/" .. tostring(value) end
    Other = setmetatable({}, {__index = function(_, key)
      record("lookup:" .. key)
      return 7
    end})
    function Read() record("read"); return initial, "discarded" end
    function Key() record("key"); return "value", "discarded" end
    function Observe(value) record(show(value)) end
    function Save(callback) saved = callback end
    local function returned(...)
      assert(select("#", ...) == 1)
      record(show((...)))
    end
    for option = 0, 3 do
      initial, saved = ({false, 0, ""})[option], nil
      returned(Select(Other))
      if saved then record("captured:" .. show(saved())) end
    end
    return table.concat(trace, ",")
  "##;
  for body in [
    "local result = Read(); result = Other[Key()]; return result",
    "local result = Read(); result = target.value; return result",
    "local result = Read(); if not result then result = Other[Key()] end; return result",
    "local result = Read(); Save(function() return result end); if not result then result = Other.value end; return result",
    "do local discarded = Read(); Observe(discarded) end; return Other.value",
    "return Read() or Other[Key()]",
  ] {
    let source = format!("function Select(target)\n{body}\nend");
    check_executable_roundtrip(&source).with_context(|| source.clone())?;
    check(&source, exercise, &[]).with_context(|| source.clone())?;
  }
  Ok(())
}

#[test]
fn keeps_a_guard_local_when_the_next_guard_uses_a_higher_slot() -> Result<()> {
  let sample = r#"
    function LocalGuard(read)
      local value = read()
      if not value then return end
      if not nextGate then return end
    end
    function InlineGuard(read)
      if not read() then return end
      if not nextGate then return end
    end
    function TableGuard(read, context)
      local value = read()
      if not value then return end
      if not context.gate then return end
    end
  "#;
  check(
    sample,
    r#"
      local checks = 0
      setmetatable(_G, {__index = function(_, key)
        assert(key == 'nextGate')
        checks = checks + 1
        return false
      end})
      local context = setmetatable({}, {__index = function(_, key)
        assert(key == 'gate')
        checks = checks + 1
        return true
      end})
      for _, guard in ipairs({LocalGuard, InlineGuard, TableGuard}) do
        guard(function() return false end, context)
        assert(checks == 0)
      end
      for _, guard in ipairs({LocalGuard, InlineGuard, TableGuard}) do
        guard(function() return true end, context)
      end
      assert(checks == 3)
      return 'checked'
    "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn preserves_constant_order_for_an_empty_branch_and_a_global_call_result() -> Result<()> {
  let sample = r#"
    function Mark(event)
      if event == "ready" or "timeout" then Close() end
    end
    function Store()
      local unused = InputA
      local current = InputB
      local result = Convert(current)
      Saved = result
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(step) trace[#trace + 1] = step end
      function Close() record("close") end
      setmetatable(_G, {
        __index = function(_, key)
          record(key)
          if key == "InputA" then return false end
          if key == "InputB" then return 12 end
          if key == "Convert" then
            return function(value) record("convert"); return value + 5 end
          end
        end,
        __newindex = function(env, key, value)
          record(key)
          rawset(env, key, value)
        end,
      })
      Mark("ready")
      Mark("other")
      Store()
      local steps = table.concat(trace, ",")
      assert(Saved == 17 and steps == "close,close,InputA,InputB,Convert,convert,Saved")
      return steps
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_nil_initialized_locals_before_assignment() -> Result<()> {
  let sample = r#"
    function ReadPanel(panel, sink)
      if panel.MenuEnabled() then
        local owner = panel.GetOwner()
        if not owner then
          if panel.Visible() then
            local record = nil
            record = panel.Read()
            local score = nil
            score = record.total
            if score then sink("branch score", score) end
          end
        end
      end
      local state = panel.State()
      if not state then return end
      if panel.Ready() then
        local first = panel.Read()
        local second = panel.Read()
        if first and second then sink("ready records", first.total, second.total) end
      end
    end

    function ReadLimit(selection)
      local panel = FindPanel()
      if not panel then return end
      local limit = nil
      limit = 999999
      if panel.Full() then
        panel.SetLimit(limit)
      elseif selection == 1 then
        panel.SetLimit(limit, true)
      end
    end
  "#;
  check(
    sample,
    r#"
      local function run(owner, state, expected)
        local trace, index = {}, 0
        local panel = {
          MenuEnabled = function() return true end,
          GetOwner = function() return owner end,
          Visible = function() return true end,
          State = function() return state end,
          Ready = function() return true end,
          Read = function()
            index = index + 1
            local total = index - 1
            return setmetatable({}, {__index = function(_, key)
              assert(key == "total")
              trace[#trace + 1] = tostring(total)
              return total
            end})
          end,
        }
        ReadPanel(panel, function(label, first, second)
          trace[#trace + 1] = label .. " " .. first .. (second and " " .. second or "")
        end)
        local actual = table.concat(trace, ",")
        assert(actual == expected, actual)
        return actual
      end
      local calls, full = 0, false
      function FindPanel()
        return {
          Full = function() return full end,
          SetLimit = function(limit, alternate)
            calls = calls + 1
            assert(limit == 999999 and alternate == (not full or nil))
          end,
        }
      end
      ReadLimit(0)
      assert(calls == 0)
      ReadLimit(1)
      full = true
      ReadLimit(0)
      assert(calls == 2)
      return run(false, true, "0,branch score 0,1,2,ready records 1 2"),
        run(true, true, "0,1,ready records 0 1"),
        run(false, false, "0,branch score 0")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_unused_local_copies_in_roundtrip_mode() -> Result<()> {
  let sample = r#"
    function Pick(useCurrent)
      local entry, owner
      if useCurrent then
        entry = GetCurrent()
        owner = entry
      else
        entry = GetFallback()
        owner = entry.Owner
      end
      return entry
    end

    function Send(target, mode)
      if not target then return end
      target.Default(mode)
      local count = math.floor(target.Value)
      local spare = mode
      if count >= 109 then target.Alert(mode) end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      local current = {label = "current"}
      local fallback = setmetatable({label = "fallback"}, {__index = function(_, key)
        assert(key == "Owner")
        record("owner")
        return nil
      end})
      function GetCurrent() record("current"); return current end
      function GetFallback() record("fallback"); return fallback end
      assert(Pick(true) == current and Pick(false) == fallback)
      local target = {
        Default = function(mode) record("default " .. mode) end,
        Alert = function(mode) record("alert " .. mode) end,
      }
      Send(nil, "skipped")
      target.Value = 108.9
      Send(target, "below")
      target.Value = 109.2
      Send(target, "above")
      local result = table.concat(trace, ",")
      assert(result == "current,fallback,owner,default below,default above,alert above", result)
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct_with_optimization(&original, &mut recovered, OptimizationLevel::Readable)?;
  let optimized = Chunk::decode(&lua.load(&recovered).into_function()?.dump(true))?;
  for (prototype, copy) in [(0, abc(0, 2, 1, 0)), (1, abc(0, 3, 1, 0))] {
    let occurrences = |f: &Function| {
      f.code
        .iter()
        .filter(|&&instruction| instruction == copy)
        .count()
    };
    assert_eq!(
      occurrences(&original.main.children[prototype]),
      occurrences(&optimized.main.children[prototype]) + 1,
      "{}",
      String::from_utf8_lossy(&recovered),
    );
  }
  Ok(())
}

#[test]
fn keeps_unused_copies_until_a_parallel_call_assignment_is_recovered() -> Result<()> {
  let sample = r#"
    function Update(actor)
      if actor.CanCarry() then
        local activity = 730
        local current, metadata, total = nil
        local bonus = 100
        current, metadata = actor.GetProgress(activity)
        if current then
          total = current + bonus
          actor.SetProgress(activity, total)
        end
      end
    end

    function Attach(bank, locker)
      local x, y = bank:GetAbsolutePosition()
      local width, height = locker:GetSize()
      locker:SetAbsolutePosition(x, y - height)
      locker:AlignPosition()
      x, y = locker:GetAbsolutePosition()
      width, height = locker:GetSize()
      bank:SetAbsolutePosition(x, y + height)
    end

    function ChooseRow(panel, selected)
      local width = nil
      local row = panel.default
      if selected then
        width, row = Choose(panel.default)
      end
      panel:SetRow(row)
    end

    function UseInput(panel, selected, ...)
      local width = nil
      local row = panel.default
      if selected then
        width, row = ...
      end
      panel:SetRow(row)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local actor = {
        CanCarry = function() return true end,
        GetProgress = function(id)
          assert(id == 730)
          trace[#trace + 1] = "get"
          return 17, 621
        end,
        SetProgress = function(id, value)
          assert(id == 730 and value == 117)
          trace[#trace + 1] = "set"
        end,
      }
      Update(actor)
      actor.GetProgress = function(id) assert(id == 730); return nil, 571 end
      Update(actor)

      local function record(action) trace[#trace + 1] = action end
      local bank = {
        GetAbsolutePosition = function() record("bank position"); return 2, 8 end,
        SetAbsolutePosition = function(_, x, y) assert(x == 2 and y == 9); record("bank moved") end,
      }
      local locker = {
        GetSize = function() record("locker size"); return 10, 9 end,
        SetAbsolutePosition = function(_, x, y) assert(x == 2 and y == -1); record("locker moved") end,
        AlignPosition = function() record("clamp") end,
        GetAbsolutePosition = function() record("locker position"); return 2, 0 end,
      }
      Attach(bank, locker)
      function Choose(default) assert(default == 4); record("choose"); return 17, 15 end
      local panel = {default = 4, SetRow = function(_, row) record("row " .. tostring(row)) end}
      ChooseRow(panel, false)
      ChooseRow(panel, true)
      UseInput(panel, false, nil, 23)
      UseInput(panel, true, nil, 23)
      UseInput(panel, true, 8)
      local actual = table.concat(trace, ",")
      assert(actual == "get,set,bank position,locker size,locker moved,clamp,locker position,locker size,bank moved,row 4,choose,row 15,row 4,row 23,row nil", actual)
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn nil_call_arguments_leave_later_branch_locals_in_their_own_scope() -> Result<()> {
  let template = r#"
    function Check(actor, warn)
      local view = actor.GetView()
      if not view then return end
      if warn then
        Notify(actor, 1, 2, nil, PAYLOAD)
      end
      local main = actor.GetMarker(37)
      if not main then return end
      if main.markerCount == 8 then
        local mark = actor.GetMarker(41)
        local target, id = actor.GetTarget()
        if not mark or mark.markerCount < 5 then
          if id and target == TARGET.PEER then
            local peer = GetPeer(id)
            if peer and peer.schemaId == 53 then Use(view, peer) end
          end
        elseif target == TARGET.PEER and id and GetPeer(id).schemaId == 53 then
          Full(view, id)
        end
      end
    end
  "#;
  let exercise = r##"
    TARGET = {PEER = 3}
    local view, peer = {}, {schemaId = 53}
    local count, full, trace = 8, false, {}
    local actor = {
      GetView = function() return view end,
      GetMarker = function(id)
        if id == 37 then return {markerCount = count} end
        if full then return {markerCount = 5} end
      end,
      GetTarget = function() return TARGET.PEER, 17 end,
    }
    function Message(group, field)
      assert(group == 29 and field == 67)
      return "caption", 7
    end
    function Notify(...)
      assert(select("#", ...) == 6)
      local who, id, level, missing, caption, marker = ...
      assert(who == actor and id == 1 and level == 2 and missing == nil)
      assert(caption == "caption" and marker == 7)
      trace[#trace + 1] = "notify"
    end
    function GetPeer(id) assert(id == 17); return peer end
    function Use(room, target)
      assert(room == view and target == peer)
      trace[#trace + 1] = "use"
    end
    function Full(room, id)
      assert(room == view and id == 17)
      trace[#trace + 1] = "full"
    end
    Check(actor, true)
    full = true
    Check(actor, false)
    count = 0
    Check(actor, false)
    assert(table.concat(trace, ",") == "notify,use,full")
    return "ok"
  "##;
  for payload in ["Message(29, 67)", r#""caption", 7"#] {
    let sample = template.replace("PAYLOAD", payload);
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn keeps_consecutive_locals_before_publishing_a_capturing_function() -> Result<()> {
  let sample = r#"
    local reader = false
    function PublishReader(owner)
      BeforePublish("global")
      local heading = "reader"
      local version = 2
      function LoadCase(member)
        return owner.id + member.id
      end
    end
    function PublishUpvalueReader(owner)
      BeforePublish("upvalue")
      local heading = "upvalue reader"
      local entered = false
      reader = function(member)
        return owner.id + member.id
      end
    end
    function ReadLocals(member)
      return reader(member)
    end
  "#;
  check(
    sample,
    r#"
      local order = {}
      function BeforePublish(name) order[#order + 1] = name end
      local first, second = {id = 10}, {id = 20}
      PublishReader(first)
      local saved = LoadCase
      PublishReader(second)
      assert(saved({id = 1}) == 11 and LoadCase({id = 1}) == 21)
      PublishUpvalueReader(second)
      second.id = 30
      assert(saved({id = 1}) == 11 and ReadLocals({id = 2}) == 32)
      return table.concat(order, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_nil_group_below_an_adjacent_scalar() -> Result<()> {
  let sample = r#"
    local layout = "progress.ini"
    local kind = 1
    local value, spare1, spare2 = nil
    local cap = 4
    function Configure(amount)
      value = math.min(amount, cap)
      return layout, kind
    end
    function Amount()
      return value, cap
    end
  "#;
  check(
    sample,
    r#"
      local value, cap = Amount()
      assert(value == nil and cap == 4)
      local layout, kind = Configure(7)
      assert(layout == "progress.ini" and kind == 1 and Amount() == 4)
      Configure(2)
      assert(Amount() == 2)
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_nil_group_before_an_adjacent_table() -> Result<()> {
  let sample = r#"
    module("TaskRegistry", package.seeall)
    local spare, active
    local sizes = {}

    function Store(member, value)
      active = member
      sizes[member] = value
    end

    function Current()
      return active, sizes[active]
    end
  "#;
  check(
    sample,
    r#"
      local member, value = TaskRegistry.Current()
      assert(member == nil and value == nil)
      TaskRegistry.Store("Ari", 7)
      member, value = TaskRegistry.Current()
      assert(member == "Ari" and value == 7)
      TaskRegistry.Store("Bo", 9)
      member, value = TaskRegistry.Current()
      assert(member == "Bo" and value == 9)
      TaskRegistry.Store("Ari", nil)
      member, value = TaskRegistry.Current()
      assert(member == "Ari" and value == nil)
      return member
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_branch_nil_group_when_its_last_local_is_updated_before_a_call() -> Result<()> {
  let sample = r#"
    function ReadEntry(store, enabled)
      if store.exists("entry") == 0 then
        local entry, note, count
        count = 0
        local session = store.open("readonly")
        if enabled then entry = store.value end
        Observe(session, entry, note, count)
      end
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
      local trace, status = {}, 0
      local store = {
        exists = function(key) trace[#trace + 1] = key; return status end,
        open = function(mode) trace[#trace + 1] = mode; return 5 end,
        value = "chosen",
      }
      function Observe(session, entry, note, count)
        assert(session == 5 and note == nil and count == 0)
        trace[#trace + 1] = tostring(entry)
      end
      ReadEntry(store, true)
      ReadEntry(store, false)
      status = 2
      ReadEntry(store, true)
      return table.concat(trace, ',')
    "#,
    &[],
  )
}

#[test]
fn retains_a_nil_group_before_scalar_assignments_to_each_local() -> Result<()> {
  let sample = r#"
    function ApplyEffect(option, targetID)
      local target = FindTarget(targetID)
      if not target then return end
      local left, main, right
      left = 0
      main = 0
      right = 0
      local scale = 0
      SendEffect(target, option, left, main, right, scale)
    end
  "#;
  check(
    sample,
    r#"
      local target, checks = {}, 0
      function FindTarget(id) if id == 2 then return target end end
      function SendEffect(actor, option, left, main, right, scale)
        assert(actor == target and option == 7)
        assert(left == 0 and main == 0 and right == 0 and scale == 0)
        checks = checks + 1
      end
      ApplyEffect(5, 1)
      ApplyEffect(7, 2)
      assert(checks == 1)
      return tostring(checks)
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_branch_local_nil_before_a_table_assignment() -> Result<()> {
  let sample = r#"
    function PostNotice(enabled, message)
      if enabled then
        local notice = nil
        notice = {text = message}
        PublishNotice(notice)
      end
    end
  "#;
  check(
    sample,
    r#"
      local notices = {}
      function PublishNotice(notice) notices[#notices + 1] = notice end
      PostNotice(false, "hidden")
      PostNotice(true, "Ari")
      PostNotice(true, "Bo")
      assert(#notices == 2 and notices[1].text == "Ari" and notices[2].text == "Bo")
      assert(notices[1] ~= notices[2])
      return notices[1].text .. "," .. notices[2].text
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_locals_below_published_tables_and_functions() -> Result<()> {
  let sample = r#"
    local slots, reader = {}, false

    function PublishTables()
      BeforePublish("tables")
      local marker = "items"
      Values = {{id = 7}, {id = 9}}
    end

    function PublishUpvalueTable()
      BeforePublish("upvalue table")
      local marker = "other items"
      slots = {{id = 11}, {id = 13}}
    end

    function PublishReader()
      BeforePublish("reader")
      local marker = "caseload"
      function LoadCase(member)
        return member.id + 2
      end
    end

    function PublishUpvalueReader()
      BeforePublish("upvalue reader")
      local marker = "upvalue caseload"
      reader = function(member)
        return member.id + 3
      end
    end

    function ReadLocals(member)
      return slots[2].id + reader(member)
    end
  "#;
  check(
    sample,
    r#"
      local order = {}
      function BeforePublish(name)
        order[#order + 1] = name
      end
      PublishTables()
      PublishUpvalueTable()
      PublishReader()
      PublishUpvalueReader()
      assert(Values[1].id == 7 and Values[2].id == 9)
      assert(LoadCase({id = 5}) == 7)
      assert(ReadLocals({id = 5}) == 21)
      return table.concat(order, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unused_locals_with_a_bytecode_slot() -> Result<()> {
  let sample = r#"
    function ReadWithFlag(option)
      local configured = false
      local level = option.rank
      return true
    end
    function ReadWithNumber(option)
      local unused = 23
      local level = option.rank
      return true
    end
    function ReadWithoutPrefix(option)
      local level = option.rank
      return true
    end
    function ReadAfterNamedSlot(option)
      local level = option.rank
      local unused = 1
      option.radius = 20 * UNIT_SCALE
      return true
    end
    function ReadAfterTwoLocals(option, member)
      local configured = false
      local unused = member
      local level = option.rank
      return true
    end
    function ReadWithInlineArguments(option, send)
      return send(1, option.rank)
    end
    function ReadWithArgument(option, member)
      local copy = member
      local level = option.rank
      return true
    end
    function CallWithoutResult(option)
      option.clear()
    end
    function CallWithUnusedResult(option)
      local result = option.clear()
    end
    function CallAboveUnusedNumber(option)
      local level = option.rank
      local unused = 87
      option.apply(level)
      option.apply(level + 1)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local option = setmetatable({}, {__index = function(_, field)
        trace[#trace+1] = field
        if field == "clear" then
          return function() trace[#trace+1] = "called"; return nil, 7 end
        end
        if field == "apply" then
          return function(level) trace[#trace+1] = tostring(level) end
        end
        return 4
      end})
      assert(ReadWithFlag(option) and ReadWithNumber(option) and ReadWithoutPrefix(option))
      assert(ReadWithArgument(option, {}))
      CallWithoutResult(option)
      CallWithUnusedResult(option)
      UNIT_SCALE = 4
      assert(ReadAfterNamedSlot(option) and option.radius == 80)
      assert(ReadAfterTwoLocals(option, {}))
      assert(ReadWithInlineArguments(option, function(code, level)
        return code == 1 and level == 4
      end))
      CallAboveUnusedNumber(option)
      assert(table.concat(trace, ",") == "rank,rank,rank,rank,clear,called,clear,called,rank,rank,rank,rank,apply,4,apply,5")
      return "read"
    "#,
    &[" = false", " = 23", " = 87", ".rank"],
  )?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
    assert!(
      before.constants == after.constants,
      "constant order changed"
    );
  }
  Ok(())
}

#[test]
fn recovers_boolean_returns_with_a_false_fallback() -> Result<()> {
  let sample = r#"
    function IsPanelReset(region)
      local state = ReadState(region)
      return state and state.group == 0 or false
    end
    function HasOptionsPreview(region)
      local skin = ReadState(region)
      return skin and skin.view > 0 or false
    end
    function IsZero(value) return value == 0 or false end
    function HasValue(value) return not not value or false end
  "#;
  let exercise = r#"
    local access = {}
    local function record(key) table.insert(access, key) end
    local function recordFields(fields)
      return setmetatable({}, {__index = function(_, key)
        record(key)
        return fields[key]
      end})
    end
    local states = {
      blocked = false,
      open = recordFields({group = 0, view = 19}),
      owned = recordFields({group = 41, view = 0}),
    }
    function ReadState(region)
      record(region)
      return states[region]
    end
    assert(IsPanelReset("missing") == false and IsPanelReset("blocked") == false)
    assert(IsPanelReset("open") == true and IsPanelReset("owned") == false)
    assert(HasOptionsPreview("open") == true and HasOptionsPreview("owned") == false)
    assert(table.concat(access, ",") == "missing,blocked,open,group,owned,group,open,view,owned,view")
    assert(IsZero(0) == true and IsZero(nil) == false)
    assert(HasValue(false) == false and HasValue(nil) == false and HasValue({}) == true)
    return "boolean"
  "#;
  check(sample, exercise, &[" or false"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_shares_a_false_fallback_without_coercing_truthy_results() -> Result<()> {
  let sample = r#"
    function Matches(fetch, expected)
      if expected == nil then return true end
      local config = fetch()
      local result = (config and (config.kind or 0) == expected) or false
      return result
    end

    function Store(target, config, lookup)
      target.value = (config and (not config.remote and 0 or lookup())) or false
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function mark(event) trace[#trace + 1] = event end
    local config = setmetatable({}, { __index = function(_, key)
      mark(key)
      if key == "remote" then return true end
      return 3
    end })
    local function fetch() mark("fetch"); return config, 99 end
    assert(Matches(fetch, nil) == true)
    assert(Matches(fetch, 3) == true and Matches(fetch, 8) == false)
    assert(Matches(function() return nil end, 3) == false)
    local result, sentinel = {}, {}
    local function lookup() mark("lookup"); return sentinel, 99 end
    Store(result, nil, lookup)
    assert(result.value == false)
    Store(result, {remote = false}, lookup)
    assert(result.value == 0)
    Store(result, config, lookup)
    assert(rawequal(result.value, sentinel))
    Store(result, config, function() mark("empty"); return nil, 99 end)
    assert(result.value == false)
    local events = table.concat(trace, ",")
    assert(events == "fetch,kind,fetch,kind,remote,lookup,remote,empty")
    return events
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  assert!(result.solved, "{source}");
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn recovers_parallel_stores_that_stage_a_comparison_result() -> Result<()> {
  let sample = r#"
    local active
    function Switch(target) active = target end
    function SetState(target, code, useDefaults)
      active = target
      if useDefaults then
        active.ready = true
        active.count = 0
        Observe(active)
      else
        active.items, active.ready, active.count = {}, code == Codes.CLOSED, 0
        Observe(active)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function mark(event) trace[#trace + 1] = event end
    local replacement = {}
    Codes = setmetatable({}, { __index = function(_, key)
      mark("lookup:" .. key)
      return 13
    end })
    local target = setmetatable({}, { __newindex = function(self, key, value)
      mark("store:" .. key)
      rawset(self, key, value)
      if key == "count" then Switch(replacement) end
    end })
    local expected = replacement
    function Observe(receiver)
      mark("observe")
      assert(receiver == expected and next(replacement) == nil)
    end
    SetState(target, 13)
    assert(type(target.items) == "table" and target.ready and target.count == 0)
    local events = table.concat(trace, ",")
    assert(events == "lookup:CLOSED,store:count,store:ready,store:items,observe")
    expected = {}
    SetState(expected, 13, true)
    assert(expected.ready and expected.count == 0 and expected.items == nil)
    return events
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_assignments_to_outer_locals_before_returning_from_loops() -> Result<()> {
  let sample = r#"
    function ReadSlot(remote, kind)
      local value = 0
      if not remote.Ready() then
        remote.Request()
        return value
      end
      for _, entry in pairs(Slots) do
        if entry.kind == kind then
          value = remote.Read(entry.index)
          return value
        end
      end
      return value
    end
    function ReadFirstOdd(remote, limit)
      local value = 0
      for index = 2, limit do
        if index % 2 == 1 then
          value = remote.Read(index)
          return value
        end
      end
      return value
    end
  "#;
  let exercise = r##"
    local requests, reads, ready = 0, {}, false
    local remote = {
      Ready = function() return ready end,
      Request = function() requests = requests + 1 end,
      Read = function(index)
        table.insert(reads, index)
        return nil, "only the first result should escape"
      end,
    }
    local function checkSingleNil(...)
      assert(select("#", ...) == 1 and (...) == nil)
    end
    Slots = {{kind = "main", index = 7}}
    assert(ReadSlot(remote, "main") == 0 and requests == 1 and #reads == 0)
    ready = true
    assert(ReadSlot(remote, "missing") == 0 and #reads == 0)
    checkSingleNil(ReadSlot(remote, "main"))
    assert(ReadFirstOdd(remote, 2) == 0 and #reads == 1)
    checkSingleNil(ReadFirstOdd(remote, 4))
    assert(table.concat(reads, ",") == "7,3")
    return "one result"
  "##;
  check(sample, exercise, &[".Read("])?;
  check_executable_roundtrip(sample)
}

#[test]
fn places_remaining_declarations_inside_nested_branch_scopes() -> Result<()> {
  let sample = r#"
    function Query(key)
      local member = GetMember()
      if key == Mode.MEMBER then
        if not member then return 0 end
        return (member.GetScore())
      elseif key == Mode.CPU then
        local usage = GetCpuUsage()
        return usage, nil, "%"
      elseif key == Mode.DOWNLOAD then
        local enabled = DownloadEnabled()
        local total, received, limit = 0, 0, 0
        if enabled then total, received, limit = GetDownloadStatus() end
        local progress = math.floor(received / total * 100)
        return (Format(Text.PROGRESS, progress))
      elseif key == Mode.RAIL then
        return GetRailID()
      end
      return 0
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = value end
    Mode = {MEMBER = 1, CPU = 2, DOWNLOAD = 3, RAIL = 4}
    Text = {PROGRESS = "progress"}
    GetMember = function() record("member"); return {GetScore = function() return 17, 18 end} end
    GetCpuUsage = function() record("cpu"); return 7 end
    DownloadEnabled = function() record("enabled"); return true end
    GetDownloadStatus = function() record("status"); return 20, 7, 10 end
    Format = function(label, value) record(label); return value, label end
    GetRailID = function() record("rail"); return 42, 6 end
    assert(Query(0) == 0 and select('#', Query(1)) == 1 and Query(1) == 17)
    local usage, detail, unit = Query(2)
    assert(usage == 7 and detail == nil and unit == "%")
    assert(Query(3) == 35 and select('#', Query(3)) == 1)
    local id, hint = Query(4)
    assert(id == 42 and hint == 6)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn scopes_locals_to_each_arm_when_siblings_initialize_the_same_slot() -> Result<()> {
  let sample = r#"
    function ObserveMode(mode, enabled)
      Trace(mode)
      if mode == 1 then
        local label = "first"
        local previous, active
        local now = GetTime()
        if enabled then active = true end
        RecordFirst(label, previous, active, now)
      elseif mode == 2 then
        local label = "second"
        local now = GetTime()
        if now > 0 then Notify(label) end
        RecordSecond(label, now)
      elseif mode == 3 then
        local label = "third"
        local previous, active
        local now = GetTime()
        if enabled then active = false end
        RecordFirst(label, previous, active, now)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local time = 0
    function Trace(mode) trace[#trace + 1] = mode end
    function GetTime() return time end
    function Notify(label) trace[#trace + 1] = label .. ":notify" end
    function RecordFirst(label, previous, active, now)
      assert(previous == nil and now == time)
      trace[#trace + 1] = label .. ":" .. tostring(active)
    end
    function RecordSecond(label, now)
      trace[#trace + 1] = label .. ":" .. now
    end
    ObserveMode(1, true)
    ObserveMode(2, true)
    time = 5
    ObserveMode(2, false)
    ObserveMode(3, true)
    ObserveMode(3, false)
    ObserveMode(4, true)
    local events = table.concat(trace, ",")
    assert(events == "1,first:true,2,second:0,2,second:notify,second:5,3,third:false,3,third:nil,4")
    return events
  "#;
  check(sample, exercise, &["elseif", " = GetTime()"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_guard_locals_before_list_and_record_call_arguments() -> Result<()> {
  let sample = r#"
    function CollectList(records, key, target)
      for index, entry in ipairs(records) do
        if entry and entry.enabled then
          local group = entry.group
          if group == key then
            table.insert(target, {index, entry})
          end
        end
      end
    end

    function CollectRecord(records, key, target)
      for index, entry in ipairs(records) do
        if entry and entry.enabled then
          local group = entry.group
          if group == key then
            table.insert(target, {slot = index, record = entry})
          end
        end
      end
    end
  "#;
  let exercise = r#"
    local reads = {}
    local function record(name, enabled, group)
      return setmetatable({}, {__index = function(_, field)
        reads[#reads + 1] = name .. "." .. field
        if field == "enabled" then return enabled end
        assert(enabled and field == "group")
        return group
      end})
    end
    local chosen = record("chosen", true, "alpha")
    local absent = record("absent", true, "beta")
    local disabled = record("disabled", false, "alpha")
    local records = {disabled, chosen, absent}
    local list, entries = {}, {}
    CollectList(records, "alpha", list)
    CollectRecord(records, "alpha", entries)
    assert(#list == 1 and list[1][1] == 2 and list[1][2] == chosen)
    assert(#entries == 1 and entries[1].slot == 2 and entries[1].record == chosen)
    local oneLoop = "disabled.enabled,chosen.enabled,chosen.group,absent.enabled,absent.group"
    local trace = table.concat(reads, ",")
    assert(trace == oneLoop .. "," .. oneLoop)
    return trace
  "#;
  check(sample, exercise, &["table.insert"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_call_result_when_a_later_guard_uses_its_flag() -> Result<()> {
  let sample = r#"
    function CheckVisible(view)
      local found = false
      local entry = view.Fetch()
      if entry then
        found = true
      end
      if found == false then
        Notify()
        return "missing"
      end
      return "visible"
    end
  "#;
  let exercise = r#"
    local result, trace = nil, {}
    local view = {Fetch = function()
      trace[#trace + 1] = "fetch"
      return result
    end}
    function Notify() trace[#trace + 1] = "notify" end
    assert(CheckVisible(view) == "missing")
    result = false
    assert(CheckVisible(view) == "missing")
    result = 0
    assert(CheckVisible(view) == "visible")
    result = {}
    assert(CheckVisible(view) == "visible")
    local events = table.concat(trace, ",")
    assert(events == "fetch,notify,fetch,notify,fetch,fetch")
    return events
  "#;
  check(sample, exercise, &[".Fetch()", "Notify()"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_field_receiver_below_the_next_call() -> Result<()> {
  let sample = r#"
    function Update(actor, score)
      local profile = actor.profile
      profile.score = score
      Publish(actor)
    end

    function Apply(score)
      local profile = Fetch()
      profile.score = score
      Publish()
    end

    function UpdateMethod(actor, score)
      local profile = actor.profile
      profile.score = score
      actor:Publish("profile")
    end
  "#;
  check(
    sample,
    r#"
      local log, observed = {}, nil
      local function record(value) log[#log + 1] = tostring(value) end
      local profile = setmetatable({}, {__newindex = function(_, key, value)
        assert(key == "score")
        observed = value
        record(value)
      end})
      local actor = setmetatable({}, {__index = function(_, key)
        assert(key == "profile")
        record("lookup")
        return profile
      end})
      function actor:Publish(kind)
        assert(self == actor and kind == "profile")
        record("method " .. observed)
      end
      function Fetch() record("fetch"); return profile end
      function Publish(current)
        assert(current == actor or current == nil)
        record("published " .. observed)
      end
      Update(actor, 33)
      Apply(57)
      UpdateMethod(actor, 71)
      local trace = table.concat(log, ",")
      assert(trace == "lookup,33,published 33,fetch,57,published 57,lookup,71,method 71")
      return trace
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_entry_locals_before_a_closure_and_a_bare_return() -> Result<()> {
  let sample = r#"
    local unused = 83
    function Complete(key)
      local ready = false
      local previous = key
      return
    end
  "#;
  check(
    sample,
    "assert(select('#', Complete('done')) == 0); return 'ok'",
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn returns_the_local_assigned_from_a_call_after_a_guard() -> Result<()> {
  let sample = r#"
    function EnsurePanel()
      local panel = FindPanel()
      if panel then return end
      panel = OpenPanel()
      return panel
    end
  "#;
  check(
    sample,
    r#"
      local current, opened = nil, 0
      function FindPanel() return current end
      function OpenPanel()
        opened = opened + 1
        current = {}
        return current, "ignored"
      end
      local panel, extra = EnsurePanel()
      assert(panel == current and extra == nil and opened == 1)
      assert(select('#', EnsurePanel()) == 0 and opened == 1)
      return 'ok'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_entry_declarations_before_call_assignments() -> Result<()> {
  let sample = r#"
    function Apply(id)
      local member, view, mark
      member = ReadMember(id)
      if not member then return end
      view = member.GetView()
      if not view then return end
      mark = view.CreateMark(id)
      mark.Show()
      if mark then member.AfterMark(mark) end
    end

    function Resolve(slot)
      local view, marker
      view, marker = ReadView(slot, 47)
      if not view then return end
      return view, marker
    end

    function Invoke(callback, token)
      local first, second
      first, second = callback()
      if not first then return end
      return token, first, second
    end

    local function cached(value, tag) return value, tag end
    function FromUpvalue(value)
      local object, tag
      object, tag = cached(value, 43)
      if not object then return end
      Record(tag)
      return object, tag
    end

    function FromMethod(control)
      local low, high
      low, high = control:Bounds(12)
      if not low then return end
      return low, high
    end

    function FromMember(provider)
      local value
      value = provider.Read(nil, false)
      if not value then return end
      Record(value)
      return value
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      function Record(value) trace[#trace + 1] = tostring(value) end
      local mark = {Show = function() Record('show') end}
      local actor = {
        GetView = function()
          Record('view')
          return {CreateMark = function(id)
            assert(id == 7)
            Record('create')
            return mark
          end}
        end,
        AfterMark = function(created) assert(created == mark) Record('after') end,
      }
      function ReadMember(id)
        Record(id)
        if id == 7 then return actor end
        if id == 8 then return {GetView = function() Record('no view') end} end
      end
      member, view = 'global member', 'global view'
      Apply(7)
      Apply(8)
      Apply(9)
      assert(member == 'global member' and view == 'global view')
      function ReadView(slot, argument)
        assert(argument == 47)
        if slot == 1 then return member, nil, 'discarded' end
      end
      assert(select('#', Resolve(0)) == 0 and select('#', Resolve(1)) == 2)
      local resolved, marker = Resolve(1)
      assert(resolved == member and marker == nil)
      assert(select('#', Invoke(function() return nil, 4 end, 'token')) == 0)
      local token, first, second = Invoke(function() return 0, false end, 'token')
      assert(token == 'token' and first == 0 and second == false)
      local object, tag = FromUpvalue(actor)
      assert(object == actor and tag == 43)
      local control = {}
      function control:Bounds(n) assert(self == control and n == 12) return 2, 8 end
      local low, high = FromMethod(control)
      assert(low == 2 and high == 8)
      assert(FromMember{Read = function(a, b) assert(a == nil and b == false) return 4 end} == 4)
      return table.concat(trace, ',')
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_comparison_local_below_the_returned_choice() -> Result<()> {
  let sample = r#"
    function CanPreview(actor)
      local preview = GetPreviewSource()
      return preview == PREVIEW_TYPE.OWNED and actor.complete
    end
    function CanKeep(actor)
      local preview = GetPreviewSource()
      return preview ~= PREVIEW_TYPE.OWNED or actor.complete
    end
  "#;
  check(
    sample,
    r#"
      local reads, source = 0, "peer"
      PREVIEW_TYPE = {OWNED = "peer"}
      function GetPreviewSource() return source end
      local actor = setmetatable({}, {__index = function(_, key)
        assert(key == 'complete')
        reads = reads + 1
        return 'selected'
      end})
      assert(CanPreview(actor) == 'selected' and CanKeep(actor) == 'selected')
      source = 'member'
      assert(CanPreview(actor) == false and CanKeep(actor) == true)
      assert(reads == 2)
      return 'ok'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn returns_a_local_after_concatenation_updates_it() -> Result<()> {
  let sample = r#"
    function MakePath(suffix)
      local path = GetRoot()
      path = path .. suffix
      return path
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local root = setmetatable({}, {__concat = function(_, other)
        calls = calls + 1
        return "ui/" .. other
      end})
      function GetRoot() return root end
      local path = MakePath("entries")
      assert(path == "ui/entries" and calls == 1)
      return path
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_locals_across_stores_and_table_fallbacks() -> Result<()> {
  let sample = r#"
    local saved
    function ApplyEdit(edit)
      local root = edit:GetRoot()
      local text = edit:GetText()
      saved = text
      Refresh()
    end
    function ReadEdit()
      return saved
    end

    function ExistingOrEmpty(fetch, key)
      local row = fetch(key)
      if not row then row = {} end
      return row
    end
  "#;
  let exercise = r#"
    local calls = {}
    local edit = {}
    function edit:GetRoot()
      assert(self == edit)
      calls[#calls + 1] = "root"
      return {}
    end
    function edit:GetText()
      assert(self == edit)
      calls[#calls + 1] = "text"
      return "updated"
    end
    function Refresh()
      assert(ReadEdit() == "updated")
      calls[#calls + 1] = "refresh"
    end
    ApplyEdit(edit)

    local row = {value = 7}
    local function fetch(key)
      calls[#calls + 1] = key
      if key == "hit" then return row end
      if key == "off" then return false end
    end
    assert(ExistingOrEmpty(fetch, "hit") == row)
    local empty = ExistingOrEmpty(fetch, "off")
    local other = ExistingOrEmpty(fetch, "miss")
    assert(type(empty) == "table" and next(empty) == nil)
    assert(type(other) == "table" and next(other) == nil and other ~= empty)
    local trace = table.concat(calls, ",")
    assert(trace == "root,text,refresh,hit,off,miss")
    return trace
  "#;
  check(sample, exercise, &[":GetRoot()", ":GetText()", "Refresh()"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_return_values_in_their_original_scope() -> Result<()> {
  let sample = r#"
    function FindLink(fetch)
      local row = fetch()
      if row and row.url then
        local id = tonumber(row.url)
        if id and id ~= 0 then
          return LinkType.Entry, id
        end
      end
      return nil, nil
    end

    function ReadRow(key)
      local row
      row = Finder:Search(key)
      return row
    end
  "#;
  let exercise = r#"
    LinkType = {Entry = "entry"}
    local trace = {}
    local function makeFetch(value)
      return function()
        trace[#trace + 1] = "fetch"
        return value
      end
    end
    local function empty(...)
      local kind, id = ...
      assert(select('#', ...) == 2 and kind == nil and id == nil)
    end
    empty(FindLink(makeFetch(nil)))
    empty(FindLink(makeFetch({url = "0"})))
    empty(FindLink(makeFetch({url = "bad"})))
    local kind, id = FindLink(makeFetch({url = "42"}))
    assert(kind == "entry" and id == 42)
    Finder = {Search = function(self, key)
      assert(self == Finder)
      trace[#trace + 1] = key
      if key == "hit" then return 0, "extra" end
      return nil, "extra"
    end}
    local hit, extra = ReadRow("hit")
    assert(hit == 0 and extra == nil)
    assert(ReadRow("miss") == nil)
    local events = table.concat(trace, ",")
    assert(events == "fetch,fetch,fetch,fetch,hit,miss")
    return events
  "#;
  check(sample, exercise, &["return nil, nil", "Finder:Search("])?;
  check_executable_roundtrip(sample)
}

#[test]
fn entry_return_uses_nil_temporaries_without_declaring_extra_locals() -> Result<()> {
  let sample = r#"
    local function Measure(text)
      return #text, "discarded"
    end

    function Direct(text, label)
      return nil, Measure(text) + 1, "label: " .. label
    end

    function WithLocal(text)
      local reserved
      return nil, nil, text, Measure(text)
    end

    function RetainLocal(text)
      local reserved
      return reserved, text, Measure(text)
    end
  "#;
  check(
    sample,
    r#"
      local function inspect(count, first, ...)
        assert(count == 1 + select('#', ...) and first == nil)
        return ...
      end
      local length, label = inspect(3, Direct("abc", "input"))
      assert(length == 4 and label == "label: input")
      local empty, text, len, tag = inspect(5, WithLocal("long"))
      assert(empty == nil and text == "long" and len == 4 and tag == "discarded")
      text, len, tag = inspect(4, RetainLocal("hi"))
      assert(text == "hi" and len == 2 and tag == "discarded")
      return "ok"
    "#,
    &["return nil, nil,"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_nil_groups_before_guards_and_mixed_call_results_in_loops() -> Result<()> {
  let sample = r#"
    function ReadValues(packet, cursor, emit)
      while true do
        local token
        cursor, token = Scan(packet, cursor)
        if token == 0 then
          return cursor
        elseif not cursor then
          return Invalid(packet)
        end
        local value, problem
        value, cursor, problem = Read(packet, cursor)
        if problem then return nil, cursor, problem end
        emit(value)
      end
    end

    function ReadKeys(packet, cursor, emit)
      while true do
        local token
        cursor, token = Scan(packet, cursor)
        local key, problem
        if token == 1 then
          key, cursor, problem = Read(packet, cursor)
        elseif token == 0 then
          return cursor
        elseif not cursor then
          return Invalid(packet)
        else
          return nil, cursor, "invalid key"
        end
        if problem then return nil, cursor, problem end
        emit(key)
      end
    end
  "#;
  check(
    sample,
    r#"
      local events = {}
      function Scan(packet, at)
        events[#events + 1] = "scan" .. at
        if packet[at] == nil then return nil end
        return at + 1, packet[at]
      end
      function Read(packet, at)
        events[#events + 1] = "read" .. at
        if packet[at] == false then return nil, at, "bad operand" end
        return packet[at], at + 1
      end
      function Invalid() return nil, nil, "missing token" end
      local function emit(key) events[#events + 1] = key end
      assert(ReadValues({1, "value", 0}, 1, emit) == 4)
      assert(ReadKeys({1, "key", 0}, 1, emit) == 4)
      local result, at, message = ReadKeys({1, false}, 1, emit)
      assert(result == nil and at == 2 and message == "bad operand")
      result, at, message = ReadValues({}, 1, emit)
      assert(result == nil and at == nil and message == "missing token")
      return table.concat(events, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_late_table_keys_and_early_snapshots() -> Result<()> {
  let sample = r#"
    local target
    function Bind(value) target = value end

    function Write(key, replacement, value)
      local function update()
        target = replacement
        key = "changed"
        return 17
      end
      target[key] = value or update()
      return key
    end

    function WriteSnapshot(key, replacement)
      local receiver, saved = target, key
      local function update()
        target = replacement
        key = "changed"
        return 23
      end
      receiver[saved] = update()
      return key
    end

    function Prepare(object)
      if not object.initialized and object.Init then
        local ok = pcall(function() object:Init() end)
        local ready = ok and object.point ~= nil
        object.initialized = ready
      end
    end
  "#;
  check(
    sample,
    r#"
      local before, after = {}, {}
      Bind(before)
      assert(Write("initial", after, false) == "changed")
      assert(before.changed == 17 and before.initial == nil and next(after) == nil)
      assert(Write("direct", before, 13) == "direct" and after.direct == 13)
      Bind(before)
      assert(WriteSnapshot("saved", after) == "changed")
      assert(before.saved == 23 and before.changed == 17 and after.saved == nil)
      local object = {Init = function(self) self.point = true end}
      Prepare(object)
      assert(object.initialized == true)
      local broken = {Init = function() error("stopped") end}
      Prepare(broken)
      assert(broken.initialized == false)
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn solves_shared_short_circuit_fallbacks_and_retains_concat_operands() -> Result<()> {
  let sample = r#"
    local limit
    function SetLimit(value) limit = value end

    function Label(value, position)
      return limit and (position or 0) < limit and "[" .. Format(value) .. "]" or ""
    end

    function Normalize(value)
      return type(value) == "number" and Encode(limit and Special(value) or Default(value))
        or type(value) ~= "string" and Format(value) or Quote(value)
    end

    function Join(prefix, value)
      local ok, message = pcall(PrepareValue, value)
      local fragment = ok and "(" .. message .. ")"
      return prefix .. (fragment or Missing(value))
    end
  "#;
  let exercise = r#"
    local events = {}
    function Format(value) events[#events + 1] = "format"; return tostring(value) end
    function Quote(value) events[#events + 1] = "quote"; return "'" .. value .. "'" end
    function Special(value) events[#events + 1] = "special"; return value == 2 and "two" end
    function Default(value) events[#events + 1] = "default"; return tostring(value) end
    function Encode(value) events[#events + 1] = "encode"; return value ~= "two" and value end
    function PrepareValue(value) events[#events + 1] = "prepare"; return assert(value) end
    function Missing() events[#events + 1] = "missing"; return "missing" end
    SetLimit(nil)
    assert(Label("any") == "")
    SetLimit(1)
    assert(Label("yes") == "[yes]" and Label("no", 1) == "")
    assert(Normalize(2) == "2" and Normalize(3) == "3")
    assert(Normalize("text") == "'text'" and Normalize(true) == "true")
    assert(Join("tag:", "value") == "tag:(value)" and Join("tag:", false) == "tag:missing")
    return table.concat(events, ",")
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  assert!(result.solved, "{source}");
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn recovers_guards_that_share_several_statements() -> Result<()> {
  let sample = r#"
    function AppendEntry(active, previous, probe, record)
      if not active or previous >= (probe("current") or 0) then
        if not probe("ready") then
          record("rejected")
          return false
        end
        record("accepted")
      end
      return true
    end

    function Report(active, previous, probe, record)
      if not active or previous >= (probe("current") or 0) then
        record("ready")
      else
        record("waiting")
        record("later")
      end
      return true
    end
  "#;
  let exercise = r#"
    local log = {}
    local function check(active, previous, current, ready)
      local function probe(label)
        log[#log + 1] = label
        if label == "current" then return current end
        assert(label == "ready")
        return ready
      end
      local function record(action) log[#log + 1] = action end
      return AppendEntry(active, previous, probe, record)
    end
    assert(check(false, 0, 2, false) == false)
    assert(check(true, 1, 2, false) == true)
    assert(check(true, 2, 2, true) == true)
    assert(check(true, 0, nil, false) == false)
    local function probe(label) log[#log + 1] = label; return 2 end
    local function record(label) log[#log + 1] = label end
    assert(Report(false, 0, probe, record))
    assert(Report(true, 1, probe, record))
    local observed = table.concat(log, ",")
    assert(observed == "ready,rejected,current,current,ready,accepted,current,ready,rejected,ready,current,waiting,later")
    return observed
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn return_operands_with_nil_leave_later_branch_locals_available() -> Result<()> {
  let sample = r#"
    function GetEntry(enabled, key)
      if not enabled then
        return key, nil, false
      end
      if key then
        local entries = Open()
        local item = entries and entries[key] or DefaultItem()
        if item then return item, nil, true end
      end
      return nil, key, false
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
      local calls, entries, default = {}, {id = 0}, "fallback"
      function Open() calls[#calls + 1] = "open"; return entries end
      function DefaultItem() calls[#calls + 1] = "default"; return default end
      local function probe(enabled, key, first, second, third)
        assert(select('#', GetEntry(enabled, key)) == 3)
        local a, b, c = GetEntry(enabled, key)
        assert(a == first and b == second and c == third)
      end
      probe(false, "id", "id", nil, false)
      probe(true, "id", 0, nil, true)
      probe(true, "missing", "fallback", nil, true)
      entries, default = false, nil
      probe(true, "id", nil, "id", false)
      return table.concat(calls, ',')
    "#,
    &[],
  )
}

#[test]
fn preserves_copied_operands_in_terminal_guards_and_stores() -> Result<()> {
  let sample = r#"
    function Guard(original, lookup)
      local check = lookup()
      if not check then return end
      local selected = original
      if not selected then return end
    end

    function StoreKey(target, key, value, read)
      key = read()
      target[key] = value
    end

    function StoreValue(target, key, value, read)
      value = read()
      target[key] = value
    end

    local shared
    function StoreShared(value, read)
      value = read()
      shared = value
    end
    function ReadShared() return shared end
  "#;
  let exercise = r#"
    local log = {}
    local target = setmetatable({}, {__newindex = function(t, key, value)
      log[#log + 1] = key .. "=" .. value
      rawset(t, key, value)
    end})
    Guard(false, function() log[#log + 1] = "lookup"; return true end)
    StoreKey(target, "old", 9, function() return "new", "unused" end)
    StoreValue(target, "old", 0, function() return 7, "unused" end)
    StoreShared(false, function() return 12, 18 end)
    assert(target.new == 9 and target.old == 7 and ReadShared() == 12)
    local observed = table.concat(log, ",")
    assert(observed == "lookup,new=9,old=7")
    return observed
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_assigned_call_result_as_the_following_field_receiver() -> Result<()> {
  let sample = r#"
    function Update(enabled, receiver, build, key, value)
      if enabled then
        receiver = build()
        receiver[key] = value
      end
      return value
    end
  "#;
  let exercise = r#"
    local trace = {}
    local receiver = { field = 7 }
    local replacement = setmetatable({}, { __newindex = function(t, key, value)
      trace[#trace + 1] = key .. ':' .. value
      rawset(t, key, value)
    end })
    local function build()
      trace[#trace + 1] = "build"
      return replacement, receiver
    end
    assert(Update(false, receiver, build, "field", 9) == 9)
    assert(replacement.field == nil and receiver.field == 7)
    assert(Update(true, receiver, build, "field", 19) == 19)
    assert(replacement.field == 19 and receiver.field == 7)
    local calls = table.concat(trace, ",")
    assert(calls == "build,field:19")
    return calls
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn solves_materialized_lookups_and_explicit_value_branches() -> Result<()> {
  let sample = r#"
    function Lookup(obj, key, probe, seed)
      local selected = seed
      if probe("enabled") then
        selected = obj[obj.lookup]
        selected = selected or obj.other
      end
      return selected
    end

    function ChooseClosure(obj, key, probe, seed)
      local selected = seed
      if probe("enabled") then
        selected = function() return probe("value") end
      else
        selected = obj[key]
      end
      return selected
    end

    function CanProceed(obj, key, probe, seed)
      local selected = seed
      if probe("enabled") then
        selected = probe("fallback") or probe("last")
      else
        selected = true
      end
      return selected
    end
  "#;
  let exercise = r#"
    local trace, enabled, result = {}, true, false
    local obj = setmetatable({}, { __index = function(_, key)
      trace[#trace + 1] = "get:" .. key
      if key == "lookup" then return "key" end
      if key == "key" then return result end
      return "other"
    end })
    local function probe(label)
      trace[#trace + 1] = label
      if label == "enabled" then return enabled end
      if label == "value" then return 2, 3 end
      if label == "last" then return "ready" end
    end
    assert(Lookup(obj, "key", probe, "seed") == "other")
    result = 0
    assert(Lookup(obj, "key", probe, "seed") == 0)
    local read = ChooseClosure(obj, "key", probe, nil)
    local first, second = read()
    assert(first == 2 and second == 3)
    assert(CanProceed(obj, "key", probe, nil) == "ready")
    enabled = false
    assert(ChooseClosure(obj, "key", probe, nil) == 0)
    assert(CanProceed(obj, "key", probe, nil) == true)
    local order = table.concat(trace, ",")
    assert(order == "enabled,get:lookup,get:key,get:other,enabled,get:lookup,get:key,enabled,value,enabled,fallback,last,enabled,get:key,enabled")
    return order
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn roundtrips_guard_locals_in_a_foreign_layout() -> Result<()> {
  let sample = r#"
    local flags = {fail = 1, found = 2, missing = 3}
    function NoCallInArm(provider, item)
      local current = provider.get()
      if not current then return flags.fail end
      local value = flags.fail
      local present = current.detect(item)
      if present then
        value = flags.found
      else
        value = flags.missing
      end
      return value
    end

    function ChooseFallback(widget)
      local checked = widget:IsSelected()
      return checked and 0 or 1
    end

    function KeepThroughReturn(lookup, x)
      local y = 4
      local present = lookup:Find(x, y)
      if not present then y = 1 end
      return x * 4 + (y - 1)
    end

    function LaterCondition(state, key, actual, copy)
      local ok = false
      if state[key] then
        if actual == state[key] then ok = copy == key end
      else
        local common = state.default
        if actual == common then ok = copy == key - 1 end
      end
      return ok
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(label) trace[#trace+1] = label end
    local response
    local item = {detect = function(label) add(label); return response, "unused" end}
    local provider = {get = function() add("get"); return item end}
    assert(NoCallInArm({get = function() end}, "absent") == 1)
    assert(NoCallInArm(provider, "missing") == 3)
    response = 0
    assert(NoCallInArm(provider, "present") == 2)
    local widget = {IsSelected = function() add("selected"); return response end}
    assert(ChooseFallback(widget) == 0)
    response = false
    assert(ChooseFallback(widget) == 1)
    local lookup = {Find = function(_, x, y) add("find:" .. x .. ":" .. y); return response end}
    assert(KeepThroughReturn(lookup, 3) == 12)
    response = "found"
    assert(KeepThroughReturn(lookup, 3) == 15)
    local state = setmetatable({}, {__index = function(_, key)
      add("read:" .. key)
      if key == 3 then return 10 end
      if key == "default" then return 7 end
    end})
    assert(LaterCondition(state, 3, 10, 3))
    assert(LaterCondition(state, 4, 7, 3))
    assert(not LaterCondition(state, 4, 9, 3))
    local result = table.concat(trace, ",")
    assert(result == "get,missing,get,present,selected,selected,find:3:4,find:3:4,read:3,read:3,read:4,read:default,read:4,read:default")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let input = Chunk::decode(&chunk.encode(foreign)?)?;
  let mut source = Vec::new();
  reconstruct(&input, &mut source)?;
  let rebuilt = Chunk::decode(&lua.load(&source).into_function()?.dump(true))?;
  compare_executable(
    &input.main,
    &rebuilt.main,
    &String::from_utf8_lossy(&source),
  );
  assert_eq!(run(&original, exercise)?, run(&source, exercise)?);
  Ok(())
}

#[test]
fn solves_locals_that_end_before_register_reuse() -> Result<()> {
  let cases = [
    (
      r#"
        function Adjust(anchor, position)
          if anchor then
            do
              local first, second = anchor, anchor
              local x = position.x
              second.y = position.y
              first.x = x
            end
            Notify("moved")
          end
        end
      "#,
      r#"
        function Notify(message) assert(message == "moved") end
        local anchor = {}
        Adjust(nil, {})
        Adjust(anchor, {x = 4, y = 7})
        assert(anchor.x == 4 and anchor.y == 7)
        return "moved"
      "#,
      "",
    ),
    (
      r#"
        function TakeShot(enabled)
          do
            local previous
            shot_state = previous
          end
          CloseShot("closed")
          local previous = shot_uid
          shot_uid = nil
          if enabled and previous then Notify(previous) end
          local delay = shot_delay
          local function report() return previous, delay end
          return report
        end
      "#,
      r#"
        shot_state, shot_uid, shot_delay = true, 17, 5
        function CloseShot(message) assert(shot_state == nil and message == "closed") end
        function Notify(id) assert(id == 17 and shot_uid == nil) end
        local first, next = TakeShot(true), TakeShot(false)
        assert(first() == 17 and next() == nil and select(2, first()) == 5)
        return "closed"
      "#,
      "",
    ),
    (
      r#"
        local on_click = click_handler
        function Configure(widget, opts)
          local style = opts.style
          do
            local id = opts.id
            widget.style = style
            widget.id = id
          end
          widget.OnClick = on_click
        end
      "#,
      r#"
        local widget = {}
        Configure(widget, {style = "bold", id = 3})
        assert(widget.style == "bold" and widget.id == 3)
        return widget.OnClick()
      "#,
      r#"function click_handler() return "clicked" end"#,
    ),
    (
      r#"
        local selected
        local relative = lookup_name
        local initial
        do
          local alias = Resolve(relative)
          if alias and FileExists(alias) then
            initial = Read(alias)
          else
            initial = Read(relative)
          end
        end
        Widget.Resolve = function() return initial, selected end
        local code = 2
        function Later() return code end
      "#,
      r#"
        assert(Widget.Resolve() == "resolved" and select(2, Widget.Resolve()) == nil)
        assert(Later() == 2)
        return "resolved"
      "#,
      r#"
        lookup_name, Widget = "relative", {}
        function Resolve(name) assert(name == "relative"); return "alias" end
        function FileExists(name) return name == "alias" end
        function Read(name) assert(name == "alias"); return "resolved" end
      "#,
    ),
    (
      r#"
        function Discount(first, second)
          local checked, fallback = first, second
          local result = 0
          do
            local code, amount = Amount()
            checked, fallback = code, amount
          end
          result = Panel.enabled and checked and fallback or first
          Record(result)
          return result
        end
      "#,
      r#"
        Panel = {}
        local last
        function Amount() return true, 3 end
        function Record(value) last = value end
        assert(Discount(7, 8) == 7 and last == 7)
        Panel.enabled = true
        assert(Discount(7, 8) == 3 and last == 3)
        return "discount"
      "#,
      "",
    ),
  ];
  let mut used_solver = false;
  for (sample, exercise, setup) in cases {
    let lua = Lua::new();
    let original = lua.load(sample).into_function()?.dump(true);
    let chunk = Chunk::decode(&original)?;
    let foreign = Layout {
      little_endian: !chunk.layout.little_endian,
      int: 2,
      size_t: 4,
      instruction: 8,
      ..chunk.layout
    };
    let input = Chunk::decode(&chunk.encode(foreign)?)?;
    let solved = solve_roundtrip(&input, |source| {
      Chunk::decode(&lua.load(source).into_function()?.dump(true))
    })?;
    let source = String::from_utf8(solved.source)?;
    used_solver |= solved.solved;
    compare_executable(&input.main, &solved.compiled.main, &source);
    let execute = |code: &[u8]| -> Result<String> {
      let lua = Lua::new();
      lua.load(setup).exec()?;
      lua.load(code).exec()?;
      Ok(lua.load(exercise).eval()?)
    };
    let expected = execute(&original)?;
    assert_eq!(execute(source.as_bytes())?, expected);
    let mut readable = Vec::new();
    reconstruct_with_optimization(&input, &mut readable, OptimizationLevel::Readable)?;
    assert_eq!(execute(&readable)?, expected);
  }
  assert!(used_solver);
  Ok(())
}

#[test]
fn solves_branch_initializers_without_reserving_slots_early() -> Result<()> {
  let sample = r#"
    function Rank(provider, id)
      local input = provider.open(id)
      if not input then return end
      local result = input.level()
      if result <= 1 then result = 10 else result = 20 end
      provider.report(result)
      return result
    end

    function Toggle(view)
      local name = view:GetName()
      if name == "expand" then
        view:Expand()
      elseif name == "update" then
        if view.disabled then return end
        local node = view.node
        local client = GetClient()
        local level = client.GetLevel(node)
        local detail = GetNode(node, level)
        local title = ""
        if detail.title then title = detail.title end
        local function refresh() Update(node, level + 1) end
        local root = view:GetRoot()
        local width, height = root:GetSize()
        local x, y = root:GetPos()
        Popup({
          x = x + width / 2,
          y = y + height / 2,
          title = Describe(title, level + 1),
          update = refresh,
          hide = function() return not Visible() end,
        })
      end
    end

    function Configure(provider, item)
      if not item then return end
      if provider.peek() == 1 then
        local offset = 5
        local count = 1
        if provider.extra() == 1 then count = 2 end
        provider.record("begin", offset, count)
      end
      local size = provider.size()
      if provider.ready() then
        local count
        if provider.extra() == 1 then count = 2 else count = 1 end
        provider.record("first", size, count)
      end
      if provider.is_valid() then
        local count = provider.count()
        provider.record("second", size, count)
      end
      return size
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(...) trace[#trace + 1] = table.concat({...}, ":") end
    local provider = {
      open = function(id)
        if not id then return end
        return {level = function() add("level", id); return id end}
      end,
      report = function(result) add("rank", result) end,
      peek = function() return 1 end,
      extra = function() return 1 end,
      size = function() return 8 end,
      ready = function() return true end,
      is_valid = function() return true end,
      count = function() return 3 end,
      record = add,
    }
    assert(Rank(provider, false) == nil)
    assert(Rank(provider, 1) == 10 and Rank(provider, 2) == 20)
    local name = "expand"
    local view = {node = 14, disabled = true}
    function view:GetName() return name end
    function view:Expand() add("expand") end
    function view:GetRoot() return self end
    function view:GetSize() return 4, 8 end
    function view:GetPos() return 16, 32 end
    function GetClient() return {GetLevel = function(id) assert(id == 14); return 2 end} end
    function GetNode(id, level) assert(id == 14 and level == 2); return {title = "node"} end
    function Describe(title, level) return title .. ":" .. level end
    function Update(id, level) add("update", id, level) end
    function Visible() return false end
    function Popup(info)
      assert(info.x == 18 and info.y == 36 and info.title == "node:3" and info.hide())
      info.update()
    end
    Toggle(view)
    name = "update"
    Toggle(view)
    view.disabled = false
    Toggle(view)
    assert(Configure(provider, false) == nil and Configure(provider, true) == 8)
    local result = table.concat(trace, ",")
    assert(result == "level:1,rank:10,level:2,rank:20,expand,update:14:3,begin:5:2,first:8:2,second:8:3")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  assert!(result.solved, "{source}");
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn solves_setters_with_locals_live_after_the_store() -> Result<()> {
  let sample = r#"
    local stored

    function SaveNumber(number)
      local record = {number = number}
      stored = record
      Signal("number")
    end

    function GetNumber()
      return stored.number
    end

    function SaveRecord(receiver, a, b)
      local row = {x = a, y = b}
      receiver.record = row
      Signal("record")
    end

    function Replace(target, id)
      local result = Allocate(id)
      target = result
      Signal("replace")
      return target
    end

  "#;
  let exercise = r#"
    local events = {}
    local function add(event) events[#events + 1] = event end
    local receiver = setmetatable({}, {
      __newindex = function(_, key, record)
        assert(key == "record" and record.x == 4 and record.y == 8)
        add("store")
      end,
    })
    function Signal(name) add(name) end
    function Allocate(id) add("allocate"); return {id = id} end
    SaveRecord(receiver, 4, 8)
    assert(Replace(receiver, 12).id == 12)
    SaveNumber(7)
    assert(GetNumber() == 7)
    local result = table.concat(events, ",")
    assert(result == "store,record,allocate,replace,number")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  assert!(result.solved, "{source}");
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn keeps_verified_source_when_an_earlier_prototype_cannot_roundtrip() -> Result<()> {
  let lua = Lua::new();
  let sample = r#"
    function First(receiver, key)
      Check(receiver)
      return not not (receiver.cache[key] or receiver.parent and receiver.parent:Find(key))
    end
    function Second(view, allowed, active)
      view:Show(not not (allowed and active))
    end
    function Done()
      return true
    end
  "#;
  let compile = |source: &[u8]| Chunk::decode(&lua.load(source).into_function()?.dump(true));
  let mut chunk = compile(sample.as_bytes())?;
  // The executable can carry an unused constant that the compiler will
  // never intern when it reads a reconstruction of these instructions.
  chunk.main.children[0]
    .constants
    .push(Constant::String(b"unused constant".to_vec()));
  let result = solve_roundtrip(&chunk, compile)?;
  let source = String::from_utf8(result.source)?;
  assert!(!result.solved && result.attempts >= 2, "{source}");
  assert!(chunk.main.children[0].constants != result.compiled.main.children[0].constants);
  for i in [1, 2] {
    compare_executable(
      &chunk.main.children[i],
      &result.compiled.main.children[i],
      &source,
    );
  }
  compare_executable(
    &result.compiled.main,
    &compile(source.as_bytes())?.main,
    &source,
  );
  Ok(())
}

#[test]
fn solves_shared_guard_continuations_once() -> Result<()> {
  let sample = r#"
    function Decide(config, probe, record)
      local blocked = false
      repeat
        if probe("first") then
          blocked = true
          break
        end
        if probe("setup") then
          local restricted = config.version == "locked" or config.version == "legacy"
          local available = probe("available")
          if restricted or not available then
            blocked = true
            break
          end
        end
        if probe("shared") then
          blocked = true
          break
        end
        if probe("last") then
          blocked = true
          break
        end
        record("fallback")
      until true
      if blocked then record("blocked") end
      return blocked
    end

    function Check(rule, observe)
      local stopped = false
      repeat
        if rule("check setup") then
          local restricted = rule("restricted")
          local active = rule("active")
          if restricted or not active then
            stopped = true
            break
          end
        end
        if rule("check shared") then
          stopped = true
        end
      until true
      if not stopped then observe("clear") end
      return stopped
    end
  "#;
  let exercise = r#"
    local function trace(settings, version, check)
      local events = {}
      local config = setmetatable({}, {
        __index = function(_, key)
          events[#events + 1] = key
          return version
        end,
      })
      local function probe(key)
        events[#events + 1] = key
        return settings[key]
      end
      local function record(event) events[#events + 1] = event end
      local result
      if check then
        result = Check(probe, record)
      else
        result = Decide(config, probe, record)
      end
      return (result and "blocked:" or "open:") .. table.concat(events, ",")
    end
    local results = {
      trace({first = true}, "open"),
      trace({setup = true, available = true}, "locked"),
      trace({setup = true, available = true, shared = true}, "open"),
      trace({last = true}, "open"),
      trace({setup = true, available = true}, "open"),
      trace({["check setup"] = 0, active = true}, "open", true),
      trace({["check setup"] = true, restricted = true, active = true}, "open", true),
    }
    assert(results[1] == "blocked:first,blocked")
    assert(results[2] == "blocked:first,setup,version,available,blocked")
    assert(results[3] == "blocked:first,setup,version,version,available,shared,blocked")
    assert(results[4] == "blocked:first,setup,shared,last,blocked")
    assert(results[5] == "open:first,setup,version,version,available,shared,last,fallback")
    assert(results[6] == "open:check setup,restricted,active,check shared,clear")
    assert(results[7] == "blocked:check setup,restricted,active")
    return table.concat(results, "|")
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let input = Chunk::decode(&chunk.encode(foreign)?)?;
  let solved = solve_roundtrip(&input, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  assert_eq!(source.matches("\"shared\"").count(), 1, "{source}");
  assert_eq!(source.matches("\"check shared\"").count(), 1, "{source}");
  compare_executable(&input.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn solves_locals_retained_across_adjacent_statements() -> Result<()> {
  let sample = r#"
    function BeforeCall(read, publish, key, enabled)
      local selected = 0
      if enabled then
        local row = read()
        selected = row[key]
        publish(selected)
      end
      publish("end")
      return selected
    end

    function BeforeAssignedCall(provider, initial, slot)
      local count, display = nil
      if initial then
        local info = provider:GetInfo(slot)
        count = info.total
        display = provider:GetDisplay(slot)
      else
        count = 0
        display = {}
      end
      provider:Show(count, display)
      return count, display
    end

    function BeforeReturn(known, key)
      local count = 0
      if known.cache then
        local row = known.buckets[key] or {}
        count = #row
        return known.buckets[key], count
      else
        count = #known.buckets
        return known.buckets, count
      end
    end

    function BeforeTest(provider, amount, initial)
      local result = 0
      local limit, previous = nil
      if initial then
        previous = initial.total
      else
        previous = 0
      end
      limit = provider:GetInfo(amount + 1).total
      if amount >= limit then
        result = 2
      elseif amount <= previous then
        result = 1
      else
        result = 0
      end
      return result
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(value) trace[#trace + 1] = value end
    local function publish(value) add(tostring(value)) end
    local function read()
      add("read")
      return setmetatable({}, {
        __index = function(_, key) add("key:" .. key); return 3 end,
      }), "ignored"
    end
    assert(BeforeCall(read, publish, "id", false) == 0)
    assert(BeforeCall(read, publish, "id", true) == 3)
    local provider = {
      GetInfo = function(_, slot)
        add("info:" .. slot)
        return setmetatable({}, { __index = function(_, key)
          add(key)
          return slot == 7 and 8 or 5
        end }), "ignored"
      end,
      GetDisplay = function(_, slot) add("display:" .. slot); return {slot = slot}, "ignored" end,
      Show = function(_, count, display) add("show:" .. count .. ":" .. tostring(display.slot)) end,
    }
    local count, display = BeforeAssignedCall(provider, true, 7)
    assert(count == 8 and display.slot == 7)
    assert(BeforeAssignedCall(provider, false, 7) == 0)
    local cached = {6, 7}
    local buckets = setmetatable({8, 9}, { __index = function(_, key)
      add("bucket:" .. key)
      if key == "hit" then return cached end
    end })
    local row, length = BeforeReturn({buckets = buckets, cache = true}, "miss")
    assert(row == nil and length == 0)
    row, length = BeforeReturn({buckets = buckets, cache = true}, "hit")
    assert(row == cached and length == 2)
    row, length = BeforeReturn({buckets = buckets}, "hit")
    assert(row == buckets and length == 2)
    assert(BeforeTest(provider, 6, {total = 2}) == 0)
    assert(BeforeTest(provider, 2, {total = 3}) == 1)
    assert(BeforeTest(provider, 8) == 2)
    local result = table.concat(trace, ",")
    assert(result == "end,read,key:id,3,end,info:7,total,display:7,show:8:7,show:0:nil,bucket:miss,bucket:miss,bucket:hit,bucket:hit,info:7,total,info:3,total,info:9,total")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let input = Chunk::decode(&chunk.encode(foreign)?)?;
  let solved = solve_roundtrip(&input, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&input.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn solves_fallback_slots_before_comparison_arithmetic_and_store() -> Result<()> {
  let sample = r#"
    function BeforeTest(resolve, label, ready)
      local row = resolve()
      if not row then return end
      local score = row.score(label)
      score = score or 0
      if score >= 15 then
        for i = 1, 2 do row.record(i) end
      end
    end

    function BeforeSum(lookup, effects, initial, record)
      local effect = effects()
      local count = effect.count
      local offset = 0
      if initial then offset = lookup[initial.key] end
      offset = offset or 0
      offset = offset + count
      if offset == 0 then
        offset = 1
      elseif offset > 12 then
        offset = offset - 12
      end
      record(offset)
      return offset
    end

    local selected
    function Store(obj, report)
      if obj then
        local result = obj:Build("store")
        selected = result or 0
      end
      report(selected)
      return selected
    end

    function WithReturn(read, backup)
      local result = read()
      return (result or backup()) + 3
    end

    function WithAnd(read, convert)
      local result = read()
      result = result and convert()
      if result == nil then return "nil" end
      return result
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(value) trace[#trace + 1] = value end
    local function report(v) add(tostring(v)) end
    local score
    local row = {
      score = function(label) add(label); return score, 99 end,
      record = function(i) add("taken:" .. i) end,
    }
    BeforeTest(function() end, "absent")
    BeforeTest(function() return row end, "default")
    score = 15
    BeforeTest(function() return row end, "present")
    local counts = setmetatable({}, {
      __index = function(_, key) add("get:" .. key); if key == "match" then return 12 end end,
    })
    local function effect() add("effect"); return {count = 2} end
    assert(BeforeSum(counts, effect, {key = "missing"}, report) == 2)
    assert(BeforeSum(counts, effect, {key = "match"}, report) == 2)
    assert(BeforeSum(counts, effect, nil, report) == 2)
    local response
    local obj = { Build = function(_, label) add(label); return response, 99 end }
    assert(Store(nil, report) == nil)
    assert(Store(obj, report) == 0)
    response = 6
    assert(Store(obj, report) == 6)
    local function backup() add("backup"); return 8, 9 end
    assert(WithReturn(function() return false, 99 end, backup) == 11)
    assert(WithReturn(function() return 0, 99 end, backup) == 3)
    assert(WithAnd(function() return nil, 99 end, backup) == "nil")
    assert(WithAnd(function() return 0, 99 end, backup) == 8)
    local result = table.concat(trace, ",")
    assert(result == "default,present,taken:1,taken:2,effect,get:missing,2,effect,get:match,2,effect,2,nil,store,0,store,6,backup,backup")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let input = Chunk::decode(&chunk.encode(foreign)?)?;
  let solved = solve_roundtrip(&input, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&input.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn solves_locals_retained_across_guard_conditions() -> Result<()> {
  let sample = r#"
    function Scan(reader)
      for i = 1, 4 do
        local widget = reader(i)
        if not widget then break end
        local count = widget.count
        if count ~= 0 then
          break
        else
          widget:Hide()
        end
      end
    end

    function Match(model, target)
      if model.enabled and model.state == "active" then
        local id = model.node:GetID()
        if id == target then
          model.state = "hidden"
          model.node:Hide()
        end
      end
    end

    function Compare(limit, current, visit)
      local id = userID
      if id == current() and limit > 0 then
        visit(limit)
      end
    end

    function Confirm(show, item, update)
      if show and item:IsVisible() then
        local accepted = item:ApplyStyle()
        if accepted then
          update(item)
        end
      end
    end

    function TailGate(node, visit)
      local amount = node.amount
      if 0 < amount then
        return visit(node)
      end
      return "closed"
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(value) trace[#trace + 1] = value end
    local function widget(count)
      return setmetatable({ Hide = function() add("hide") end }, {
        __index = function(_, key) add(key .. ":" .. count); return count end
      })
    end
    local row = {widget(0), widget(1), widget(0)}
    Scan(function(i) add("row:" .. i); return row[i] end)
    assert(table.concat(trace, ",") == "row:1,count:0,hide,row:2,count:1")
    local node = { GetID = function() add("id"); return 10, 20 end,
                   Hide = function() add("hide node") end }
    local model = { enabled = false, state = "active", node = node }
    Match(model, 10)
    model.enabled = true
    Match(model, 20)
    assert(model.state == "active")
    Match(model, 10)
    assert(model.state == "hidden")
    userID = 10
    Compare(3, function() add("current"); userID = 20; return 10 end,
      function(limit) add("visit:" .. limit) end)
    local item = { IsVisible = function() add("visible"); return true end,
                   ApplyStyle = function() add("applyStyle"); return false, true end }
    Confirm(false, item, function() error("disabled") end)
    Confirm(true, item, function() error("rejected") end)
    local visit = function(value) add("tail"); return value.amount, "open" end
    local amount, state = TailGate({amount = 3}, visit)
    assert(amount == 3 and state == "open")
    assert(TailGate({amount = 0}, visit) == "closed")
    local result = table.concat(trace, ",")
    assert(result == "row:1,count:0,hide,row:2,count:1,id,id,hide node,current,visit:3,visible,applyStyle,tail")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let input = Chunk::decode(&chunk.encode(foreign)?)?;
  let solved = solve_roundtrip(&input, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&input.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn solves_register_placement_of_returned_and_assigned_values() -> Result<()> {
  let sample = r#"
    function ReturnBool(arg, probe)
      local result = false
      local config = probe(arg)
      if not config then
        result = true
        return result
      end
      if config.enabled then
        result = config.enabled
      end
      return result
    end

    function ReturnConst(arg, probe)
      local result = 1
      if probe(arg) then
        result = -3
        return result
      end
      return result
    end

    function ReturnCopy(a, b, defer)
      local result = false
      if not defer() then
        return result
      end
      if b then
        defer("yes")
      else
        defer("no")
      end
      result = a
      return result
    end

    function StoreResult(t, obj, read)
      if read then
        local x = t.x or 7
        obj:SetX(x)
        x = x - obj:GetWidth() - 10
        t.x = x
      end
    end

    function AssignPrefix(arg)
      local result, prefix, tail = 0, 0, 0
      local x = arg[1]
      local y = arg[2]
      local z = arg[3]
      tail = y * 3 + z * 4
      prefix = x * 5 + y * 6 + z * 7
      result = prefix + tail * 0.5
      return result
    end

    function StagedArithmetic(obj, offset, use)
      local x, y = obj:GetPos()
      local w, h = obj:GetSize()
      do
        local shifted = x + w / 2
        x = shifted
      end
      use(x, y, offset, h)
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(value) trace[#trace + 1] = value end
    local function defer(label) add(label or "ready"); return true end
    local lookup = { enabled = "enabled" }
    local function probe(key) if key then return lookup end end
    assert(ReturnBool(false, probe) == true)
    assert(ReturnBool(true, probe) == "enabled")
    assert(ReturnConst(false, probe) == 1 and ReturnConst(true, probe) == -3)
    assert(ReturnCopy(lookup, true, defer) == lookup)
    assert(ReturnCopy(nil, false, defer) == nil)
    assert(ReturnCopy(lookup, false, function() end) == false)
    local obj = {
      SetX = function(_, x) add("set:" .. x) end,
      GetWidth = function() add("width"); return 3 end,
      GetPos = function() add("pos"); return 17, 23 end,
      GetSize = function() add("size"); return 6, 43 end,
    }
    local t = setmetatable({}, {
      __index = function(_, k) add("read:" .. k); return 34 end,
      __newindex = function(_, k, v) add(k .. ":" .. v) end,
    })
    StoreResult(t, obj, false)
    StoreResult(t, obj, true)
    assert(AssignPrefix({2, 3, 4}) == 68.5)
    StagedArithmetic(obj, 31, function(...) add(table.concat({...}, ":")) end)
    local result = table.concat(trace, ",")
    assert(result == "ready,yes,ready,no,read:x,set:34,width,x:21,pos,size,20:23:31:43")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 2,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  let expected = run(&original, exercise)?;
  for layout in [chunk.layout, foreign] {
    let input = Chunk::decode(&chunk.encode(layout)?)?;
    let solved = solve_roundtrip(&input, |source| {
      Chunk::decode(&lua.load(source).into_function()?.dump(true))
    })?;
    let source = String::from_utf8(solved.source)?;
    assert!(solved.solved, "{source}");
    compare_executable(&input.main, &solved.compiled.main, &source);
    assert_eq!(run(source.as_bytes(), exercise)?, expected);
  }
  Ok(())
}

#[test]
fn solves_separate_logical_assignments_and_guards_before_else() -> Result<()> {
  let sample = r#"
    function Initialize(mode, obj)
      local selected = obj.first or obj.second
      selected = selected or obj.third
      if mode == 1 then return selected end
      return selected, selected
    end

    function Update(mode, obj, read, value)
      if mode == 1 then
        if not value then value = obj.first end
      elseif mode == 2 then
        value = read("other")
      end
      return value or 0
    end
  "#;
  let exercise = r#"
    local calls, values = {}, { first = false, second = "second", third = "third" }
    local obj = setmetatable({}, { __index = function(_, key)
      calls[#calls + 1] = key
      return values[key]
    end })
    local function read(key)
      calls[#calls + 1] = key
      return 12, 24
    end
    local first, second = Initialize(0, obj)
    assert(first == "second" and second == first)
    values.second = nil
    assert(Initialize(1, obj) == "third")
    assert(Update(1, obj, read, 7) == 7)
    assert(Update(1, obj, read, false) == 0)
    assert(Update(2, obj, read, true) == 12)
    assert(Update(0, obj, read, "old") == "old")
    local log = table.concat(calls, ",")
    assert(log == "first,second,first,second,third,first,other")
    return log
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved && solved.attempts >= 2, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn recovers_shared_terminal_guards_with_and_without_an_explicit_else() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function invoke(first, second, value)
      local function check(label)
        trace[#trace + 1] = label
        if label == "first" then return first end
        return second
      end
      local function read(label)
        trace[#trace + 1] = label
        return value
      end
      local function mark(label)
        trace[#trace + 1] = label
        return label, "extra"
      end
      return Select(check, read, mark)
    end
    assert(select('#', invoke(false, true, 4)) == 1)
    assert(invoke(true, true, 4) == nil)
    assert(invoke(true, false, 4) == nil)
    local value, extra = invoke(true, false, nil)
    assert(value == "pass" and extra == "extra")
    local calls = table.concat(trace, ",")
    assert(calls == "first,first,second,first,second,value,first,second,value,pass")
    return calls
  "#;
  for ending in [
    "return nil end\nreturn mark('pass')",
    "return nil else return mark('pass') end",
  ] {
    let sample = format!(
      "function Select(check, read, mark)
         if not check('first') or check('second') or (read('value') or 0) >= 1 then
           {ending}
       end"
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn solves_branch_and_loop_locals_reused_by_later_bindings() -> Result<()> {
  let sample = r#"
    function Build(mode, load)
      local adapter
      if mode == 2 then
        adapter = nil
      elseif mode == 1 then
        local ok, result = pcall(load)
        if ok then adapter = result end
      end
      local arithmetic = adapter and adapter.math or math
      local strings = adapter and adapter.string or string
      local values = {}
      for index = 1, 3 do
        local key = strings.char(index + 64)
        values[key] = index
        values[key .. key] = index + 1
      end
      local first, second, third, fourth = "a", "b", "c", "d"
      local label = {name = "lookup"}
      return function(key)
        return label.name .. first .. second .. third .. fourth,
          arithmetic.floor(3.75), values[key], strings.upper(key)
      end
    end

    function Keep(allowed, load)
      local value
      if allowed then value = load() end
      local read = function() return value end
      local observed = read()
      value = "later"
      return observed, read
    end
  "#;
  let exercise = r#"
    local events = {}
    local function load()
      events[#events + 1] = "load"
      return {
        math = {floor = function(x) return math.floor(x) + 1 end},
        string = {
          char = function(n) return string.char(n + 2) end,
          upper = string.upper
        }
      }
    end
    local custom = Build(1, load)
    local built_in = Build(2, function() error("unused") end)
    local fallback = Build(1, function() error("fallback") end)
    local skipped = Build(0, function() error("skipped") end)
    local label, number, value, key = custom("CC")
    assert(label == "lookupabcd" and number == 4 and value == 2 and key == "CC")
    label, number, value, key = built_in("B")
    assert(label == "lookupabcd" and number == 3 and value == 2 and key == "B")
    assert(select(3, fallback("CC")) == 4)
    assert(select(3, skipped("CC")) == 4)
    local old, read = Keep(true, function() return "early" end)
    assert(old == "early" and read() == "later")
    old, read = Keep(false, function() error("unused") end)
    assert(old == nil and read() == "later")
    return table.concat(events, ",")
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let source = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let text = String::from_utf8(source.source)?;
  assert!(source.solved, "{text}");
  assert!(
    text
      .lines()
      .any(|line| line.starts_with("    local ") && line.contains(" = pcall(")),
    "{text}"
  );
  assert!(text.contains("elseif"), "{text}");
  compare_executable(&chunk.main, &source.compiled.main, &text);
  assert_eq!(run(&original, exercise)?, run(text.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn solves_a_terminal_loop_return_with_iteration_locals() -> Result<()> {
  let sample = r#"
    function Search(position, subject, probe)
      local selected = subject:Lookup("first")
      selected.value = position
      while true do
        local token
        position, token = subject.scan(position)
        if token == "stop" then return position end
        local left, right
        position, left, right = probe(position)
        if position then return left, right, position end
      end
    end

    function Optional(enabled, fetch, limit)
      if enabled then
        while true do
          if fetch() then return limit end
        end
      else
        return 0
      end
    end

    function WithBreak(check)
      local total = 0
      repeat
        total = total + 1
        if total == 3 then break end
      until check(total)
      return total
    end
  "#;
  let exercise = r#"
    local events = {}
    local function search(stop)
      local iterations = 0
      local slot = {}
      local subject = {
        Lookup = function(_, label)
          assert(label == "first")
          return slot
        end,
        scan = function(position)
          assert(slot.value == 0)
          iterations = iterations + 1
          events[#events + 1] = tostring(position)
          return iterations, stop and iterations == 2 and "stop" or "read"
        end,
      }
      return Search(0, subject, function(position)
        if position == 1 then return false, "previous", "unused" end
        return position, nil, "right"
      end)
    end
    local left, right, position = search(false)
    assert(left == nil and right == "right" and position == 2)
    assert(select('#', search(true)) == 1 and search(true) == 2)
    local checks = 0
    local function ready()
      checks = checks + 1
      return checks == 2
    end
    assert(Optional(false, ready, 9) == 0 and checks == 0)
    assert(Optional(true, ready, 9) == 9 and checks == 2)
    assert(WithBreak(function(value) return value == 2 end) == 2)
    assert(WithBreak(function() return false end) == 3)
    return table.concat(events, ",")
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let input = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&input, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  assert_eq!(source.matches("while true do").count(), 2, "{source}");
  let (receiver, _) = source
    .lines()
    .find(|line| line.contains(":Lookup(\"first\")"))
    .and_then(|line| line.trim().strip_prefix("local "))
    .and_then(|declaration| declaration.split_once(" = "))
    .with_context(|| source.clone())?;
  assert!(
    source.contains(&format!("{receiver}.value = position")),
    "{source}"
  );
  compare_executable(&input.main, &solved.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn retains_a_nil_slot_below_guarded_loop_controls() -> Result<()> {
  let sample = r#"
    function Collect(items, emit, forward, total)
      local problem
      if forward then
        total = total + 1
        for i = 1, #items do
          total, problem = emit(total, items[i])
          if not total then return nil, problem end
        end
      else
        for _, item in ipairs(items) do
          total, problem = emit(total, item)
          if not total then return nil, problem end
        end
      end
      return total
    end
  "#;
  check(
    sample,
    r#"
      local events = {}
      local function emit(total, item)
        events[#events + 1] = total .. ":" .. item
        if item == 0 then return nil, "zero" end
        return total + item
      end
      assert(Collect({2, 3}, emit, false, 5) == 10)
      assert(Collect({2, 3}, emit, true, 5) == 11)
      local total, problem = Collect({2, 0, 3}, emit, true, 5)
      assert(total == nil and problem == "zero")
      assert(Collect({}, emit, false, 5) == 5)
      return table.concat(events, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_nil_locals_below_an_adjacent_field() -> Result<()> {
  let sample = r#"
    function ReportCoordinates(point)
      local view = point.GetView()
      local effect, reserved = nil
      local x = point.x
      local y = point.y
      local z = point.z
      if x and y and z then
        effect = view.MakeEffect(x, y, z)
      end
      if effect then
        ReportEffect(effect)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local view = {MakeEffect = function(x, y, z)
      trace[#trace + 1] = "effect"
      return x + y + z
    end}
    local point = {GetView = function()
      trace[#trace + 1] = "view"
      return view
    end}
    local coordinates = {x = 0, y = 3, z = 7}
    setmetatable(point, {__index = function(_, key)
      trace[#trace + 1] = key
      return coordinates[key]
    end})
    function ReportEffect(effect) trace[#trace + 1] = effect end
    ReportCoordinates(point)
    coordinates.y = nil
    ReportCoordinates(point)
    local events = table.concat(trace, ",")
    assert(events == "view,x,y,z,effect,10,view,x,y,z")
    return events
  "#;
  check(
    sample,
    exercise,
    &[".GetView()", ".MakeEffect(", "ReportEffect("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_branch_assignments_and_their_surrounding_slots() -> Result<()> {
  let sample = r#"
    function ReportFee(status)
      local blocked = status == 1 or status == true
      if blocked then
        local fee = Config.Fee
        Report(fee)
        Report(fee + 1)
      end
    end

    function ReportRoll()
      local selected = 0
      local result = Roll()
      if result > 50 then selected = 1 end
      Report(selected)
    end

    function ReportMap(view, count)
      local restricted = false
      local map = view.Map
      if not view.Available or map == 6 then
        restricted = true
        count = 1
      end
      for index = 1, count do
        Report(index)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Report(value) trace[#trace + 1] = value end
    Config = setmetatable({}, {__index = function(_, key)
      assert(key == "Fee")
      trace[#trace + 1] = "fee"
      return 9
    end})
    ReportFee(false)
    ReportFee("1")
    ReportFee(true)
    ReportFee(1)
    local roll = 50
    function Roll()
      trace[#trace + 1] = "roll"
      return roll
    end
    ReportRoll()
    roll = 51
    ReportRoll()
    ReportMap({Available = true, Map = 5}, 3)
    ReportMap({Available = false, Map = 5}, 3)
    ReportMap({Available = true, Map = 6}, 3)
    local events = table.concat(trace, ",")
    assert(events == "fee,9,10,fee,9,10,roll,0,roll,1,1,2,3,1,1")
    return events
  "#;
  check(sample, exercise, &["Report(", "Roll()", "for "])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_guard_result_below_the_next_table_local() -> Result<()> {
  let sample = r#"
    function FillRecords(member, entries, result)
      for _, entry in pairs(entries) do
        local selected = false
        local chosen = member.Get(entry.key)
        if chosen == entry.expected then selected = true end
        local samples = {}
        for _, rule in ipairs(entry.rules) do
          if rule.include then
            local amount = member.Read(rule.id)
            table.insert(samples, amount)
          end
        end
        table.insert(result, {selected = selected, values = samples})
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local member = {
      Get = function(key)
        trace[#trace + 1] = "get:" .. key
        return key == "owned" and 7 or 0
      end,
      Read = function(id)
        trace[#trace + 1] = "read:" .. id
        return id * 3
      end,
    }
    local entries = {
      {key = "owned", expected = 7, rules = {
        {include = true, id = 5},
        setmetatable({include = false}, {__index = function() error("excluded rule read") end}),
      }},
      {key = "missing", expected = 7, rules = {}},
    }
    local result = {}
    FillRecords(member, {}, result)
    assert(#result == 0 and #trace == 0)
    FillRecords(member, entries, result)
    assert(result[1].selected and #result[1].values == 1 and result[1].values[1] == 15)
    assert(result[2].selected == false and #result[2].values == 0)
    assert(result[1].values ~= result[2].values)
    local calls = table.concat(trace, ",")
    assert(calls == "get:owned,read:5,get:missing")
    return calls
  "#;
  check(sample, exercise, &[".Get(", " = {}"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_scalar_local_reassigned_by_a_returned_call() -> Result<()> {
  let sample = r#"
    function ReplaceDefault(subject)
      local value = 1
      value = Read(subject)
      return value
    end
    function ReplaceFlag(subject)
      local value = false
      value = subject:read()
      return value
    end
  "#;
  let exercise = r##"
    local subject = {}
    local trace = {}
    function Read(value)
      assert(value == subject)
      trace[#trace + 1] = "read"
      return nil, 4
    end
    function subject:read()
      assert(self == subject)
      trace[#trace + 1] = "method"
      return false, 8
    end
    local function checkResult(expected, ...)
      assert(select("#", ...) == 1 and (...) == expected)
    end
    checkResult(nil, ReplaceDefault(subject))
    checkResult(false, ReplaceFlag(subject))
    assert(table.concat(trace, ",") == "read,method")
    return "single result"
  "##;
  check(sample, exercise, &[" = 1", " = false"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_an_overwritten_scalar_in_the_slot_above_a_call_result() -> Result<()> {
  let sample = r#"
    function Paint(panel, count, total)
      local width = panel:GetWidth()
      local filled = 0
      if count and total and total ~= 0 then
        if count > total then
          count = total
        end
        filled = count / total
        panel:Move(filled * width)
      end
    end
  "#;
  check(
    sample,
    r#"
      local moves, widthReads = {}, 0
      local panel = {}
      function panel:GetWidth()
        widthReads = widthReads + 1
        return 120
      end
      function panel:Move(x) moves[#moves + 1] = x end
      Paint(panel, 3, 4)
      Paint(panel, 5, 4)
      Paint(panel, 4, 0)
      assert(widthReads == 3 and #moves == 2 and moves[1] == 90 and moves[2] == 120)
      return table.concat(moves, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_terminal_scalar_after_a_call_result() -> Result<()> {
  let sample = r#"
    function Finish()
      local value = Read()
      local unused = 0
    end
  "#;
  check(
    sample,
    r#"
      local reads = 0
      function Read() reads = reads + 1; return reads end
      assert(select('#', Finish()) == 0)
      assert(select('#', Finish()) == 0 and reads == 2)
      return tostring(reads)
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_terminal_scalar_after_a_returning_guard() -> Result<()> {
  let sample = r#"
    function Inspect(id)
      local entry = FindEntry(id)
      if not entry then return end
      local unused = false
    end
  "#;
  check(
    sample,
    r#"
      local checks = {}
      function FindEntry(id)
        checks[#checks + 1] = id
        if id == "Bo" then return {id = id} end
      end
      assert(select('#', Inspect("Ari")) == 0)
      assert(select('#', Inspect("Bo")) == 0)
      local result = table.concat(checks, ",")
      assert(result == "Ari,Bo")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_an_overwritten_scalar_below_the_loop_controls() -> Result<()> {
  let sample = r#"
    function LayoutRows(widths)
      local cursor = 5
      local previous = 0
      for _, width in ipairs(widths) do
        if cursor + width > 10 then
          previous = 0
          cursor = 5
        end
        PlaceRow(cursor)
        cursor = cursor + width
        previous = cursor
      end
      return previous
    end
  "#;
  check(
    sample,
    r#"
      local positions = {}
      function PlaceRow(x) positions[#positions + 1] = x end
      assert(LayoutRows({}) == 0)
      assert(LayoutRows({2, 2}) == 9)
      assert(LayoutRows({3, 4, 2}) == 7)
      local result = table.concat(positions, ",")
      assert(result == "5,7,5,5,5")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_scalar_write_to_a_local_read_in_the_other_branch() -> Result<()> {
  let sample = r#"
    function CheckTarget(member)
      local allowed = 1
      local target = member.GetTarget()
      if not target then
        allowed = 0
        member.PlayCue()
      else
        if target.Blocked then allowed = 0 end
        if allowed == 1 then member.Apply(target) end
      end
    end
  "#;
  check(
    sample,
    r#"
      local target, trace = nil, {}
      local member = {
        GetTarget = function() return target end,
        PlayCue = function() trace[#trace + 1] = "sound" end,
        Apply = function(selected)
          assert(selected == target and not selected.Blocked)
          trace[#trace + 1] = selected.name
        end,
      }
      CheckTarget(member)
      target = {name = "blocked", Blocked = true}
      CheckTarget(member)
      target = {name = "ready"}
      CheckTarget(member)
      local result = table.concat(trace, ",")
      assert(result == "sound,ready")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_copy_from_a_loop_branch_input_to_an_outer_local() -> Result<()> {
  let sample = r#"
    function HighestScore(rows)
      local best, selected = 0, nil
      for _, row in ipairs(rows) do
        local candidate = ReadEntry(row)
        local score = ScoreEntry(candidate)
        if score > best then
          best = score
          selected = candidate
        end
      end
      return best
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      function ReadEntry(score)
        trace[#trace + 1] = "entry:" .. score
        return {score = score}
      end
      function ScoreEntry(entry)
        trace[#trace + 1] = "score:" .. entry.score
        return entry.score
      end
      assert(HighestScore({}) == 0)
      assert(HighestScore({4, 2, 7}) == 7)
      local result = table.concat(trace, ",")
      assert(result == "entry:4,score:4,entry:2,score:2,entry:7,score:7")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_field_receiver_slot_before_multiple_call_results() -> Result<()> {
  let sample = r#"
    function DrawPreview(panel, score)
      local image = panel:Lookup("Image")
      image.description = FormatScore(score)
      local path, frame = PreviewTexture(score)
      panel:Draw(path, frame)
    end
  "#;
  check(
    sample,
    r#"
      local trace, image = {}, {}
      local panel = {}
      function panel:Lookup(name)
        assert(self == panel and name == "Image")
        trace[#trace + 1] = "lookup"
        return image
      end
      function FormatScore(score)
        trace[#trace + 1] = "format:" .. score
        return "score=" .. score
      end
      function PreviewTexture(score)
        assert(image.description == "score=" .. score)
        trace[#trace + 1] = "texture:" .. score
        return "image", score + 2
      end
      function panel:Draw(path, frame)
        assert(self == panel and path == "image")
        trace[#trace + 1] = "draw:" .. frame
      end
      DrawPreview(panel, 7)
      local result = table.concat(trace, ",")
      assert(result == "lookup,format:7,texture:7,draw:9")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_loop_comparison_local_below_a_nested_call() -> Result<()> {
  let sample = r#"
    local categories = {EXPLORE = 7}
    function Explore(rows)
      local total, acquired = 0, 0
      for _, sample in pairs(rows) do
        for _, source in pairs(sample.sources) do
          local kind = tonumber(source)
          if kind == categories.EXPLORE then
            total = total + 1
            if Acquired(sample.id) then acquired = acquired + 1 end
          end
        end
      end
      return total, acquired
    end
  "#;
  check(
    sample,
    r#"
      local checks = {}
      function Acquired(id)
        checks[id] = (checks[id] or 0) + 1
        return id == 184
      end
      local total, acquired = Explore({})
      assert(total == 0 and acquired == 0 and next(checks) == nil)
      total, acquired = Explore({
        {id = 184, sources = {"7", "5", "7"}},
        {id = 213, sources = {"7", "6"}},
        {id = 251, sources = {"5"}},
      })
      assert(total == 3 and acquired == 2)
      assert(checks[184] == 2 and checks[213] == 1 and checks[251] == nil)
      return total .. "/" .. acquired
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn scopes_arm_locals_independently_of_mixed_literal_returns() -> Result<()> {
  let sample = r#"
    local kinds = {PATTERN = 1, LAYOUT = 2}
    function CanHide(goods)
      local detail = goods.detail
      if goods.kind == kinds.PATTERN then
        local member = FindMember()
        if not member then return end
        local profile = FindProfile(member)
        local picker = GetPatternPicker()
        local count = picker.Count(profile, detail)
        if count > 0 then return true end
      elseif goods.kind == kinds.LAYOUT then
        local member = FindMember()
        if not member then return end
        local picker = GetLayoutPicker()
        local count = picker.Count(detail)
        if count > 0 then return nil, true end
      end
      return false, false
    end
  "#;
  check(
    sample,
    r#"
      local actor, trace = nil, {}
      function FindMember() return actor end
      function FindProfile(member) return member.profile end
      function GetPatternPicker()
        return {Count = function(profile, detail)
          assert(profile == "Ari")
          trace[#trace + 1] = "pattern:" .. detail
          return detail == 18 and 1 or 0
        end}
      end
      function GetLayoutPicker()
        return {Count = function(detail)
          trace[#trace + 1] = "layout:" .. detail
          return detail == 27 and 1 or 0
        end}
      end
      assert(select('#', CanHide({kind = 1, detail = 18})) == 0)
      actor = {profile = "Ari"}
      assert(CanHide({kind = 1, detail = 18}) == true)
      local first, second = CanHide({kind = 2, detail = 27})
      assert(first == nil and second == true)
      first, second = CanHide({kind = 2, detail = 99})
      assert(first == false and second == false)
      local result = table.concat(trace, ",")
      assert(result == "pattern:18,layout:27,layout:99")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_the_guard_local_of_a_conditional_field_write() -> Result<()> {
  let sample = r#"
    function UpdateState(item)
      local button = item.button
      local allowed = CanStoreChoice(item.kind, item.id)
      button.disabled = not allowed or item.owned
      PaintState(button)
    end

    function UpdateStateInline(item)
      local button = item.button
      button.disabled = not CanStoreChoice(item.kind, item.id) or item.owned
      PaintState(button)
    end
  "#;
  check(
    sample,
    r#"
      local allowed, owned, disabled
      local trace = {}
      local button = setmetatable({}, {__newindex = function(_, key, value)
        assert(key == "disabled")
        trace[#trace + 1] = "store"
        disabled = value
      end})
      local item = setmetatable({button = button, kind = "pattern", id = 18}, {__index = function(_, key)
        assert(key == "owned")
        trace[#trace + 1] = "owned"
        return owned
      end})
      function CanStoreChoice(kind, id)
        assert(kind == "pattern" and id == 18)
        trace[#trace + 1] = "check"
        return allowed
      end
      function PaintState(value)
        assert(value == button)
        trace[#trace + 1] = "paint"
      end
      local function checkState(update, mayStore, ownership, expected, expectedTrace)
        allowed, owned, trace = mayStore, ownership, {}
        update(item)
        assert(disabled == expected and table.concat(trace, ",") == expectedTrace)
      end
      for _, update in ipairs({UpdateState, UpdateStateInline}) do
        checkState(update, nil, false, true, "check,store,paint")
        checkState(update, false, nil, true, "check,store,paint")
        checkState(update, true, false, false, "check,owned,store,paint")
        checkState(update, true, nil, nil, "check,owned,store,paint")
        checkState(update, "available", "owned", "owned", "check,owned,store,paint")
      end
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_member_call_result_before_its_first_field_write() -> Result<()> {
  let sample = r#"
    function Update(owner, record, id)
      if record.id == id then
        local unlocked = owner.IsUnlocked(id)
        record.unlocked = unlocked
        return
      end
    end

    function UpdateInline(owner, record, id)
      if record.id == id then
        record.unlocked = owner.IsUnlocked(id)
        return
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, unlocked, stored
      local owner = setmetatable({}, {__index = function(_, key)
        assert(key == "IsUnlocked")
        trace[#trace + 1] = "member"
        return function(id)
          assert(id == 18)
          trace[#trace + 1] = "call"
          return unlocked
        end
      end})
      local record = setmetatable({id = 18}, {__newindex = function(_, key, value)
        assert(key == "unlocked")
        trace[#trace + 1] = "store"
        stored = value
      end})
      for _, update in ipairs({Update, UpdateInline}) do
        for _, value in ipairs({true, false, "unlocked"}) do
          trace, unlocked = {}, value
          update(owner, record, 99)
          assert(#trace == 0)
          update(owner, record, 18)
          assert(stored == value and table.concat(trace, ",") == "member,call,store")
        end
      end
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_field_assignment_call_results_with_fixed_arguments() -> Result<()> {
  let sample = r#"
    function Member(owner, entry, first, last)
      local result = owner.Lookup(first, last)
      entry.ready = result
    end
    function Method(owner, entry, first, last)
      local result = owner:Lookup(first, last)
      entry.ready = result
    end
    function NoArguments(owner, entry)
      local result = owner.Lookup()
      entry.ready = result
    end
    function Inline(owner, entry, first, last)
      entry.ready = owner:Lookup(first, last)
    end
  "#;
  check(
    sample,
    r#"
      local owner, entry, tested, observed, trace
      owner = setmetatable({}, {__index = function(_, key)
        assert(key == 'Lookup')
        trace[#trace + 1] = 'lookup'
        return function(...)
          local n = select('#', ...)
          local first, last = ...
          if n == 3 then assert(first == owner); first, last = select(2, ...) end
          if n ~= 0 then assert(first == false and last == 18) end
          trace[#trace + 1] = tostring(n)
          return tested, 'extra result'
        end
      end})
      entry = setmetatable({}, {__newindex = function(_, key, value)
        assert(key == 'ready')
        trace[#trace + 1] = 'store'
        observed = value
      end})
      local function run(update, value, expected)
        tested, trace = value, {}
        update(owner, entry, false, 18)
        assert(observed == value and table.concat(trace, ',') == expected)
      end
      run(Member, false, 'lookup,2,store')
      run(Method, 'ready', 'lookup,3,store')
      run(NoArguments, nil, 'lookup,0,store')
      run(Inline, false, 'lookup,3,store')
      return 'ok'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_call_results_when_argument_constants_precede_the_store_key() -> Result<()> {
  let sample = r#"
    function StoreInField(owner, record, value)
      local result = owner:Lookup(value, 24)
      record.ready = result
    end
    function StoreInGlobal(owner, value)
      local result = owner.Fetch(value, 48)
      WindowState = result
    end
    function StoreInline(owner, record, value)
      record.ready = owner:Lookup(value, 24)
    end
    function StoreAfterMemberWasUsed(owner, record, value)
      owner.Lookup(value)
      local result = owner.Lookup(value, Rows.Id)
      record.ready = result
    end
  "#;
  check(
    sample,
    r#"
      local trace, observed = {}
      local function log(entry) trace[#trace + 1] = entry end
      local owner = {}
      function owner.Lookup(first, second, third)
        if first == owner then
          assert(second == 'item' and third == 24)
          log('method')
          return false
        end
        assert(first == 'item')
        log(second or 'lookup')
        return second
      end
      function owner.Fetch(first, second)
        assert(first == 'item' and second == 48)
        log('fetch')
        return nil
      end
      Rows = setmetatable({}, {__index = function(_, key)
        assert(key == 'Id')
        log('id')
        return 'row'
      end})
      local record = setmetatable({}, {__newindex = function(_, key, value)
        assert(key == 'ready')
        observed = value
        log('field')
      end})
      setmetatable(_G, {__newindex = function(_, key, value)
        assert(key == 'WindowState')
        observed = value
        log('global')
      end})
      StoreInField(owner, record, 'item')
      assert(observed == false)
      StoreInGlobal(owner, 'item')
      assert(observed == nil)
      StoreInline(owner, record, 'item')
      assert(observed == false)
      StoreAfterMemberWasUsed(owner, record, 'item')
      assert(observed == 'row')
      local result = table.concat(trace, ',')
      assert(result == 'method,field,fetch,global,method,field,lookup,id,row,field')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_stored_choice_before_reassignment() -> Result<()> {
  let sample = r#"
    function Resolve(key, fallback)
      key = Normalize(key)
      local rows = SelectRows()
      local found = rows and rows[key]
      found = found or Cache and Cache.current
      return found and found.label or "unknown"
    end
  "#;
  let direct = sample.replace("Cache and Cache.current", "fallback");
  let exercise = r#"
    local trace, rows = {}
    function Normalize(key)
      trace[#trace + 1] = "normalize"
      return key:lower()
    end
    function SelectRows()
      trace[#trace + 1] = "select"
      return rows
    end
    Cache = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return {label = "cache"}
    end})
    local fallback = {label = "fallback"}
    trace[#trace + 1] = Resolve("FIRST", fallback)
    rows = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      if key == "first" then return {label = "row"} end
      return false
    end})
    trace[#trace + 1] = Resolve("FIRST", fallback)
    trace[#trace + 1] = Resolve("SECOND", fallback)
    Cache = false
    trace[#trace + 1] = Resolve("SECOND", false)
    return table.concat(trace, ',')
  "#;
  for variant in [sample, &direct] {
    check_executable_roundtrip(variant)?;
    check(variant, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn retains_a_stored_result_below_the_next_operand_frame() -> Result<()> {
  let sample = r#"
    local state = {}

    function BindCallback(target, key, label)
      local callback = function() return label end
      target[key] = callback
      state.ready = true
      return target
    end

    function SaveValue(target, key, producer, expected)
      local value = producer()
      target[key] = value
      if expected == state then
        return state.ready
      end
      return false
    end

    function CurrentState()
      return state
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local state = CurrentState()
      local target = setmetatable({}, {__newindex = function(_, key, value)
        trace[#trace + 1] = key .. '=' .. tostring(type(value) == 'function' and value() or value)
      end})
      setmetatable(state, {__newindex = function(t, key, value)
        assert(key == 'ready')
        trace[#trace + 1] = 'ready'
        rawset(t, key, value)
      end})
      assert(BindCallback(target, 'callback', 'captured') == target)
      assert(SaveValue(target, 'result', function() return false, 99 end, state))
      assert(not SaveValue(target, 'result', function() return nil end, {}))
      local result = table.concat(trace, ',')
      assert(result == 'callback=captured,ready,result=false,result=nil')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_open_arguments_nil_reservations_and_staged_store_order() -> Result<()> {
  let sample = r#"
    local rows = {}

    function Choose(record, convert, finish)
      local value = record and finish(0, convert(record.amount or 0)) or 0
      return value
    end

    function WithExtra(record, extra, finish)
      local value = record and finish(record.amount or 0, extra()) or 0
      return value
    end

    function Reserve(flag, mark)
      if flag then
        mark("before")
        local value, other
        mark("after")
        if flag == 1 then
          value = 1
          other = 2
        else
          value = 3
          other = 4
        end
        mark(value, other)
      end
    end

    function Install(out, member, index)
      local value = member.ScheduleUpdate(rows[index + 1].duration, "sample.lua", rows[index + 1].period, index + 1)
      out.customValue = value
    end

    function SetRows(config)
      rows = config
    end

    function Nested(groups)
      return {
        [1] = { name = groups.names[1], active = true },
        [2] = { name = groups.names[2], active = false },
      }
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function mark(...)
        for i = 1, select('#', ...) do
          trace[#trace + 1] = tostring(select(i, ...))
        end
        return false
      end
      local function convert(value)
        mark('convert', value)
        return value, nil, 9
      end
      local function extra()
        mark('extra')
        return nil, false
      end
      assert(Choose(nil, convert, mark) == 0)
      assert(Choose({}, convert, mark) == 0)
      assert(WithExtra({amount = false}, extra, mark) == 0)
      Reserve(nil, mark)
      Reserve(1, mark)
      Reserve(2, mark)
      SetRows({setmetatable({}, {__index = function(_, key)
        mark(key)
        return 10
      end})})
      local out = setmetatable({}, {__newindex = function(_, key, value)
        mark(key, value)
      end})
      Install(out, {ScheduleUpdate = function(...)
        mark(...)
        return 12
      end}, 0)
      local nested = Nested({names = {'one', 'two'}})
      assert(nested[1].name == 'one' and nested[1].active)
      assert(nested[2].name == 'two' and not nested[2].active)
      local sequence = table.concat(trace, ',')
      assert(sequence == 'convert,0,0,0,nil,9,extra,0,nil,false,before,after,1,2,before,after,3,4,duration,period,10,sample.lua,10,1,customValue,12')
      return sequence
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn indexed_lookup_preserves_reads_of_native_captures_and_saved_receivers() -> Result<()> {
  let sample = r#"
    function Pick(rows, scores, register)
      local active = scores
      register(function(replacement) active = replacement end)
      local key = rows[1]
      local score = active[rows[1]].score or 0
      return key, score
    end

    function Snapshot(rows, scores, register)
      local active = scores
      register(function(replacement) active = replacement end)
      local saved = active
      local key = rows[1]
      local score = saved[key].score or 0
      return score
    end
  "#;
  check(
    sample,
    r#"
      local trace, replace = {}
      local function register(callback) replace = callback end
      local function scores(label, value)
        return setmetatable({}, {__index = function(_, key)
          trace[#trace + 1] = label .. key
          return {score = value}
        end})
      end
      local old, new = scores('old:', 2), scores('new:', 5)
      local rows = setmetatable({}, {__index = function()
        trace[#trace + 1] = 'row'
        replace(new)
        return 'a'
      end})
      local key, score = Pick(rows, old, register)
      assert(key == 'a' and score == 5)
      assert(Snapshot(rows, old, register) == 2)
      local result = table.concat(trace, ',')
      assert(result == 'row,row,new:a,row,old:a')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn guard_edges_preserve_local_slots_until_the_next_allocation() -> Result<()> {
  let sample = r#"
    function Inspect(target, read, report)
      local difference = target.last - target.first
      if difference == 0 then
        target.ready = true
      end
      if target.first == 0 then
        target.empty = true
      end
      report(target.ready)

      local count = 0
      do
        local item = read()
        count = item.count
        if count >= 3 then
          report(count)
          return count
        end
      end
      report("later")
      return count
    end

    function Select(rank, selectItem, check, report)
      if rank() == 1 then
        local selected = selectItem()
        if selected then
          local count = 1
          if check() then
            count = count + 1
          end
          report(count)
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function report(value) trace[#trace + 1] = tostring(value) end
      local function inspect(first, last, count)
        local target = setmetatable({}, {__index = function(_, key)
          report(key)
          if key == 'first' then return first end
          if key == 'last' then return last end
        end})
        assert(Inspect(target, function()
          report('read')
          return setmetatable({}, {__index = function(_, key)
            report(key)
            return count
          end})
        end, report) == count)
      end
      local function probe(label, value)
        return function() report(label); return value end
      end
      inspect(0, 0, 3)
      inspect(1, 2, 2)
      Select(probe('rank', 0), probe('select', true), probe('check', true), report)
      Select(probe('rank', 1), probe('select', false), probe('check', true), report)
      Select(probe('rank', 1), probe('select', {}), probe('check', true), report)
      local result = table.concat(trace, ',')
      assert(result == 'last,first,first,true,read,count,3,last,first,first,ready,nil,read,count,later,rank,rank,select,rank,select,check,2')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn discarded_guard_result_releases_its_frame_before_the_next_test() -> Result<()> {
  let sample = r#"
    function Visit(allow, deny, action, nextTest, finish)
      if allow() and not deny() then
        local ignored = action()
      end
      if nextTest() then
        finish()
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function probe(label, value)
        return function()
          trace[#trace + 1] = label
          return value
        end
      end
      for _, values in ipairs({{false, true, false}, {true, true, true}, {true, false, true}}) do
        Visit(probe('allow', values[1]), probe('deny', values[2]), probe('action', 'value'),
              probe('next', values[3]), probe('finish'))
      end
      local result = table.concat(trace, ',')
      assert(result == 'allow,next,allow,deny,next,finish,allow,deny,action,next,finish')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_guard_local_before_parallel_field_assignments() -> Result<()> {
  let sample = r#"
    function Press(button)
      local name = button:GetName()
      if name == 'Dismiss' then
        current.x, current.y = current:GetPosition()
        current.pressed = true
      end
    end

    function PressInline(button)
      if button:GetName() == 'Dismiss' then
        current.x, current.y = current:GetPosition()
        current.pressed = true
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      current = setmetatable({GetPosition = function(self)
        assert(self == current)
        record('position')
        return 41, 72, 'ignored'
      end}, {__newindex = function(_, key, value)
        record(key .. '=' .. tostring(value))
      end})
      local button = {GetName = function(self)
        record('name')
        return self.name
      end}
      for _, press in ipairs({Press, PressInline}) do
        trace, button.name = {}, 'Other'
        press(button)
        assert(table.concat(trace, ',') == 'name')
        trace, button.name = {}, 'Dismiss'
        press(button)
        assert(table.concat(trace, ',') == 'name,position,y=72,x=41,pressed=true')
      end
      return 'ok'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_scalar_initializer_across_a_guard_that_uses_lower_slots() -> Result<()> {
  let sample = r#"
    function Draw(image, level, selected)
      local frame = 0
      if level > 3 then level = 3 end
      if selected then
        frame = level * 2
      else
        frame = level * 2 + 1
      end
      image:SelectFrame(frame)
    end

    function DrawWithoutInitializer(image, level, selected)
      if level > 3 then level = 3 end
      local frame
      if selected then
        frame = level * 2
      else
        frame = level * 2 + 1
      end
      image:SelectFrame(frame)
    end
  "#;
  check(
    sample,
    r#"
      local frames, image = {}, {}
      function image:SelectFrame(frame)
        assert(self == image)
        frames[#frames + 1] = frame
      end
      for _, draw in ipairs({Draw, DrawWithoutInitializer}) do
        draw(image, 1, true)
        draw(image, 2, false)
        draw(image, 7, true)
        draw(image, 7, nil)
      end
      local result = table.concat(frames, ',')
      assert(result == '2,5,6,7,2,5,6,7')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_a_callback_stored_under_a_captured_local_key() -> Result<()> {
  let sample = r#"
    local callbacks, observers = {}, {}
    function Register(key)
      if callbacks[key] then return end
      callbacks[key] = function()
        if observers[key] then observers[key](key) end
      end
      Bind(key, callbacks[key])
    end
    function SetObserver(key, callback)
      observers[key] = callback
    end
  "#;
  check(
    sample,
    r#"
      local trace, bound = {}, {}
      local function report(value) trace[#trace + 1] = value end
      function Bind(key, callback)
        assert(bound[key] == nil)
        bound[key] = callback
        report('bind:' .. key)
      end
      Register('first')
      Register('first')
      Register('second')
      bound.first()
      SetObserver('second', function(key) report('old:' .. key) end)
      bound.second()
      SetObserver('first', report)
      SetObserver('second', report)
      bound.first()
      bound.second()
      local result = table.concat(trace, ',')
      assert(result == 'bind:first,bind:second,old:second,first,second')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_field_comparison_local_across_a_scalar_write_and_else() -> Result<()> {
  let sample = r#"
    function CanUseAction(member, item)
      local eligible = false
      local info = GetActionItem(item)
      local subtype = info.subtype
      if subtype ~= 10 then
        eligible = false
      else
        local action = info.action
        if member.HasAction(action) then
          eligible = true
        end
      end
      return eligible
    end

    function CanUseActionInline(member, item)
      local eligible = false
      local info = GetActionItem(item)
      if info.subtype ~= 10 then
        eligible = false
      else
        local action = info.action
        if member.HasAction(action) then
          eligible = true
        end
      end
      return eligible
    end
  "#;
  check(
    sample,
    r#"
      local trace
      function GetActionItem(item)
        return setmetatable({}, {__index = function(_, key)
          trace[#trace + 1] = key
          return key == 'subtype' and item or 42
        end})
      end
      local member = {HasAction = function(action)
        assert(action == 42)
        trace[#trace + 1] = 'owned'
        return true
      end}
      for _, check in ipairs({CanUseAction, CanUseActionInline}) do
        trace = {}
        assert(not check(member, 9) and table.concat(trace, ',') == 'subtype')
        trace = {}
        assert(check(member, 10) and table.concat(trace, ',') == 'subtype,action,owned')
      end
      return 'ok'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_guard_local_below_continuing_field_and_call_locals() -> Result<()> {
  let sample = r#"
    function Handle()
      local command = arg0
      if command == 1 then return end
      local kind = Style.Face
      local id = FindAccessory(kind)
      if id and id ~= 0 then SaveAccessory(kind, id) end
    end

    function HandleInline()
      if arg0 == 1 then return end
      local kind = Style.Face
      local id = FindAccessory(kind)
      if id and id ~= 0 then SaveAccessory(kind, id) end
    end
  "#;
  check(
    sample,
    r#"
      local trace, accessory
      Style = setmetatable({}, {__index = function(_, key)
        assert(key == "Face")
        trace[#trace + 1] = "face"
        return "face"
      end})
      function FindAccessory(kind)
        assert(kind == "face")
        trace[#trace + 1] = "find"
        return accessory
      end
      function SaveAccessory(kind, id)
        assert(kind == "face" and id == 28)
        trace[#trace + 1] = "save"
      end
      for _, handle in ipairs({Handle, HandleInline}) do
        trace, arg0 = {}, 1
        handle()
        assert(#trace == 0)
        trace, arg0, accessory = {}, 0, 0
        handle()
        assert(table.concat(trace, ",") == "face,find")
        trace, arg0, accessory = {}, nil, 28
        handle()
        assert(table.concat(trace, ",") == "face,find,save")
      end
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_scalar_initializer_before_a_copy_into_the_same_local() -> Result<()> {
  let sample = r#"
    function Choose(panel, input)
      local window = Lookup(panel)
      if not window then return end
      local active = 0
      active = input
      window:Accept(active)
    end
  "#;
  check(
    sample,
    r#"
      local updates = {}
      function Lookup(panel)
        if panel == "closed" then return end
        return {Accept = function(_, value) updates[#updates + 1] = panel .. ":" .. value end}
      end
      Choose("Ari", 4)
      Choose("closed", 5)
      Choose("Bo", 9)
      local trace = table.concat(updates, ",")
      assert(trace == "Ari:4,Bo:9")
      return trace
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_an_unused_scalar_between_calls_to_preserve_their_bases() -> Result<()> {
  let sample = r#"
    ReadMarker("first")
    local unused = 89
    ReadMarker("second")
    function MarkerCallback() return 3 end
  "#;
  let exercise = r#"
    assert(table.concat(markers, ",") == "first,second" and MarkerCallback() == 3)
    return "two markers"
  "#;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  for optimization in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&original, &mut recovered, optimization)?;
    let source = String::from_utf8(recovered)?;
    assert_eq!(
      source.contains("89"),
      optimization == OptimizationLevel::Roundtrip
    );
    let vm = Lua::new();
    vm.load("markers = {}; function ReadMarker(value) markers[#markers + 1] = value end")
      .exec()?;
    vm.load(&source).exec()?;
    assert_eq!(vm.load(exercise).eval::<String>()?, "two markers");
  }
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_entry_parameter_copies_before_direct_constant_stores() -> Result<()> {
  let sample = r#"
    function SetRange(option, source, target)
      local configured = false
      local unused = target
      option.radius = 1280
      return
    end
    function SetCost(option, source, target)
      local unused = target
      option.cost = 13000
      return true
    end
  "#;
  check(
    sample,
    r##"
      local writes = {}
      local option = setmetatable({}, {__newindex = function(_, key, value)
        writes[#writes + 1] = key .. "=" .. value
      end})
      local function checkCost(...)
        assert(select("#", ...) == 1 and (...) == true)
      end
      assert(select("#", SetRange(option, nil, {})) == 0)
      checkCost(SetCost(option, nil, {}))
      assert(table.concat(writes, ",") == "radius=1280,cost=13000")
      return "configured"
    "##,
    &[".radius = 1280", ".cost = 13000"],
  )?;
  check_executable_roundtrip(sample)?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut optimized = Vec::new();
  reconstruct_with_optimization(&original, &mut optimized, OptimizationLevel::Readable)?;
  let compiled = Chunk::decode(&lua.load(&optimized).into_function()?.dump(false))?;
  for callback in compiled.main.children {
    assert!(callback.code.iter().all(|word| word & 63 != 0));
  }
  Ok(())
}

#[test]
fn generated_short_circuit_choices_preserve_register_scopes() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(event) trace[#trace + 1] = event end
    local found = false
    local frame = setmetatable({}, {__index = function(_, key)
      record("lookup:" .. key)
      if key == "Lookup" then
        return function() record("call:Lookup"); return found end
      end
      return found
    end})
    function Find(target) assert(target == frame); record("find"); return found end
    function Get(target) assert(target == frame); record("get"); return {} end
    function Finish(target, data) assert(target == frame); record("finish:" .. tostring(data.enabled)) end
    for _, enabled in ipairs({false, true}) do
      for _, value in ipairs({false, true, 0}) do
        found = value
        local data = setmetatable({}, {__index = function(_, key)
          record("data:" .. key)
          return enabled
        end})
        Probe(frame, data, 2)
      end
    end
    return table.concat(trace, ",")
  "#;
  for operand in ["frame:Lookup()", "Find(frame)", "frame.child"] {
    for declare_outside in [false, true] {
      let (outside, prefix) = if declare_outside {
        ("local child", "")
      } else {
        ("", "local ")
      };
      for initializer in [
        format!("{prefix}child = {operand} or Get(frame)"),
        format!("{prefix}child = {operand}\nif not child then child = Get(frame) end"),
      ] {
        for (scope, tail) in [
          ("if data.enabled then", ""),
          ("do", ""),
          ("for i = 1, limit do", "if data.enabled then break end"),
        ] {
          let sample = format!(
            r#"
            function Probe(frame, data, limit)
              {outside}
              {scope}
                {initializer}
                {tail}
              end
              Finish(frame, data)
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn generated_constant_elseif_arms_roundtrip_with_unreachable_code() -> Result<()> {
  let exercise = r#"
    local events = {}
    local function record(event) events[#events + 1] = event end
    function Refresh() record("refresh") end
    function Resize() record("resize") end
    function End() record("end") end
    local box = {
      Show = function() record("show"); return 1, 2 end,
      Hide = function() record("hide"); return 3, 4 end,
    }
    for _, event in ipairs({"refresh", "resize", "hidden", "shown", "other"}) do
      local a, b = Update(event, box)
      if a then record(a .. "/" .. b) end
    end
    return table.concat(events, ",")
  "#;
  for preceding in ["", "elseif event == 'resize' then Resize(box)"] {
    for ladder in [
      "elseif 'shown' then box:Show()",
      "elseif 'shown' then box:Show()\nelseif 'hidden' then box:Hide()",
      "elseif 'shown' and 'always' then box:Show()\nelseif 'hidden' then box:Hide()",
      "elseif 'shown' then box:Show()\nelseif 'hidden' then box:Hide()\nelseif 'finally' then End(box)",
      "elseif true then box:Show()\nelseif false then box:Hide()",
      "elseif 'shown' then box:Show()\nelseif event == 'hidden' then box:Hide()\nelse End(box)",
      "elseif 'shown' then return box:Show()\nelseif 'hidden' then return box:Hide()",
    ] {
      let sample = format!(
        r#"
        function Update(event, box)
          if event == 'refresh' then Refresh(box)
          {preceding}
          {ladder}
          end
        end
        "#,
      );
      check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
      check(&sample, exercise, &["function Update("]).with_context(|| sample.clone())?;
    }
  }
  Ok(())
}

#[test]
fn early_loop_breaks_preserve_the_scope_of_later_captures() -> Result<()> {
  let exercise = r#"
    local callbacks, trace = {}, {}
    function Lookup(item)
      trace[#trace + 1] = "lookup:" .. item
      if item % 2 == 1 then return "found:" .. item end
    end
    function Load(item) trace[#trace + 1] = "load:" .. item; return "loaded:" .. item end
    function Remember(read) callbacks[#callbacks + 1] = read end
    function Finish(items) trace[#trace + 1] = "finish:" .. #items end
    for _, stop in ipairs({1, 2, 0}) do Probe({1, 2, 3}, stop) end
    for _, read in ipairs(callbacks) do
      local first, second = read()
      trace[#trace + 1] = tostring(first) .. "/" .. tostring(second)
    end
    return table.concat(trace, ",")
  "#;
  for loop_header in [
    "item = 1, #items",
    "_, item in ipairs(items)",
    "key, item in pairs(items)",
  ] {
    for returned in ["value", "item, value"] {
      for (before, after) in [
        ("if item == stop then break end", ""),
        ("", "if item == stop then break end"),
        ("", "if item == stop then return end"),
      ] {
        for (begin, end) in [("", ""), ("do", "end")] {
          let sample = format!(
            r#"
            function Probe(items, stop)
              for {loop_header} do
                {before}
                {begin}
                  local value = Lookup(item) or Load(item)
                  Remember(function() return {returned} end)
                  {after}
                {end}
              end
              Finish(items)
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn generated_loop_breaks_follow_the_lexical_order_of_captures() -> Result<()> {
  let exercise = r#"
    local callbacks, trace = {}, {}
    function Lookup(item)
      trace[#trace + 1] = "lookup:" .. item
      return 10 * item
    end
    function Load(item)
      trace[#trace + 1] = "load:" .. item
      return 100 * item
    end
    function Remember(read) callbacks[#callbacks + 1] = read end
    function Finish(items) trace[#trace + 1] = "finish:" .. #items end
    for _, stop in ipairs({0, 1, 2, 4}) do Probe({1, 2, 3}, stop) end
    for _, read in ipairs(callbacks) do
      local first, second, third = read(5)
      trace[#trace + 1] = tostring(first) .. "/" .. tostring(second) .. "/" .. tostring(third)
    end
    return table.concat(trace, ",")
  "#;
  for header in [
    "item = 1, #items",
    "_, item in ipairs(items)",
    "key, item in pairs(items)",
  ] {
    for returned in ["value", "item, value"] {
      let keep = format!("Remember(function() return {returned} end)");
      for body in [
        format!("if item == stop then break end\n{keep}"),
        format!("if item == stop then break end\n{keep}\nif item == stop + 1 then break end"),
        format!("if item ~= stop then {keep} else break end"),
        format!("if item == stop then break else {keep} end"),
        format!(
          "for pass = 1, 2 do if pass == stop then break end; {keep} end\nif item == stop then break end"
        ),
        format!(
          "Remember(function(amount) value = value + amount; return {returned} end)\n\
           if item == stop then break end\nvalue = value + 1"
        ),
      ] {
        let sample = format!(
          r#"
          function Probe(items, stop)
            for {header} do
              local value = Lookup(item)
              {body}
            end
            Finish(items)
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
      }
      for body in [
        format!("do local value = Lookup(item); {keep} end\nif item == stop then break end"),
        format!(
          "local value = Lookup(item)\n{keep}\nif item == stop then break end\n\
           do local other = Load(value); Remember(function() return other end) end"
        ),
        format!(
          "local value = Lookup(item)\nif item == stop then {keep}; break else\n\
           do local other = Load(value); Remember(function() return other end) end\n{keep} end"
        ),
        format!("local value = Lookup(item)\nif item == stop then {keep}; break end"),
        format!("local value = Lookup(item)\nif item == stop then {keep}; return end"),
        format!(
          "do local value = Lookup(item); if item == stop then {keep}; break end end\nLookup(item)"
        ),
        format!(
          "do local value = Lookup(item); {keep} end\n\
           do local value = Load(item); {keep} end\nif item == stop then break end"
        ),
        format!(
          "local first = Lookup(item)\nlocal value = Lookup(first)\n{keep}\n\
           if item == stop then break end"
        ),
        format!(
          "Lookup(stop)\nlocal value = Lookup(item)\nlocal other = Lookup(value)\n\
           Remember(function() return {returned}, other end)\nif item == stop then break end"
        ),
        format!(
          "local value = Lookup(item)\nlocal intermediate = Lookup(value)\n\
           local other = Lookup(intermediate)\nRemember(function() return {returned}, other end)\n\
           if item == stop then break end"
        ),
        format!(
          "local value = Lookup(item)\n{keep}\nlocal other = Lookup(value)\n\
           Remember(function() return other end)\nif item == stop then break end"
        ),
        format!(
          "local value = Lookup(item)\n{keep}\nif item == stop then break end\n\
           local other = Lookup(value)\nRemember(function() return other end)"
        ),
        format!(
          "local value = Lookup(item)\nif stop == 0 then break end\n{keep}\n\
           if stop > 0 then\nlocal other = Load(value)\nRemember(function() return other end)\n\
           if item == stop then break end end"
        ),
      ] {
        let sample = format!(
          r#"
          function Probe(items, stop)
            for {header} do
              {body}
            end
            Finish(items)
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
      }
    }
  }
  Ok(())
}

#[test]
fn generated_condition_loops_close_captures_after_their_tests() -> Result<()> {
  let exercise = r#"
    local callbacks, trace = {}, {}
    function Lookup(item) trace[#trace + 1] = "lookup:" .. item; return 10 * item end
    function Load(item) trace[#trace + 1] = "load:" .. item; return 100 * item end
    function Remember(read) callbacks[#callbacks + 1] = read end
    function StopWhen(read, item, count)
      trace[#trace + 1] = "test:" .. read()
      Remember(read)
      return item >= count
    end
    function Finish(items) trace[#trace + 1] = "finish:" .. #items end
    for _, stop in ipairs({0, 1, 2, 3, 4}) do Probe({1, 2, 3}, stop) end
    for _, read in ipairs(callbacks) do
      for _, amount in ipairs({3, -1}) do
        local first, second = read(amount)
        trace[#trace + 1] = tostring(first) .. "/" .. tostring(second)
      end
    end
    return table.concat(trace, ",")
  "#;
  for (begin, end, readable) in [
    ("while item < #items do", "end", "while "),
    ("repeat", "until item >= #items", "until "),
  ] {
    for callback in ["return value", "value = value + 1; return value, item"] {
      let save = format!("Remember(function() {callback} end)");
      for (guard, body) in [
        (
          "if stop == 0 then break end",
          format!("local value = Lookup(item)\n{save}"),
        ),
        (
          "",
          format!(
            "local value = Lookup(item)\nif item == stop then break end\n{save}\n\
           if item == stop + 1 then break end"
          ),
        ),
        (
          "",
          format!("local value = Lookup(item)\nif item ~= stop then {save} else break end"),
        ),
        (
          "",
          format!(
            "local value = Lookup(item)\n{save}\nif item == stop then break end\n\
           local other = Load(value)\nRemember(function() return other end)"
          ),
        ),
        (
          "",
          format!(
            "local value = Lookup(item)\n{save}\nif stop > 0 then\n\
           local other = Load(value)\nRemember(function() return other end)\n\
           if item == stop then break end end"
          ),
        ),
        (
          "",
          format!(
            "do local value = Lookup(item); {save} end\n\
           do local value = Load(item); {save} end\nif item == stop then break end"
          ),
        ),
        (
          "",
          format!(
            "local value = Lookup(item)\nfor trial = 1, 2 do\n\
           if trial == stop then break end\n{save}\nend\nif item == stop then break end"
          ),
        ),
      ] {
        let sample = format!(
          r#"
          function Probe(items, stop)
            local item = 0
            {begin}
              {guard}
              item = item + 1
              {body}
            {end}
            Finish(items)
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &[readable]).with_context(|| sample.clone())?;
      }
    }
  }

  for (before_test, test) in [
    ("", "StopWhen(function() return value end, item, #items)"),
    (
      "",
      "item == stop or StopWhen(function() return value end, item, #items)",
    ),
    (
      "Remember(function() return value end)",
      "value >= 10 * #items and Lookup(item) > 0",
    ),
    (
      "Remember(function() return value end)",
      "value > 20 or item >= #items",
    ),
    (
      "Remember(function() return value end)\nif item == stop then break end",
      "value > 10 * stop or item >= #items",
    ),
  ] {
    let sample = format!(
      r#"
      function Probe(items, stop)
        local item = 0
        repeat
          item = item + 1
          local value = Lookup(item)
          {before_test}
        until {test}
        Finish(items)
      end
      "#,
    );
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, exercise, &["repeat", "until "]).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn generated_reassignments_preserve_compiler_local_boundaries() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = value end
    Dictionary = {names = {"oak", "pine", "ash"}, metrics = {3, 8, 13}}
    Prefix, Suffix = "[", "]"
    function Check(options) record("check:" .. options.key) end
    function Normalize(key) record("lookup:" .. key); return key end
    function Use(value)
      if type(value) == "table" then value = value[1] .. "/" .. value.key end
      if type(value) == "function" then value = value() end
      record("use:" .. tostring(value))
    end
    function Finish(options) record("finish:" .. options.key) end
    setmetatable(_G, {__index = function(_, name)
      if name == "Extra" then record("extra"); return "unused" end
    end})
    for key = 1, 3 do
      Probe(setmetatable({key = key, value = key, fallback = 9}, {
        __newindex = function(t, name, value)
          record("store:" .. name .. "=" .. tostring(value))
          rawset(t, name, value)
        end,
      }))
    end
    return table.concat(trace, ",")
  "#;
  let verify = |body: &str| {
    let sample = format!(
      r#"
      function Probe(options)
        Check(options)
        {body}
        return Finish(options)
      end
      "#,
    );
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())
  };
  for literal in ["''", "false", "71", "nil"] {
    for expression in [
      "options.value",
      "Dictionary.names[Normalize(options.key)]",
      "Dictionary.metrics[options.key] + options.fallback",
      "Prefix .. options.key .. Suffix",
      "#Dictionary.names",
      "{key = options.key, Dictionary.names[options.key]}",
      "options.value and Normalize(options.key) or Suffix",
      "function() return options.key end",
    ] {
      verify(&format!(
        "local value = {literal}\nvalue = {expression}\nUse(value)"
      ))?;
      if literal != "nil" {
        verify(&format!(
          "do local retired = {literal} end\nlocal value = {expression}\nUse(value)"
        ))?;
      }
    }
    for between in [
      "options.visited = true",
      "if options.key == 3 then Check(options) end",
    ] {
      verify(&format!(
        "local value = {literal}\n{between}\nvalue = Dictionary.names[options.key]\nUse(value)"
      ))?;
    }
    verify(&format!(
      "options.visited = true, {literal}\nlocal value = Dictionary.names[options.key]\nUse(value)"
    ))?;
  }
  for extra in ["Extra", "true, 7, nil"] {
    verify(&format!(
      "options.visited = true, {extra}\nlocal value = Dictionary.names[options.key]\nUse(value)"
    ))?;
  }
  verify("local value, other\nvalue, other = Normalize(options.key)\nUse(value)\nUse(other)")?;
  verify(
    r#"
    local first = ""
    local second = false
    local value = ""
    if options.key == 3 then Check(options) end
    value = Dictionary.names[options.key]
    first = Normalize(options.key)
    second = Normalize(options.key)
    Use(value)
    Use(first)
    Use(second)
    "#,
  )?;
  Ok(())
}

#[test]
fn generated_parallel_nil_assignments_preserve_staging_and_store_order() -> Result<()> {
  let exercise = r##"
    local trace = {}
    local function record(value)
      trace[#trace + 1] = type(value) == "table" and "table" or tostring(value)
    end
    local function target(label)
      return setmetatable({}, {
        __index = function(_, key)
          record(label .. ".get." .. key)
          return 7
        end,
        __newindex = function(_, key, value)
          record(label .. "." .. key .. "=" .. tostring(value))
        end,
      })
    end
    function Check() record("check") end
    function Next() record("next") end
    function Key(index) record("key:" .. index); return index end
    function Observe(...)
      for i = 1, select("#", ...) do record(select(i, ...)) end
    end
    Probe(target("left"), target("right"))
    return table.concat(trace, ",")
  "##;
  for (setup, targets, observe) in [
    ("", "left.one, right.two, left.one", "Next()"),
    ("", "left[Key(1)], right[Key(2)], left[Key(3)]", "Next()"),
    (
      "local key = Key(9)",
      "left[key], key, right.two",
      "Observe(key)",
    ),
    ("", "left.one, left, right.two", "Observe(left)"),
    (
      "local first, second, third = Key(1), Key(2), Key(3)",
      "first, second, third",
      "Observe(first, second, third)",
    ),
    ("", "Exported, owned, right.two", "Observe(Exported, owned)"),
  ] {
    let owned = if targets.contains("owned") {
      "local owned"
    } else {
      ""
    };
    for rhs in [
      "nil",
      "nil, 5",
      "nil, nil, nil",
      "left.value, nil",
      "nil, left.value",
    ] {
      for tail in [observe, "return nil", "return 47", "return {flag = 47}"] {
        let sample = format!(
          "{owned}\nfunction Probe(left, right)\n  Check(left, right)\n  {setup}\n  {targets} = {rhs}\n  {tail}\nend"
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
      }
    }
  }
  Ok(())
}

#[test]
fn recovers_parallel_fields_when_the_next_statement_hides_the_temporary_base() -> Result<()> {
  let sample = r#"
    function Clear(state)
      Inspect(state)
      state.first, state.second, state.third = nil, nil, nil
    end

    function Fill(target, a, b, c)
      local view = target.data
      view[2], view[6], view[10] = a, b, c
      return a
    end

    function Layout(widget)
      widget.view.x, widget.view.y = 0, 0
      widget.view.w, widget.view.h = 0, 0
      widget.view.ready = true
    end

    function Copy(dst, src)
      dst.result.w, dst.result.h = src.bounds.w, src.bounds.h
      dst:Refresh()
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = value end
    local sink = setmetatable({}, {
      __newindex = function(_, key, value) record(key .. "=" .. tostring(value)) end,
    })
    local target = setmetatable({}, {
      __index = function(_, key)
        record("read:" .. key)
        if key == "Refresh" then return function() record("refresh") end end
        return sink
      end,
    })
    local src = setmetatable({}, {
      __index = function(_, key)
        record("source:" .. key)
        return {w = 9, h = 7}
      end,
    })
    function Inspect(value) assert(value == sink); record("inspect") end
    Clear(sink)
    assert(Fill(target, 2, 6, 10) == 2)
    Layout(target)
    Copy(target, src)
    local result = table.concat(trace, ",")
    assert(result == "inspect,third=nil,second=nil,first=nil,read:data,10=10,6=6,2=2,"
      .. "read:view,read:view,y=0,x=0,read:view,read:view,h=0,w=0,read:view,ready=true,"
      .. "read:result,read:result,source:bounds,source:bounds,h=7,w=9,read:Refresh,refresh")
    return result
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn recovers_parallel_field_results_before_a_closure_reuses_their_frame() -> Result<()> {
  // Earlier tests have already interned two of the field names by the
  // time the compiler emits the stores in reverse assignment order.
  let sample = r#"
    function Format(owner, source, key, kind, count)
      if kind == "name" then
        return GetName(source, key)
      elseif kind == "time" then
        local remaining = GetTime(owner, count)
        return FormatTime(remaining, true)
      elseif kind == "count" then
        local _, value = GetTime(owner, count)
        return value
      elseif kind == "desc" then
        local text = GetText(source, key) or ""
        text = GetPureText(text)
        local tokens = {}
        string.gsub(text, "<FIELD (.-)>", function(token)
          table.insert(tokens, token)
          return token
        end)
        local info = GetInfo(owner, count, tokens)
        info.time, info.count, info.interval = GetTime(owner, count)
        local function formatValue(field)
          local absolute = math.abs(info[field])
          if field == "time" or field == "interval" then
            return FormatTime(absolute, true)
          end
          return absolute
        end
        return string.gsub(text, "<FIELD (.-)>", formatValue)
      end
    end
  "#;
  let exercise = r#"
    local owner, source, trace = {}, {}, {}
    local function record(value) trace[#trace + 1] = value end
    function GetName(s, key) assert(s == source and key == 6); return "name" end
    function GetTime(o, count)
      assert(o == owner and count == 9)
      record("time")
      return -11, 4, -23
    end
    function FormatTime(value, shortened)
      assert(shortened)
      return "[" .. value .. "]"
    end
    function GetText(s, key)
      assert(s == source and key == 6)
      record("text")
      return "<FIELD time> / <FIELD count> / <FIELD interval>"
    end
    function GetPureText(text) record("clean"); return text end
    function GetInfo(o, count, tokens)
      assert(o == owner and count == 9)
      assert(table.concat(tokens, ",") == "time,count,interval")
      record("info")
      return setmetatable({}, {__newindex = function(t, key, value)
        record(key .. ":" .. value)
        rawset(t, key, value)
      end})
    end
    assert(Format(owner, source, 6, "name", 9) == "name")
    assert(Format(owner, source, 6, "time", 9) == "[-11]")
    assert(Format(owner, source, 6, "count", 9) == 4)
    local text, substitutions = Format(owner, source, 6, "desc", 9)
    assert(text == "[11] / 4 / [23]" and substitutions == 3)
    local result = table.concat(trace, ",")
    assert(result == "time,time,text,clean,info,time,interval:-23,count:4,time:-11")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let result = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(result.source)?;
  compare_executable(&chunk.main, &result.compiled.main, &source);
  assert_eq!(run(&original, exercise)?, run(source.as_bytes(), exercise)?);
  Ok(())
}

#[test]
fn preserves_call_results_still_used_by_a_closure() -> Result<()> {
  let sample = r#"
    function Make(info)
      local first, middle, last = Read()
      info.interval = last
      info.count = middle
      info.time = first
      local function get()
        return first
      end
      return Dispatch(get)
    end
  "#;
  let exercise = r#"
    local serial, trace = 0, {}
    function Read() serial = serial + 1; return serial, serial + 10, serial + 20 end
    function Dispatch(get) return get end
    local info = setmetatable({}, {__newindex = function(_, key, value)
      trace[#trace + 1] = key .. ":" .. value
    end})
    local first, second = Make(info), Make(info)
    assert(first() == 1 and second() == 2)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_an_unread_literal_before_a_closure_frame() -> Result<()> {
  let sample = r#"
    function Make()
      local snapshot = Enabled() and 48 or 64
      local padding = 100000
      local function get()
        return snapshot
      end
      Register(get)
      return get
    end
  "#;
  let exercise = r#"
    local enabled, callbacks = true, {}
    function Enabled() return enabled end
    function Register(callback) callbacks[#callbacks + 1] = callback end
    local first = Make()
    enabled = false
    local second = Make()
    assert(first == callbacks[1] and second == callbacks[2])
    assert(#callbacks == 2 and first() == 48 and second() == 64)
    return first() .. "," .. second()
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_repeat_test_bindings_at_their_original_scope() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function BuildName(index)
      trace[#trace + 1] = index
      return "macro" .. index
    end
    assert(NextName({"macro2", "macro1"}) == "macro3")
    assert(NextName({}) == "macro1")
    assert(table.concat(trace, ",") == "1,2,3,1")
    return table.concat(trace, ",")
  "#;
  for (declaration, binding) in [("", "local "), ("local unique", "")] {
    let sample = format!(
      r#"
        function NextName(names)
          local index = 1
          local name = BuildName(index)
          {declaration}
          while true do
            repeat
              {binding}unique = true
              for _, existing in pairs(names) do
                if existing == name then
                  index = index + 1
                  name = BuildName(index)
                  unique = false
                  break
                end
              end
            until unique
            break
          end
          return name
        end
      "#
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn keeps_a_branch_local_when_the_iterator_resets_it_to_nil() -> Result<()> {
  let exercise = r#"
    local trace = {}
    VIEW_MODE = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = "map:" .. key
      return 1
    end})
    function IsActive() trace[#trace + 1] = "opened"; return true end
    function MarkChanged() trace[#trace + 1] = "changed" end
    local ids = {{id = 1}, {id = 3}}
    CurrentID = 2
    AddID(1, ids)
    assert(#ids == 3 and ids[2].id == 2)
    AddID(1, ids)
    assert(#ids == 3)
    CurrentID = 4
    AddID(0, ids)
    assert(#ids == 3)
    AddID(1, ids)
    assert(#ids == 4 and ids[4].id == 4)
    return table.concat(trace, ",")
  "#;
  for (entry, binding, result) in [
    ("", "local ", ""),
    ("local position", "", "return position"),
  ] {
    let sample = format!(
      r#"
        function AddID(mode, ids)
          {entry}
          if mode == VIEW_MODE.DETAIL then
            local target = CurrentID
            {binding}position = 1
            for _, item in pairs(ids) do
              if item.id == target then
                position = nil
                break
              elseif target < item.id then
                break
              end
              position = position + 1
            end
            if position then
              table.insert(ids, position, {{id = target}})
            end
            if IsActive() then MarkChanged() end
          end
          {result}
        end
      "#
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn scopes_loop_setup_before_compound_and_separate_breaks() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = value end
    local function fetch(lines, i)
      record("fetch:" .. i)
      return lines[i]
    end
    function Inspect(content) record("inspect:" .. content) end
    local function format(_, i)
      record("format:" .. i)
      return "line " .. i
    end
    local function notify(_, count) record("notify:" .. count) end
    local read = MakeReader(fetch, format, notify)
    local line = setmetatable({}, { __index = function(_, key)
      record("lookup:" .. key)
      return "hello"
    end })
    local widget = {active = false, lines = {line, {text = ""}}}
    assert(read(widget) == false and #trace == 0)
    widget.active = true
    assert(read(widget) == true and widget.last == line)
    assert(widget.text == "hello" and widget.formatted == "line 1")
    widget.lines = {}
    assert(read(widget) == false and widget.last == nil)
    return table.concat(trace, ",")
  "#;
  for guard in [
    "if not content or content == '' then break end",
    "if not content then break end\nif content == '' then break end",
    "if not content then break end\nInspect(content)\nif content == '' then break end",
  ] {
    let sample = format!(
      r#"
        function MakeReader(fetch, format, notify)
          return function(widget)
            if not widget.active then return false end
            local lines = widget.lines
            local i = 1
            local text, formatted = "", ""
            local last
            while true do
              local line = fetch(lines, i)
              local content = line and line.text
              {guard}
              text = content
              formatted = format(lines, i)
              last = line
              i = i + 1
            end
            widget.text, widget.formatted = text, formatted
            widget.last = last
            if i > 1 then notify(lines, i - 1) end
            return i - 1 == 1
          end
        end
      "#
    );
    check(&sample, exercise, &[])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn preserves_a_loop_entry_break_before_the_body() -> Result<()> {
  let sample = r#"
    function Drain(state, messages, count)
      local size = messages:GetSize()
      while true do
        if count + size <= state.limit then break end
        messages:Remove()
        size = messages:GetSize()
      end
      return size
    end
  "#;
  let exercise = r#"
    local trace = {}
    local size = 5
    local messages = {}
    function messages:GetSize() trace[#trace + 1] = "size"; return size end
    function messages:Remove() trace[#trace + 1] = "remove"; size = size - 1 end
    local state = setmetatable({}, {
      __index = function(_, key)
        assert(key == "limit")
        trace[#trace + 1] = "limit"
        return 5
      end,
    })
    assert(Drain(state, messages, 2) == 3)
    assert(Drain(state, messages, 2) == 3)
    local result = table.concat(trace, ",")
    assert(result == "size,limit,remove,size,limit,remove,size,limit,size,limit")
    return result
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &["while true do", "break"])
}

#[test]
fn reuses_the_operand_slots_of_adjacent_indexed_assignments() -> Result<()> {
  let sample = r#"
    function Swap(heap, left, right, notify)
      local beforeLeft, beforeRight = heap.values[left], heap.values[right]
      heap.reverse[beforeLeft], heap.reverse[beforeRight] = right, left
      heap.values[left], heap.values[right] = beforeRight, beforeLeft
      notify(heap, left, right)
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(...) trace[#trace + 1] = table.concat({...}, ":") end
    local function tracked(label, entries)
      return setmetatable({}, {
        __index = function(_, key) add("read", label, key); return entries[key] end,
        __newindex = function(_, key, value)
          add("store", label, key, value)
          entries[key] = value
        end,
      })
    end
    local values, reverse = {"first", "second"}, {first = 1, second = 2}
    local heap = {values = tracked("values", values), reverse = tracked("reverse", reverse)}
    Swap(heap, 1, 2, function(result, left, right)
      assert(result == heap and left == 1 and right == 2)
      assert(values[1] == "second" and values[2] == "first")
      assert(reverse.first == 2 and reverse.second == 1)
      add("notify")
    end)
    local result = table.concat(trace, ",")
    assert(result == "read:values:1,read:values:2,store:reverse:second:1,store:reverse:first:2,"
      .. "store:values:2:first,store:values:1:second,notify")
    return result
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn recovers_indexed_assignments_before_stores_and_block_exits() -> Result<()> {
  let sample = r#"
    function Place(frame, x, y, offset)
      frame.x, frame.y = x, y + offset
      frame.visible = true
      Notify(frame)
    end

    function Track(target, source, enabled)
      if enabled then
        target.left, target.right = source.min, source.max
      else
        Notify(target)
      end
      return target
    end

    function Fill(rows, source)
      for i = 1, #rows do
        local row = rows[i]
        row.left, row.right = source.values.min, source.values.max
      end
    end

    function Each(rows, source)
      for _, row in ipairs(rows) do
        row.left, row.right = source.values.min, source.values.max
      end
    end

    function Toggle(target, source, condition)
      target.left, target.right = source.min, source.max
      if condition == 5 then Notify(target) end
      return target
    end

    function Stage(target, source)
      target.left, target.right = source.min, source.max
      target.width, target.height = source.width, source.height
      target.visible = true
    end

    function StoreMany(target, a, b, c, d, e)
      target[1], target[2], target[3], target[4], target[5] = a, b, c, d, e
    end

    function Connect(target, source)
      do
        local handle = target:Open()
        target.action = function() return handle end
        target.left, target.right = source.min, source.max
      end
      Notify(target)
      return target
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function add(...) trace[#trace + 1] = table.concat({...}, ":") end
    local state = {Open = function() add("open"); return "handle" end}
    local target = setmetatable({}, {
      __index = state,
      __newindex = function(_, key, value)
        if type(value) == "function" then add(key, "function")
        else add(key, tostring(value)) end
        state[key] = value
      end,
    })
    local values = setmetatable({}, {
      __index = function(_, key)
        add("read", key)
        return ({min = 4, max = 9, width = 16, height = 27})[key]
      end,
    })
    local source = setmetatable({values = values}, {__index = values})
    function Notify(frame) assert(frame == target); add("notify") end
    Place(target, 16, 4, 2)
    assert(target.x == 16 and target.y == 6 and target.visible)
    assert(Track(target, source, false) == target)
    assert(Track(target, source, true) == target)
    Fill({target, target}, source)
    Each({target, target}, source)
    Toggle(target, source, 5)
    Stage(target, source)
    StoreMany(target, 2, 4, 6, 8, 10)
    assert(Connect(target, source) == target and target.action() == "handle")
    assert(target.left == 4 and target.right == 9 and target.width == 16 and target.height == 27)
    local result = table.concat(trace, ",")
    assert(result:find("x:16", 1, true) and result:find("y:6,x:16,visible:true,notify", 1, true))
    assert(result:find("read:min,read:max,right:9,left:4", 1, true))
    assert(result:find("5:10,4:8,3:6,2:4,1:2", 1, true))
    return result
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn scopes_loop_locals_that_first_initialize_inside_a_branch() -> Result<()> {
  let sample = r#"
    function Decode(str)
      local result = {}
      local value = 0
      for i = 1, #str do
        local digit = string.byte(str, i) - 31
        if digit < 1 or digit >= 85 then return nil, i end
        value = value * 85 + digit
        if i % 5 == 0 then
          local divisor = 16777216
          while divisor ~= 0 do
            local byte = math.floor(value / divisor) % 256
            table.insert(result, byte)
            divisor = math.floor(divisor / 256)
          end
          value = 0
        end
      end
      return result
    end
  "#;
  let exercise = r#"
    local partial = Decode("0123")
    assert(#partial == 0)
    local invalid, position = Decode("012" .. string.char(1) .. "4")
    assert(invalid == nil and position == 4)
    local block = Decode("01234")
    local repeated = Decode("0123401234")
    assert(#block == 4 and #repeated == 8)
    local once = table.concat(block, ",")
    assert(table.concat(repeated, ",") == once .. "," .. once)
    return once
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn generated_parallel_assignments_preserve_call_and_vararg_arity() -> Result<()> {
  let exercise = r##"
    local trace = {}
    local function record(value)
      trace[#trace + 1] = type(value) == "table" and "table" or tostring(value)
    end
    function Check() record("check") end
    function Next() record("next") end
    function Key(index) record("key:" .. index); return index end
    function Results(...)
      record("results:" .. select("#", ...))
      for i = 1, select("#", ...) do record(select(i, ...)) end
      return "first", nil, "third", "extra"
    end
    local function target(label)
      return setmetatable({}, {
        __index = function(_, key)
          record(label .. ".get." .. key)
          return function(_, arg) record("method:" .. arg); return Results() end
        end,
        __newindex = function(_, key, value)
          record(label .. "." .. key .. "=" .. tostring(value))
        end,
      })
    end
    local function observe(...)
      record("returned:" .. select("#", ...))
      for i = 1, select("#", ...) do record(select(i, ...)) end
    end
    observe(Probe(target("left"), target("right"), "argument", nil, "tail"))
    return table.concat(trace, ",")
  "##;
  for targets in [
    "left.one, right.two, left.one",
    "left[Key(1)], right[Key(2)], left[Key(3)]",
    "left.one, left, right.two",
  ] {
    for (parameters, rhs) in [
      ("left, right", "Results()"),
      ("left, right", "(Results())"),
      ("left, right", "nil, Results()"),
      ("left, right", "nil, (Results())"),
      ("left, right", "Results(1), Results(2)"),
      ("left, right", "nil, Results(Results(1))"),
      ("left, right", "(left:Method(5))"),
      ("left, right", "nil, left:Method(5)"),
      ("left, right, ...", "..."),
      ("left, right, ...", "(...)"),
      ("left, right, ...", "nil, ..."),
      ("left, right, ...", "..., Results()"),
    ] {
      for (before, after) in [("", "Next()"), ("Check(left, right)", "return right, left")] {
        let sample =
          format!("function Probe({parameters})\n  {before}\n  {targets} = {rhs}\n  {after}\nend");
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
      }
    }
  }
  for rhs in ["Results()", "(Results())", "nil, Results()"] {
    let sample = format!(
      r#"
      function Probe(left, right)
        local first, second, third
        Check(left, right)
        first, second, third = {rhs}
        return first, second, third
      end
      "#,
    );
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn generated_guard_bindings_preserve_slots_without_live_values() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value)
      trace[#trace + 1] = tostring(value)
    end
    function Values(n) record("values:" .. n); return n, false end
    function Choose(guard) record("choose:" .. tostring(guard)); return guard end
    local steps
    function Step() steps = steps + 1; return steps <= 2 end
    Record = record
    for _, enabled in ipairs({true, false}) do
      for _, guard in ipairs({true, false}) do
        steps = 0
        local result = Probe(enabled, guard)
        if result then record("returned:" .. tostring(result.flag)) end
      end
    end
    return table.concat(trace, ",")
  "#;
  for initial in ["nil", "0, 0", "'', false", "13, nil", "Values(0)"] {
    for update in [
      "if guard then first, second = 0, 2 else first, second = 4, 6 end",
      "if guard then first = 5 else first = 6 end",
      "if guard then first = 0; second = 2 else first = 4; second = 6 end",
      "if Choose(guard) then first, second = 0, 2 else first, second = 4, 6 end",
      "if guard then Record('true') else Record('false') end",
    ] {
      for tail in ["Record(guard)", "return {flag = guard}"] {
        let sample = format!(
          r#"
          function Probe(enabled, guard)
            if enabled then
              local first, second = {initial}
              {update}
              {tail}
            else
              Record(false)
            end
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
      }
    }
  }
  let choice = r#"
    function Probe(enabled, guard)
      local active = enabled and Choose(guard)
      if active then Record(active) end
      local result = active or {flag = false}
      return result and {flag = guard}
    end
  "#;
  check_executable_roundtrip(choice)?;
  check(choice, exercise, &[" and Choose(", " or {"])?;
  let loop_body = r#"
    function Probe(enabled, guard)
      while Step() do
        local first, second = Values(0)
        if guard then
          first = 0
          second = 2
        else
          first = 4
          second = 6
        end
        if enabled then Record(guard) end
      end
    end
  "#;
  check_executable_roundtrip(loop_body)?;
  check(loop_body, exercise, &["while Step() do"])?;
  Ok(())
}

#[test]
fn generated_terminal_loop_bodies_keep_compiler_emitted_code() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function Values(n) trace[#trace + 1] = "values:" .. n; return n end
    function Record(message)
      assert(message == "before", "executed a dead loop statement")
      trace[#trace + 1] = message
    end
    function Choose() error("evaluated an unreachable condition") end
    function Step() trace[#trace + 1] = "step"; return true end
    for _, enabled in ipairs({false, true}) do
      for _, guard in ipairs({false, true}) do
        local result = Probe(enabled, guard)
        trace[#trace + 1] = result and tostring(result.flag) or "none"
      end
    end
    return table.concat(trace, ",")
  "#;
  for (open, close, readable) in [
    ("repeat", "until Choose(count)", "until Choose("),
    ("repeat", "until Choose(guard) and Values(1)", "and Values("),
    (
      "if enabled then\nrepeat",
      "until (Choose(count) and Values(1)) or Choose(guard)\nend",
      "or Choose(",
    ),
    (
      "for i = 1, 3 do\nrepeat",
      "until count == Values(1)\nend",
      "until ",
    ),
    ("while true do", "end", "while true do"),
    ("while Step() do", "end", "while Step() do"),
    ("for _, i in ipairs({1, 2}) do", "end", "in ipairs("),
  ] {
    for declaration in [
      "local count = 3",
      "Record('before'); local count = Values(3)",
    ] {
      for dead in [
        "Record('dead')",
        "local late = Values(9)",
        "if guard then Record('dead true') else Record('dead false') end",
      ] {
        let sample = format!(
          r#"
          function Probe(enabled, guard)
            {open}
              {declaration}
              do return {{flag = guard}} end
              {dead}
            {close}
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &[readable]).with_context(|| sample.clone())?;
      }
    }
  }
  let repeat_break = r#"
    function Probe(enabled, guard)
      repeat
        local count = 3
        do break end
        Record("dead")
      until Choose(count)
      return {flag = enabled}
    end
  "#;
  check_executable_roundtrip(repeat_break)?;
  check(repeat_break, exercise, &["until Choose(", "break"])?;
  Ok(())
}

#[test]
fn generated_shared_captures_keep_separate_declaration_frames() -> Result<()> {
  let exercise = r#"
    local trace, saved = {}, {}
    function Record(...)
      for i = 1, select('#', ...) do
        trace[#trace + 1] = tostring(select(i, ...))
      end
    end
    function Values(value) Record("values", value); return value, value + 1 end
    function Choose(flag) Record("guard", flag); return flag end
    function Finish() return true end
    function Receive(value)
      if type(value) == "table" then
        Record("receive", value.name)
        value = value.callback
      end
      saved[#saved + 1] = value
    end
    for _, enabled in ipairs({true, false}) do
      for _, guard in ipairs({true, false}) do
        Record(Probe(enabled, guard).flag)
      end
    end
    for _, callback in ipairs(saved) do
      Record("captured", callback())
    end
    return table.concat(trace, ",")
  "#;
  for (open, close, nested_exit) in [
    ("if enabled then", "else Record('alternate') end", ""),
    ("do", "end", ""),
    ("for i = 1, 2 do", "end", "if guard then break end"),
    ("repeat", "until Finish()", "if guard then break end"),
  ] {
    for first in [
      "local left = Values(11)",
      "local spare, left = 9, Values(11)",
      "local left, spare = Values(11)",
    ] {
      for middle in [
        "if enabled then Record('between', left) end".to_string(),
        format!("do local scratch = Values(13); Receive(function() return scratch end); {nested_exit} end"),
      ] {
        for consumer in [
          "Receive(function() return left, right, tail end)",
          "Receive({name = left, callback = function() return right, tail, left end})",
        ] {
          let sample = format!(
            r#"
            function Probe(enabled, guard)
              {open}
                {first}
                {middle}
                local right = Values(19)
                Record("before tail", right)
                local tail = Values(23)
                {consumer}
              {close}
              return {{flag = enabled}}
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe(", "Receive("])
            .with_context(|| sample.clone())?;
        }
      }
    }
  }
  let names: Vec<_> = (1..=48).map(|index| format!("value{index}")).collect();
  let declarations: Vec<_> = names
    .iter()
    .enumerate()
    .map(|(index, name)| {
      let value = index + 1;
      format!("local {name} = Values({value})\nRecord({name})")
    })
    .collect();
  let results: Vec<_> = names.iter().rev().map(String::as_str).collect();
  let wide = format!(
    "function Probe(enabled, guard)
       if enabled then
         {}
         Receive(function() return {} end)
       end
       return {{flag = enabled}}
     end",
    declarations.join("\n"),
    results.join(", "),
  );
  check_executable_roundtrip(&wide)?;
  check(&wide, exercise, &["function Probe(", "Receive("])?;
  Ok(())
}

#[test]
fn generated_capture_scopes_keep_initializers_before_intervening_effects() -> Result<()> {
  let exercise = r#"
    local trace, callbacks = {}, {}
    function Record(...)
      for i = 1, select('#', ...) do
        trace[#trace + 1] = tostring(select(i, ...))
      end
    end
    function Choose(flag) Record("guard", flag); return flag end
    function Values(value) Record("values", value); return value, value + 1 end
    function Replacement(value) Record("replacement", value); return value + 10 end
    function Identify(value) Record("identify", value); return tostring(value) end
    Widget = {GetParent = function(self) assert(self == Widget); Record("method"); return 17 end}
    Marker = setmetatable({}, {__newindex = function(_, name, value) Record(name, value) end})
    function Receive(value)
      if type(value) == "table" then
        Record("receive", value.name)
        value = value.callback
      end
      callbacks[#callbacks + 1] = value
    end
    for _, enabled in ipairs({true, false}) do
      for _, guard in ipairs({true, false}) do
        Record(Probe(enabled, guard).flag)
      end
    end
    for _, callback in ipairs(callbacks) do
      Record("captured", callback())
    end
    return table.concat(trace, ",")
  "#;
  for (open, close) in [
    ("if enabled then", "else Record('alternate') end"),
    ("do", "end"),
    ("for i = 1, 2 do", "end"),
  ] {
    for (initializer, result) in [
      ("local parent = Widget:GetParent()", "parent"),
      ("local parent, peer = Values(17)", "parent, peer"),
    ] {
      for gap in [
        "Record('between', parent)",
        "Marker.name = Identify(parent)",
        "if enabled then Record('yes', parent) else Record('no') end",
        "parent = Replacement(parent)",
        "for n = 1, 2 do Record('iteration', parent) end",
        "do local inner = Values(25); Receive(function() return inner end) end",
      ] {
        for consumer in [
          format!("Receive(function() return {result} end)"),
          format!(
            "Receive({{name = Identify(parent), callback = function() return {result} end}})"
          ),
        ] {
          let sample = format!(
            r#"
            function Probe(enabled, guard)
              {open}
                if Choose(guard) then return {{flag = false}} end
                {initializer}
                {gap}
                {consumer}
                Record("after")
              {close}
              return {{flag = enabled}}
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe(", "Receive("])
            .with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn generated_taken_arms_release_only_their_own_register_frame() -> Result<()> {
  let exercise = r#"
    local trace, saved = {}, {}
    local steps = 0
    function Values(value)
      trace[#trace + 1] = "value:" .. value
      return value, value + 1
    end
    function Record(...)
      for n = 1, select('#', ...) do
        local value = select(n, ...)
        if type(value) == "function" then
          saved[#saved + 1] = value
        else
          assert(value ~= "alternate")
          trace[#trace + 1] = tostring(value)
        end
      end
    end
    function Done() steps = steps + 1; return steps % 2 == 0 end
    function Finish() return true end
    for _, enabled in ipairs({true, false}) do
      for _, guard in ipairs({true, false}) do
        trace[#trace + 1] = tostring(Probe(enabled, guard).flag)
      end
    end
    for _, callback in ipairs(saved) do
      trace[#trace + 1] = "capture:" .. callback()
    end
    return table.concat(trace, ",")
  "#;
  for (open, close) in [
    ("", ""),
    ("if enabled then", "end"),
    ("for _, i in ipairs({1, 2}) do", "end"),
    ("repeat", "until Finish()"),
  ] {
    for (before, update) in [
      ("local outer = Values(13)", ""),
      (
        "local outer = Values(13)\nRecord(outer)",
        "outer = Values(15)",
      ),
    ] {
      for gate in ["true", "'frame gate'"] {
        for taken in [
          "local payload, other = Values(17)\nRecord(payload, other)",
          "local payload = Values(17)\nRecord(function() return payload end)",
          "repeat Record('loop') until Done()",
        ] {
          let sample = format!(
            r#"
            function Probe(enabled, guard)
              {before}
              {open}
                if {gate} then
                  {update}
                  {taken}
                else
                  if guard then Record("alternate") else return {{flag = false}} end
                end
              {close}
              return {{flag = outer}}
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn generated_terminal_regions_keep_skipped_branch_arms() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function Record(value)
      assert(value == "alternate", "executed a skipped branch")
      trace[#trace + 1] = value
    end
    function Step() trace[#trace + 1] = "step"; return true end
    function Choose() error("evaluated a skipped condition") end
    function Done() error("evaluated an unreachable repeat test") end
    function Values() error("initialized a skipped capture") end
    for _, enabled in ipairs({true, false}) do
      for _, guard in ipairs({true, false}) do
        trace[#trace + 1] = tostring(Probe(enabled, guard).flag)
      end
    end
    return table.concat(trace, ",")
  "#;
  for (open, terminal, close) in [
    ("", "do return {flag = guard} end", ""),
    (
      "if enabled then",
      "do return {flag = guard} end",
      "else Record('alternate') end",
    ),
    ("repeat", "do return {flag = guard} end", "until Done()"),
    ("while Step() do", "do break end", "end"),
    ("for i = 1, 2 do", "do return {flag = guard} end", "end"),
    ("for _, i in ipairs({1, 2}) do", "do break end", "end"),
  ] {
    for gate in ["true", "'constant gate'"] {
      for dead in [
        format!("if {gate} then else return {{flag = enabled}} end"),
        format!(
          "if {gate} then Record('prefix') else
             local count = Values(3)
             Record(function() return count end)
           end"
        ),
        format!(
          "if {gate} then
           elseif guard and Choose(enabled) then
             if true then else Record('nested') end
             Record('never')
           end"
        ),
      ] {
        let sample = format!(
          "function Probe(enabled, guard)
             {open}
             {terminal}
             {dead}
             {close}
             return {{flag = enabled}}
           end"
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["function Probe("]).with_context(|| sample.clone())?;
      }
    }
  }
  Ok(())
}

#[test]
fn generated_nested_loop_back_edges_preserve_their_register_boundaries() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local saved
    function Record(value)
      if type(value) == "function" then
        saved = value
      else
        assert(value == "live", "ran an unreachable loop statement")
        trace[#trace + 1] = value
      end
    end
    function Values(n) trace[#trace + 1] = "values:" .. n; return n end
    function Choose() error("evaluated an unreachable repeat condition") end
    for _, enabled in ipairs({false, true}) do
      for _, guard in ipairs({false, true}) do
        saved = nil
        local result = Probe(enabled, guard)
        trace[#trace + 1] = tostring(result.flag)
        if saved then trace[#trace + 1] = "captured:" .. tostring(saved()) end
      end
    end
    return table.concat(trace, ",")
  "#;
  for (opening, capture, closing) in [
    (
      "repeat\nrepeat",
      "",
      "until Choose(guard)\nuntil Choose(enabled)",
    ),
    (
      "repeat\nlocal outer = 8\nrepeat",
      "",
      "until Choose(count)\nRecord('dead')\nuntil Choose(outer)",
    ),
    (
      "while true do\nrepeat",
      "",
      "until Choose(count)\nRecord('dead')\nend",
    ),
    ("repeat\nwhile true do", "", "end\nuntil Choose(enabled)"),
    (
      "repeat\nrepeat",
      "Record(function() return count end)",
      "until Choose(count)\nuntil Choose(enabled)",
    ),
  ] {
    for declaration in ["local count", "local count = 7", "local count = Values(3)"] {
      for dead in ["", "if guard then Record('yes') else Record('no') end"] {
        let sample = format!(
          r#"
          function Probe(enabled, guard)
            {opening}
              {declaration}
              {capture}
              do return {{flag = guard}} end
              {dead}
            {closing}
          end
          "#,
        );
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &["until "]).with_context(|| sample.clone())?;
      }
    }
  }
  for literal in ["1", "'done'", "true"] {
    let sample = format!(
      r#"
      function Probe(enabled, guard)
        repeat
          if enabled then
            local temporary = Values(3)
            return {{flag = guard}}
          else
            Record("live")
          end
          local stop = {literal}
        until stop
        return {{flag = enabled}}
      end
      "#,
    );
    check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
    check(&sample, exercise, &["repeat", "until "]).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn generated_captured_calls_distinguish_local_slots_from_surplus_initializers() -> Result<()> {
  let exercise = r#"
    local saved, trace = nil, {}
    function Record(fn)
      saved = fn
      trace[#trace + 1] = fn()
    end
    Recorder = {Take = function(self, guard, fn)
      assert(self == Recorder)
      Record(fn)
    end}
    function Choose() error("evaluated an unreachable repeat condition") end
    function Done() return true end
    for _, enabled in ipairs({true, false}) do
      local result = Probe(enabled, not enabled)
      trace[#trace + 1] = tostring(result.flag) .. saved()
    end
    return table.concat(trace, ",")
  "#;
  for (open, close) in [
    ("", "return {flag = guard}"),
    ("repeat", "until Done()\nreturn {flag = guard}"),
    (
      "repeat\nrepeat",
      "do return {flag = guard} end\nuntil Choose(count)\nuntil Choose(enabled)",
    ),
  ] {
    for call in [
      "Record(function() return count end)",
      "Recorder:Take(guard, function() return count end)",
    ] {
      for (slots, values) in [
        (", spare", "false"),
        (", spare, other, hidden", "'unused', 42, nil"),
      ] {
        for names in ["", slots] {
          let sample = format!(
            r#"
            function Probe(enabled, guard)
              {open}
              local count{names} = "value", {values}
              {call}
              {close}
            end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Probe(", "function()"])
            .with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn retains_the_source_local_of_a_single_testset_before_return() -> Result<()> {
  let sample = r#"
    function Convert(value)
      if not value then return 0 end
      local small = value.large * 10000 + value.medium * 100 + value.small
      local result = small or 0
      return result
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    "return Convert({large = 5, medium = 3, small = 6}) .. ',' .. Convert(nil)",
    &["function Convert("],
  )
}

#[test]
fn preserves_locals_used_once_in_branch_guards() -> Result<()> {
  let sample = r#"
    function Compare(api)
      local rank = api.rank()
      if rank == 1 then api.act(1) end
    end
    function CompareWithCall(api)
      local rank = api.rank()
      if rank == api.limit() then api.act(2) end
    end
    function Test(api)
      local ready = api.ready()
      if not ready then api.act(3) end
    end
    function Inline(api)
      if not api.ready() then api.act(4) end
    end
    function Compound(api)
      local ready = api.ready()
      if ready and api.rank() == 1 then api.act(5) end
    end
    function ReturnLiteral(api)
      local ready = api.ready()
      if ready then return true end
    end
    function ReturnField(api, fallback)
      local rank = api.rank()
      if rank < 2 then return api.result.value end
      return fallback
    end
    function ReturnExisting(api)
      if api.ready() then return api end
    end
    function ClearGlobal(api)
      local name = api.name()
      if name == 'clear' then Selected = nil end
    end
    local saved
    function StoreUpvalue(api)
      local ready = api.ready()
      if ready then saved = 4 end
      return saved
    end
    function StoreField(api)
      local name = api.name()
      if name == 'clear' then Panel.visible = false end
    end
    function StoreInline(api)
      if api.name() == 'clear' then Panel.selected = true end
    end
    function ContinueAfterReturn(api)
      local ready = api.ready()
      if not ready then return end
      api.act(6)
    end
    function ContinueAfterInlineReturn(api)
      if not api.ready() then return end
      api.act(7)
    end
    function CompareBoolean(api, expected)
      local rank = api.rank()
      return rank == expected
    end
    function CompareInlineBoolean(api, expected)
      return api.rank() == expected
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local api = {
        rank = function() trace[#trace+1] = "rank"; return 1 end,
        limit = function() trace[#trace+1] = "limit"; return 1 end,
        ready = function() trace[#trace+1] = "ready"; return false end,
        act = function(i) trace[#trace+1] = i end,
      }
      Compare(api)
      CompareWithCall(api)
      Test(api)
      Inline(api)
      Compound(api)
      assert(table.concat(trace, ",") == "rank,1,rank,limit,2,ready,3,ready,4,ready")
      assert(select('#', ReturnLiteral(api)) == 0)
      assert(select('#', ReturnExisting(api)) == 0)
      api.ready = function() return true end
      Compound(api)
      api.result = {value = "ok"}
      assert(ReturnLiteral(api) and ReturnExisting(api) == api)
      assert(ReturnField(api, "unused") == "ok")
      api.rank = function() return 3 end
      assert(ReturnField(api, "fallback") == "fallback")
      Selected, Panel = 11, {visible = true}
      api.name = function() return 'other' end
      ClearGlobal(api)
      StoreField(api)
      StoreInline(api)
      assert(Selected == 11 and Panel.visible and not Panel.selected)
      api.name = function() return 'clear' end
      ClearGlobal(api)
      StoreField(api)
      StoreInline(api)
      assert(Selected == nil and not Panel.visible and Panel.selected)
      assert(StoreUpvalue(api) == 4)
      ContinueAfterReturn(api)
      ContinueAfterInlineReturn(api)
      assert(table.concat(trace, ','):sub(-3) == '6,7')
      api.ready = function() return false end
      local before = #trace
      ContinueAfterReturn(api)
      ContinueAfterInlineReturn(api)
      assert(#trace == before)
      assert(CompareBoolean(api, 3) and CompareInlineBoolean(api, 3))
      assert(not CompareBoolean(api, 2) and not CompareInlineBoolean(api, 2))
      return table.concat(trace, ",")
    "#,
    &[".rank()", ".ready() then", "act(5)"],
  )?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (index, (before, after)) in original
    .main
    .children
    .iter()
    .zip(&compiled.main.children)
    .enumerate()
  {
    assert_eq!(before.signature, after.signature, "prototype {index}");
    assert_eq!(before.code, after.code, "prototype {index}");
    assert!(before.constants == after.constants, "prototype {index}");
  }
  Ok(())
}

#[test]
fn keeps_nested_guard_locals_and_inline_tests() -> Result<()> {
  let sample = r#"
    function Nested(get)
      local actor = get()
      if actor then
        local view = actor.GetView()
        if view then actor.Notify(4) end
      end
    end
    function Inline(get)
      local actor = get()
      if actor and actor.GetView() then actor.Notify(6) end
    end
  "#;
  check(
    sample,
    r#"
      local trace, view = {}, nil
      local actor = {
        GetView = function() trace[#trace+1] = "view"; return view end,
        Notify = function(n) trace[#trace+1] = n end,
      }
      local function get() return actor end
      Nested(function() end)
      Inline(function() end)
      Nested(get)
      Inline(get)
      view = {}
      Nested(get)
      Inline(get)
      assert(table.concat(trace, ',') == 'view,view,view,4,view,6')
      return 'checked'
    "#,
    &["    local view = ", ".GetView() then"],
  )?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(
    original.main.children.len(),
    compiled.main.children.len(),
    "{source}"
  );
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_assignments_to_parameter_slots() -> Result<()> {
  let sample = r#"
    function ResetUnused(options)
      if not options then options = {} end
    end
    function ReportCount(count, emit)
      count = 60
      emit('count ' .. count)
    end
    function Defaults(a, b)
      a, b = a or 4, b or 7
      return a, b
    end
  "#;
  check(
    sample,
    r#"
      local output
      ResetUnused(nil)
      ResetUnused({})
      ReportCount(3, function(text) output = text end)
      assert(output == 'count 60')
      local a, b = Defaults(nil, 2)
      assert(a == 4 and b == 2)
      return output
    "#,
    &[" or {}", " = 60"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(
    original.main.children.len(),
    compiled.main.children.len(),
    "{source}"
  );
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn preserves_local_call_arguments_and_parallel_list_values() -> Result<()> {
  let sample = r#"
    function OpenDialog(panel, show)
      local path = "Normal/Example/Action"
      show(panel.confirm, path)
    end
    function RecordValues(entries, out)
      local id, first, second, third
      for key, entry in pairs(entries) do
        id = entry.Id(key)
        first, second, third = entry.Read(id)
        out[key] = {first, second, third}
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local panel = setmetatable({}, {__index = function(_, key) trace[#trace+1] = key; return 4 end})
      OpenDialog(panel, function(n, path) assert(n == 4 and path == 'Normal/Example/Action') end)
      assert(trace[1] == 'confirm')
      local out = {}
      local function entry(offset)
        return {Id = function(key) return key + offset end, Read = function(id) return id, nil, id + 1 end}
      end
      RecordValues({entry(3), entry(5)}, out)
      assert(out[1][1] == 4 and out[1][2] == nil and out[1][3] == 5)
      assert(out[2][1] == 7 and out[2][2] == nil and out[2][3] == 8)
      return 'checked'
    "#,
    &[" = \"Normal/Example/Action\"", ".Read("],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(
    original.main.children.len(),
    compiled.main.children.len(),
    "{source}"
  );
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn preserves_arithmetic_locals_and_inline_operands() -> Result<()> {
  let sample = r#"
    function SubtractLocal(read)
      local count = read()
      return count - 1
    end
    function SubtractInline(read)
      return read() - 1
    end
    function NegateLocal(read)
      local amount = read()
      return -amount
    end
    function NegateInline(read)
      return -read()
    end
    function LengthLocal(read)
      local entries = read()
      return #entries
    end
    function LengthInline(read)
      return #read()
    end
    function NotLocal(read)
      local flag = read()
      return not flag
    end
    function NotInline(read)
      return not read()
    end
  "#;
  check(
    sample,
    r#"
      local reads = 0
      local function read(value)
        return function() reads = reads + 1; return value end
      end
      assert(SubtractLocal(read(8)) == 7 and SubtractInline(read(8)) == 7)
      assert(NegateLocal(read(6)) == -6 and NegateInline(read(6)) == -6)
      assert(LengthLocal(read({1, 2})) == 2 and LengthInline(read({1, 2})) == 2)
      assert(NotLocal(read(nil)) and not NotInline(read(0)))
      assert(reads == 8)
      return "checked"
    "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn scopes_branch_locals_before_unrelated_assignments_to_their_slots() -> Result<()> {
  let sample = r#"
    function Place(panel, position)
      if position then
        panel:Set(position[1], position[2])
      else
        local x, y = Cursor.GetPos()
        panel:Set(x, y)
      end
      local item = panel:Read()
      local tag = item:Tag()
      return tag.id
    end

    function Select(panel, choice)
      if choice == 1 then
        local item = panel:Read()
        panel:Set(item.id, 10)
      elseif choice == 2 then
        local item = panel:Read()
        panel:Set(item.id, 20)
      end
      local item = panel:Read()
      return item.id
    end

    function ReadShared(panel, choice)
      local item
      if choice then
        item = panel:Read()
      else
        return nil
      end
      return item.id
    end
  "#;
  check(
    sample,
    r#"
      local reads = 0
      local calls = {}
      Cursor = {GetPos = function() reads = reads + 1; return 20, 30 end}
      local panel = {
        Set = function(_, x, y) calls[#calls+1] = x .. ',' .. y end,
        Read = function() return {id = 7, Tag = function() return {id = 9} end} end,
      }
      assert(Place(panel, {5, 6}) == 9 and reads == 0)
      assert(Place(panel, nil) == 9 and reads == 1)
      assert(Select(panel, 1) == 7 and Select(panel, 2) == 7 and Select(panel, 3) == 7)
      assert(table.concat(calls, ';') == '5,6;20,30;7,10;7,20')
      assert(ReadShared(panel, true) == 7 and ReadShared(panel, false) == nil)
      return 'checked'
    "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn restores_nil_locals_before_the_first_temporary() -> Result<()> {
  let sample = r#"
    function ReadSlots(kind)
      local first, second, third
      if kind == Mode.First then first = Read("first") end
      if kind == Mode.Second then second, third = Read("second"), Read("third") end
      return first, second, third
    end
    function ReplacePair(read)
      local a, b = false, nil
      local function current() return a, b end
      a, b = read("left", current), read("right", current)
      return current
    end
  "#;
  check(
    sample,
    r#"
      Mode = {First = 1, Second = 2}
      local trace = {}
      function Read(name)
        trace[#trace + 1] = name
        return name == "third" and 0 or false
      end
      local a,b,c = ReadSlots(1)
      assert(a == false and b == nil and c == nil)
      a,b,c = ReadSlots(2)
      assert(a == nil and b == false and c == 0)
      a,b,c = ReadSlots(3)
      assert(a == nil and b == nil and c == nil)
      local current = ReplacePair(function(name, get)
        local left,right = get()
        assert(left == false and right == nil)
        trace[#trace + 1] = name
        return name, 99
      end)
      local left,right = current()
      assert(left == "left" and right == "right")
      return table.concat(trace, ",")
    "#,
    &[r#"Read("second"), Read("third")"#],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let recompiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let (before, after) = (&original.main.children[0], &recompiled.main.children[0]);
  assert_eq!(before.signature, after.signature);
  assert_eq!(before.code, after.code);
  Ok(())
}

#[test]
fn localizes_branch_initializers_without_shadowing_shared_slots() -> Result<()> {
  let sample = r#"
    function CheckMap()
      local member = GetActiveMember()
      if member then
        local areaId = member.GetAreaId()
        return HasArea(areaId)
      end
    end
    function ReadAfterBranch(selected)
      local value
      if selected then value = MakeValue() end
      return value
    end
    function ReadCaptured(selected, watch)
      local value
      watch(function() return value end)
      if selected then
        value = MakeValue()
        return ReadBack()
      end
    end
    function KeepOuterNil(key)
      local chosen = FindFirst(key)
      local fallback
      if not chosen then
        fallback = FindSecond(key)
        if not fallback then return end
        chosen = fallback.GetNext()
      end
      return Finish(chosen)
    end
  "#;
  check(
    sample,
    r##"
      local current, get
      function GetActiveMember() return current end
      function HasArea(areaId) return areaId, "checked" end
      function MakeValue() return 0 end
      function ReadBack() return get() end
      assert(select("#", CheckMap()) == 0)
      current = { GetAreaId = function() return 42 end }
      local areaId, result = CheckMap()
      assert(areaId == 42 and result == "checked")
      assert(ReadAfterBranch(true) == 0 and ReadAfterBranch(false) == nil)
      local function watch(fn) get = fn; assert(get() == nil) end
      assert(ReadCaptured(true, watch) == 0 and get() == 0)
      assert(select("#", ReadCaptured(false, watch)) == 0 and get() == nil)
      function FindFirst(key) if key == 1 then return "first" end end
      function FindSecond(key) if key == 2 then return { GetNext = function() return "second" end } end end
      function Finish(value) return value end
      assert(KeepOuterNil(1) == "first" and KeepOuterNil(2) == "second")
      assert(select("#", KeepOuterNil(3)) == 0)
      return "checked"
    "##,
    &["    local areaId = "],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  for index in [0, 3] {
    let (before, after) = (
      &original.main.children[index],
      &compiled.main.children[index],
    );
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
    assert!(
      before.constants == after.constants,
      "constant order changed"
    );
  }
  Ok(())
}

#[test]
fn localizes_initializers_after_earlier_branch_statements() -> Result<()> {
  let sample = r#"
    function EndSession(member, lookup)
      if member then
        member.Stop()
        member.Clear()
        local nextMember = lookup()
        if nextMember then nextMember.Finish() end
      end
    end
    function ReadCount(member)
      if member.Active() and member.GetEntry() then
        local entry = member.GetEntry()
        local count = entry.Count
        member.Remove()
      end
    end
    function KeepShared(take, lookup, visit)
      local selected
      local read = function() return selected end
      if take then
        visit(read)
        selected = lookup()
        visit(read)
      end
      return selected, read
    end
    function ReadPanel(event)
      local message
      if event == "focus" then
        OpenPanel()
      elseif event == "message" then
        CheckPanel()
        message = ReadMessage()
        ShowMessage(message)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function push(x) trace[#trace+1] = x end
      local member = {
        Stop = function() push("stop") end,
        Clear = function() push("clear") end,
        Active = function() push("active"); return true end,
        GetEntry = function()
          push("entry")
          return setmetatable({}, {__index = function(_, key) push(key); return 12 end})
        end,
        Remove = function() push("remove") end,
      }
      EndSession(nil, function() error("unexpected lookup") end)
      EndSession(member, function()
        push("lookup")
        return {Finish = function() push("finish") end}
      end)
      EndSession(member, function() push("empty") end)
      ReadCount(member)
      local visits = 0
      local selected, read = KeepShared(true, function() return 0 end, function(observe)
        visits = visits + 1
        assert(observe() == (visits == 2 and 0 or nil))
      end)
      assert(selected == 0 and read() == 0 and visits == 2)
      function OpenPanel() push("open") end
      function CheckPanel() push("check") end
      function ReadMessage() push("message"); return "accepted" end
      function ShowMessage(message) push(message) end
      ReadPanel("focus")
      ReadPanel("message")
      assert(table.concat(trace, ","):sub(-27) == "open,check,message,accepted")
      return table.concat(trace, ",")
    "#,
    &[".Clear()\n    local ", ".Count"],
  )?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  for index in [0, 1, 3] {
    let (before, after) = (
      &original.main.children[index],
      &compiled.main.children[index],
    );
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
    assert!(
      before.constants == after.constants,
      "constant order changed"
    );
  }
  Ok(())
}

#[test]
fn keeps_sibling_branch_locals_in_their_own_scopes() -> Result<()> {
  let sample = r#"
    function ShowChoice(frame)
      local name = frame:GetName()
      if name == "left" then
        local item = frame:Lookup("first")
        item:Show()
      elseif name == "right" then
        local item = frame:Lookup("second")
        item:Show()
      end
    end
    function ReadActors(id, owner, alternate)
      local actor = GetMember(owner)
      local first
      if IsMember(id) then first = GetMember(id) else first = GetPeer(id) end
      local second
      if IsMember(alternate) then second = GetMember(alternate) else second = GetPeer(alternate) end
    end
    function FindLinkedPeer(member)
      local marker = member.GetMarker(2)
      if marker then
        local link = GetPeer(marker.id)
        if link and (link.kind == 3 or link.kind == 4) then return link end
      end
      return nil
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function log(value) trace[#trace+1] = value end
      local frame = {
        GetName = function(self) return self.name end,
        Lookup = function(_, item) return {Show = function() log(item) end} end,
      }
      for _, name in ipairs({"left", "right", "other"}) do
        frame.name = name
        ShowChoice(frame)
      end
      function IsMember(id) log("is"..id); return id == 1 end
      function GetMember(id) log("member"..id); return id end
      function GetPeer(id) log("peer"..id); return id end
      ReadActors(1, 9, 2)
      assert(table.concat(trace, ',') == 'first,second,member9,is1,member1,is2,peer2')
      function GetPeer(id) if id == 2 then return {kind = 4} end end
      assert(FindLinkedPeer({GetMarker = function() return {id = 2} end}).kind == 4)
      assert(select('#', FindLinkedPeer({GetMarker = function() return {id = 0} end})) == 1)
      assert(FindLinkedPeer({GetMarker = function() end}) == nil)
      return 'checked'
    "#,
    &[":Lookup(\"first\")", ":Lookup(\"second\")"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(
    original.main.children.len(),
    compiled.main.children.len(),
    "{source}"
  );
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn successive_loops_reuse_slots_without_sharing_locals() -> Result<()> {
  let sample = r#"
    local first, second
    function SetSources(a, b)
      first = a
      second = b
    end
    local maps, names
    function BuildNumeric()
      maps = {}
      for index = 1, MAP_COUNT do
        local key = first[index]
        maps[key] = index
      end
      names = {}
      for index = 1, NAME_COUNT do
        local key = second[index]
        names[key] = index
      end
    end
    function BuildGeneric()
      maps = {}
      for index, item in ipairs(first) do
        local key = item.key
        maps[key] = index
      end
      names = {}
      for index, item in ipairs(second) do
        local key = item.key
        names[key] = index
      end
    end
    function BuildWhile()
      maps = {}
      local index = 1
      while index <= MAP_COUNT do
        local key = first[index]
        maps[key] = index
        index = index + 1
      end
      names = {}
      index = 1
      while index <= NAME_COUNT do
        local key = second[index]
        names[key] = index
        index = index + 1
      end
    end
    function BuildRepeat()
      maps = {}
      local index = 1
      repeat
        local key = first[index]
        maps[key] = index
        index = index + 1
      until index > MAP_COUNT
      names = {}
      index = 1
      repeat
        local key = second[index]
        names[key] = index
        index = index + 1
      until index > NAME_COUNT
    end
    function Lookup(map, name)
      return maps[map], names[name]
    end
    function ReplaceMap(table)
      maps = table
    end
  "#;
  check(
    sample,
    r#"
      local replacement, calls = {}, {}
      local first = setmetatable({}, {__index = function(_, index)
        calls[#calls + 1] = "m" .. index
        if index == 1 then ReplaceMap(replacement) end
        return "map" .. index
      end})
      local second = setmetatable({}, {__index = function(_, index)
        calls[#calls + 1] = "n" .. index
        return "name" .. index
      end})
      MAP_COUNT, NAME_COUNT = 2, 2
      SetSources(first, second)
      BuildNumeric()
      local map, name = Lookup("map1", "name2")
      assert(map == 1 and name == 2 and replacement.map1 == 1 and replacement.map2 == 2)
      BuildWhile()
      map, name = Lookup("map2", "name1")
      assert(map == 2 and name == 1)
      BuildRepeat()
      map, name = Lookup("map1", "name2")
      assert(map == 1 and name == 2 and replacement.map2 == 2)
      assert(table.concat(calls, ",") == "m1,m2,n1,n2,m1,m2,n1,n2,m1,m2,n1,n2")
      SetSources({{key = "A"}, {key = "B"}}, {{key = "C"}})
      BuildGeneric()
      map, name = Lookup("B", "C")
      assert(map == 2 and name == 1)
      return table.concat(calls, ",")
    "#,
    &[
      " = 1, MAP_COUNT do",
      " in ipairs(",
      " <= NAME_COUNT do",
      "local key",
    ],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn repeat_predicate_reads_the_current_iteration_value() -> Result<()> {
  check(
    r#"
      function Collect(fetch, accept)
        local index, selected = 1, {}
        repeat
          local value = fetch(index)
          if value then
            local key = index + 10
            selected[key] = value
          end
          index = index + 1
        until accept(index, value)
        return selected, index
      end
    "#,
    r#"
      local arguments = {}
      local selected, nextIndex = Collect(function(index)
        if index == 1 then return "first" end
        if index == 3 then return "stop" end
      end, function(nextIndex, value)
        arguments[#arguments + 1] = nextIndex .. "/" .. tostring(value)
        return value == "stop"
      end)
      assert(nextIndex == 4 and selected[11] == "first" and selected[12] == nil and selected[13] == "stop")
      assert(table.concat(arguments, ",") == "2/first,3/nil,4/stop")
      return nextIndex
    "#,
    &["repeat", "until "],
  )
}

#[test]
fn compound_repeat_conditions_keep_the_loop_scope() -> Result<()> {
  let exercise = r#"
    local trace, saved = {}, {}
    function Tick(value) trace[#trace + 1] = "tick:" .. value end
    function Read(step)
      trace[#trace + 1] = "read:" .. step
      return 10 * step, false
    end
    function Probe(tag, value)
      trace[#trace + 1] = tag .. ":" .. value
      return value >= 3 and 0 or nil
    end
    function Save(callback) saved[#saved + 1] = callback end
    for _, limit in ipairs({1, 2, 5}) do
      saved = {}
      Visit(limit)
      for i, callback in ipairs(saved) do
        local value = callback()
        assert(value == 10 * i)
        trace[#trace + 1] = "captured:" .. value
      end
    end
    return table.concat(trace, ",")
  "#;
  for (body, condition) in [
    (
      "Tick(step); local value = Read(step)",
      "value > limit and Probe(2, step)",
    ),
    (
      "do local scratch = Read(step); Tick(scratch) end; local value = Read(step)",
      "value > limit and (Probe(1, step) or Probe(2, step))",
    ),
    (
      "Tick(step); if step == limit then break end; local value = Read(step)",
      "(Probe(1, value) and Probe(2, step)) or Probe(3, step)",
    ),
    (
      "local value = Read(step); Save(function() return value end)",
      "Probe(1, value) and Probe(2, step) or Probe(3, 0) and Probe(4, step)",
    ),
  ] {
    let sample = format!(
      "function Visit(limit)\n\
       local step = 0\n\
       repeat\nstep = step + 1\n{body}\nuntil {condition}\n\
       return step end"
    );
    check(&sample, exercise, &["repeat", "until "]).with_context(|| sample.clone())?;
  }
  Ok(())
}

#[test]
fn keeps_later_initializers_inside_their_loop() -> Result<()> {
  let sample = r#"
    function CopyLimits(entries, limits, result)
      for _, entry in pairs(entries) do
        local kind = entry.kind
        local info = limits[kind]
        result[kind] = info.max
      end
    end
    function CountBefore(entries, count, strength)
      local position = 0
      for index, entry in pairs(entries) do
        local entryCount = tonumber(entry.count)
        local entryStrength = tonumber(entry.strength)
        if entryCount <= count and entryStrength <= strength then
          position = index + 1
        end
      end
      return position
    end
    function ObserveReads(entries, inspect)
      local carried = 5
      local observers = {}
      for i = 1, #entries do
        inspect(carried)
        local value = entries[i]
        local adjusted = value + carried
        observers[i] = function() return adjusted end
        carried = adjusted
      end
      return observers, carried
    end
  "#;
  check(
    sample,
    r#"
      local result = {}
      CopyLimits({{kind = 3}, {kind = 4}}, {{}, {}, {max = 80}, {max = 90}}, result)
      assert(result[3] == 80 and result[4] == 90)
      local position = CountBefore({{count = '2', strength = '5'}, {count = '3', strength = '8'}}, 3, 6)
      assert(position == 2 and CountBefore({}, 0, 0) == 0)
      local inspected = {}
      local observers, final = ObserveReads({2, 3}, function(n) inspected[#inspected + 1] = n end)
      assert(observers[1]() == 7 and observers[2]() == 10 and final == 10)
      assert(table.concat(inspected, ',') == '5,7')
      return 'checked'
    "#,
    &[".kind", ".strength", ".count"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  for index in [0, 1] {
    let (before, after) = (
      &original.main.children[index],
      &compiled.main.children[index],
    );
    let source = String::from_utf8_lossy(&recovered);
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn while_setup_initializers_stay_with_their_iteration() -> Result<()> {
  let sample = r#"
    function LastSegment(path)
      local start = 1
      while true do
        local found = string.find(path, "/", start)
        if not found then break end
        start = found + 1
      end
      return string.sub(path, start)
    end
    function ReadUntilStop(read)
      local latest = 0
      while true do
        local keepGoing
        latest, keepGoing = read(latest)
        if not keepGoing then break end
      end
      return latest
    end
    function KeepIterations(get, save)
      while true do
        local value = get()
        if not value then break end
        save(function() return value end)
      end
    end
    function VisitWhile(ready, get, save)
      while ready() do
        local item = get()
        save(item)
        save(item)
      end
    end
    function VisitItems(window)
      local item
      local box = window:Lookup("box")
      local count = box:GetCount()
      local index = 0
      while count > index do
        item = box:Lookup(index)
        if item then item:Show() end
        index = index + 1
      end
    end
  "#;
  check(
    sample,
    r#"
      assert(LastSegment("") == "" and LastSegment("folder/") == "")
      assert(LastSegment("name") == "name" and LastSegment("dir/path/name") == "name")
      local reads = {}
      local last = ReadUntilStop(function(previous)
        reads[#reads+1] = previous
        if previous == 0 then return 1, 0 end
        if previous == 1 then return 2, true end
        return false, nil
      end)
      assert(last == false and table.concat(reads, ",") == "0,1,2")
      local values = {10, 0, false}
      local i, saved = 0, {}
      KeepIterations(function() i = i + 1; return values[i] end,
        function(capture) saved[#saved+1] = capture end)
      assert(i == 3 and #saved == 2 and saved[1]() == 10 and saved[2]() == 0)
      local steps, seen = 0, {}
      VisitWhile(function() steps = steps + 1; return steps < 3 end,
        function() return "item" .. steps end, function(item) seen[#seen+1] = item end)
      assert(steps == 3 and table.concat(seen, ",") == "item1,item1,item2,item2")
      local shown = {}
      local box = {
        GetCount = function() return 3 end,
        Lookup = function(_, index)
          if index ~= 1 then return {Show = function() shown[#shown+1] = index end} end
        end,
      }
      VisitItems({Lookup = function(_, key) assert(key == "box"); return box end})
      assert(table.concat(shown, ",") == "0,2")
      return "while setup"
    "#,
    &["while true do\n    local "],
  )?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  for index in [0, 3, 4] {
    let (before, after) = (
      &original.main.children[index],
      &compiled.main.children[index],
    );
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
    assert!(
      before.constants == after.constants,
      "constant order changed"
    );
  }
  Ok(())
}

#[test]
fn keeps_guard_temporaries_local_before_a_later_nil_declaration() -> Result<()> {
  let sample = r#"
    function BuildMessages()
      local messages = {}
      if HasWarning then
        local message = MakeWarning()
        table.insert(messages, message)
      end
      if HasActiveView() or HasProjectView() or HasFallbackView() then
        local view = GetView()
        local title = GetTitle(view.Map, view.Instance)
        if title then
          local message = FormatTitle(title)
          table.insert(messages, message)
        end
      end
      local result = nil
      for _, text in ipairs(messages) do
        if not result then
          result = ""
        end
        result = result .. text
      end
      return result
    end
  "#;
  check(
    sample,
    r#"
      local visible, title = false, "South"
      function MakeWarning() return "warning:" end
      function HasActiveView() return false end
      function HasProjectView() return visible end
      function HasFallbackView() assert(not visible); return false end
      function GetView() assert(visible); return {Map = 541, Instance = 9} end
      function GetTitle(map, copy) assert(map == 541 and copy == 9); return title end
      function FormatTitle(name) return "[" .. name .. "]" end
      assert(BuildMessages() == nil)
      HasWarning = true
      assert(BuildMessages() == "warning:")
      visible = true
      assert(BuildMessages() == "warning:[South]")
      HasWarning = false
      assert(BuildMessages() == "[South]")
      title = nil
      assert(BuildMessages() == nil)
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_iterator_captures_lexical_after_a_preceding_branch_closes() -> Result<()> {
  let sample = r#"
    function BuildMenu(includeFirst, entries)
      local menu
      if includeFirst then
        local announce = function() Report("first") end
        local action = function() announce() end
        menu = {{activate = action}}
      end
      for name, value in pairs(entries) do
        menu = menu or {}
        table.insert(menu, {activate = function() Report(name, value) end})
      end
      return menu
    end
  "#;
  check(
    sample,
    r#"
      local collected = {}
      function Report(key, value)
        assert(collected[key] == nil)
        collected[key] = value or true
      end
      local menu = BuildMenu(true, {Ari = 10, Bo = 20})
      assert(#menu == 3)
      for _, item in ipairs(menu) do item.activate() end
      assert(collected.first and collected.Ari == 10 and collected.Bo == 20)
      collected = {}
      local later = BuildMenu(false, {Bo = 30})
      assert(#later == 1)
      later[1].activate()
      assert(collected.first == nil and collected.Bo == 30)
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn localizes_iteration_initializers_without_moving_live_or_captured_values() -> Result<()> {
  let sample = include_str!("corpus/fixtures/iteration_locals.lua");
  check(
    sample,
    r#"
      local slots = { [1]=true, [2]=true, [3]=true }
      local bag = { GetItem=function(key) return key==2 and {ready=false} or nil end }
      assert(not AllItemsReady(bag, slots))
      assert(AllItemsReady(bag, {[1]=true,[3]=true}))
      local total = LastSample(3, function(i) return i~=2 and i or nil end)
      assert(ReadFirstMatch(3, function(i) return i==2 and i or false end)==2)
      local callbacks = {}
      local last = CarryAcrossIterations(3,
        function(i, prior) return prior+i end,
        function(fn) callbacks[#callbacks+1]=fn end)
      assert(total==4 and last==6 and callbacks[1]()==6 and callbacks[3]()==6)
      local log = {}
      local function read(i)
        if i==2 then return false end
        if i then return i end
        return 1, 2, nil, 4, "tail"
      end
      local a, b, c, d, value = ReadBeforeAndAfter(2, read, function(x, y)
        assert(x==y)
        log[#log+1] = x
      end)
      assert(a==1 and b==2 and c==nil and d==4 and value=="tail")
      assert(#log==2 and log[1]==1 and log[2]=="tail")
      return "ok"
    "#,
    &["    local item = ", "    local value"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  // The item belongs after the generic loop's control slots. The other
  // sample deliberately allocates its temporary before the numeric loop.
  for i in [0, 3, 4] {
    let (before, after) = (&original.main.children[i], &compiled.main.children[i]);
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
  }
  Ok(())
}

#[test]
fn discovers_the_names_actually_exported_by_a_package_module() -> Result<()> {
  let sample = include_str!("corpus/fixtures/module_exports.lua");
  check(
    sample,
    r#"
    assert(PAGE_HOME==1 and PAGE_SETTINGS==9 and rawget(_G,"DISABLED")==false)
    local index, disabled=OpenPage("SETTINGS")
    assert(OnlyInCallback==nil and page_options.OnlyInCallback==14 and index==9 and disabled==false)
    return "ok"
  "#,
    &[" in pairs(", "_G["],
  )?;
  let compiler = Lua::new();
  let mut chunk = Chunk::decode(&compiler.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let alternate = Layout {
    int: 2,
    size_t: 4,
    instruction: 8,
    little_endian: !chunk.layout.little_endian,
    ..chunk.layout
  };
  let foreign = Chunk::decode(&chunk.encode(alternate)?)?;
  let mut source = Vec::new();
  reconstruct(&foreign, &mut source)?;
  let recompiled = Chunk::decode(&compiler.load(&source).into_function()?.dump(false))?;
  for script in [&foreign, &recompiled] {
    let names = luadec::exports::published_names(&script.main, "page_options");
    assert_eq!(
      names.into_iter().collect::<Vec<_>>(),
      ["DISABLED", "OpenPage", "PAGE", "PAGE_HOME", "PAGE_SETTINGS"]
    );
  }
  Ok(())
}

#[test]
fn implicit_nil_keeps_arguments_captures_and_multiple_results() -> Result<()> {
  check(
    include_str!("corpus/fixtures/initial_nil.lua"),
    r##"
    StoredGlobal=19
    assert(SaveArgument(false)==false and SaveArgument(31)==31)
    assert(select("#",ClearSaved())==2 and ClearSaved()==nil and StoredGlobal==nil)
    assert(select("#",BranchValue(false))==2 and BranchValue(false)==nil and BranchValue(true)==23)
    assert(CapturedValue(function(save) save("kept") end)=="kept")
    local first,n,last=LegacyValue(false,nil)
    assert(select("#",LegacyValue(false,nil))==3 and first==false and n==2 and last==nil)
    return "ok"
  "##,
    &["StoredGlobal = nil"],
  )?;
  Ok(())
}

#[test]
fn keeps_entry_slots_for_locals_assigned_after_a_guard() -> Result<()> {
  let sample = r#"
    function LinkSource(option, memberId)
      local marker, source, member
      if IsMember(memberId) then member = GetMember(memberId) end
      if not member then return end
      marker = member.GetMarker(option)
      if marker then source = marker.owner end
      Push(source, memberId)
    end
  "#;
  check(
    sample,
    r##"
      local calls = {}
      local function log(value) calls[#calls + 1] = value end
      local owner = {}
      function IsMember(id) log("is:" .. id); return id ~= 3 end
      function GetMember(id)
        log("get:" .. id)
        return { GetMarker = function(option)
          log("marker:" .. option)
          if id == 1 then return {owner = owner} end
        end }
      end
      function Push(source, id)
        if id == 1 then assert(source == owner) else assert(source == nil and id == 2) end
        log("push:" .. id)
      end
      for id = 1, 3 do assert(select("#", LinkSource("option", id)) == 0) end
      local trace = table.concat(calls, ",")
      assert(trace == "is:1,get:1,marker:option,push:1,is:2,get:2,marker:option,push:2,is:3")
      return trace
    "##,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_single_nil_declaration_inside_its_branch() -> Result<()> {
  let sample = r#"
    function Resolve(option, level)
      local mirror = FindMirror(option)
      if option and mirror and mirror ~= 0 then
        local found
        local member = FindMember()
        if member then found = member.GetLevel(option) end
        if found and found > 0 then
          option = mirror
          level = found
        end
      end
      return option, level
    end
  "#;
  check(
    sample,
    r##"
      local calls, answer, member = {}, nil, nil
      function FindMirror(option)
        calls[#calls + 1] = "mirror"
        if option then return 29 end
      end
      function FindMember()
        calls[#calls + 1] = "member"
        return member
      end
      local option, level = Resolve(false, 5)
      assert(option == false and level == 5)
      option, level = Resolve(12, 5)
      assert(option == 12 and level == 5)
      member = { GetLevel = function(option)
        assert(option == 12)
        calls[#calls + 1] = "level"
        return answer, 99
      end }
      option, level = Resolve(12, 5)
      assert(option == 12 and level == 5)
      answer = 0
      option, level = Resolve(12, 5)
      assert(option == 12 and level == 5)
      answer = 42
      option, level = Resolve(12, 5)
      assert(option == 29 and level == 42)
      local trace = table.concat(calls, ",")
      assert(trace == "mirror,mirror,member,mirror,member,level,mirror,member,level,mirror,member,level")
      return trace
    "##,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_guarded_nil_local_across_nested_call_assignments() -> Result<()> {
  let sample = r#"
    function Dispatch(context)
      if context.ReadStatus() then
        local status = context.ReadStatus()
        local id = status.id
        local target
        if id ~= 0 then
          if context.IsMember(id) then
            target = context.FindMember(id)
            if target then context.Deliver("member", target.id) end
          else
            target = context.FindPeer(id)
            if target then context.Deliver("peer", target.id) end
          end
          if not target then context.Deliver("missing") end
        else
          context.Deliver("fallback")
        end
        context.Clear()
      else
        context.Deliver("fallback")
      end
      context.Finish()
    end
  "#;
  let exercise = r#"
    local trace, status = {}, nil
    local function record(event) trace[#trace + 1] = event end
    local context = {
      ReadStatus = function() record("status"); return status end,
      IsMember = function(id) record("type:" .. id); return id ~= 2 end,
      FindMember = function(id)
        record("member:" .. id)
        if id == 1 then return {id = id + 10} end
      end,
      FindPeer = function(id) record("peer:" .. id); return {id = id + 20} end,
      Deliver = function(kind, id)
        record(kind .. (id and "=" .. id or ""))
      end,
      Clear = function() record("clear") end,
      Finish = function() record("finish") end,
    }

    Dispatch(context)
    for id = 0, 3 do
      status = {id = id}
      Dispatch(context)
    end
    local actual = table.concat(trace, ",")
    assert(actual == "status,fallback,finish,status,status,fallback,clear,finish,"
      .. "status,status,type:1,member:1,member=11,clear,finish,"
      .. "status,status,type:2,peer:2,peer=22,clear,finish,"
      .. "status,status,type:3,member:3,missing,clear,finish")
    return actual
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_nil_clear_after_using_the_local_in_a_branch() -> Result<()> {
  let sample = r#"
    function HidePopup()
      local frame = FindPopup()
      if frame then
        frame:FadeIn(0)
        frame:Hide()
        frame = nil
        PopupState.fading = false
      end
    end
  "#;
  check(
    sample,
    r#"
      local calls, frame = {}, nil
      function FindPopup() return frame end
      PopupState = {fading = true}
      HidePopup()
      assert(PopupState.fading and #calls == 0)
      frame = {
        FadeIn = function(self, time)
          assert(self == frame and time == 0)
          calls[#calls + 1] = "fade"
        end,
        Hide = function(self)
          assert(self == frame)
          calls[#calls + 1] = "hide"
        end,
      }
      HidePopup()
      assert(not PopupState.fading and table.concat(calls, ",") == "fade,hide")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_nil_clear_of_the_local_tested_by_a_guard() -> Result<()> {
  let sample = r#"
    function ReopenWindow(id)
      local frame = FindOpenWindow()
      if frame then
        ClosePanelView()
        frame = nil
      end
      frame = OpenPanelView()
      InitWindow(id, frame)
    end
  "#;
  check(
    sample,
    r#"
      local frame, trace = nil, {}
      function FindOpenWindow() return frame end
      function ClosePanelView()
        assert(frame)
        frame.closed = true
        frame = nil
        trace[#trace + 1] = "closed"
      end
      function OpenPanelView()
        assert(frame == nil)
        frame = {}
        trace[#trace + 1] = "opened"
        return frame
      end
      function InitWindow(id, opened)
        assert(opened == frame and not opened.closed)
        trace[#trace + 1] = id
      end
      ReopenWindow("Ari")
      local first = frame
      ReopenWindow("Bo")
      assert(first.closed and frame ~= first)
      local result = table.concat(trace, ",")
      assert(result == "opened,Ari,closed,opened,Bo")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_nil_clear_of_a_visible_iterator_value() -> Result<()> {
  let sample = r#"
    function ReadEntries(entries)
      for _, value in pairs(entries) do
        if type(value) ~= "function" then
          value = nil
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local seen, originalType = {}, type
      local callback = function() end
      function type(value)
        local kind = originalType(value)
        seen[#seen + 1] = kind
        return kind
      end
      local entries = {name = "Bo", count = 3, callback = callback}
      ReadEntries(entries)
      ReadEntries({})
      type = originalType
      assert(entries.name == "Bo" and entries.count == 3 and entries.callback == callback)
      table.sort(seen)
      local result = table.concat(seen, ",")
      assert(result == "function,number,string")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_capture_close_before_a_returning_branch_join() -> Result<()> {
  let sample = r#"
    function ScheduleItem(control)
      if control.open then
        if control.preview then
          local item = Lookup(control.index)
          if item then Record(item.name) end
          return
        end
        local id = control.id
        local group = Group(id)
        if group then
          local selection = control.selection
          Schedule(function() Record(id, selection) end)
        end
        return
      end
      Record('closed')
    end
  "#;
  let exercise = r#"
    local trace, callbacks = {}, {}
    function Lookup(index) return index and {name = 'preview-' .. index} end
    function Group(id) return id ~= 0 end
    function Record(id, selection)
      trace[#trace + 1] = selection and id .. ':' .. selection or id
    end
    function Schedule(callback) callbacks[#callbacks + 1] = callback end
    ScheduleItem({open = true, id = 4, selection = 7})
    ScheduleItem({open = true, preview = true, index = 11})
    ScheduleItem({open = true, id = 0})
    ScheduleItem({open = true, id = 5, selection = 12})
    ScheduleItem({open = false})
    callbacks[2]()
    callbacks[1]()
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn keeps_guard_updates_below_the_captured_declarations() -> Result<()> {
  let sample = r#"
    function ShowItem(name, control)
      if name == 'empty' then
        local id, a, b = control:GetData()
        local member = GetMember()
        local item = FindItem(member, a, b)
        if not item then return end
        local currentA, currentB = member.GetSelection()
        if currentA and currentB and currentA == a and currentB == b then
          Open(a, b, control)
        end
      elseif string.find(name, 'popup') or string.find(name, 'picker') then
        local source
        if control:GetType() == 'Box' then
          source = control:GetParent()
        else
          source = control
        end
        local member = GetMember()
        local a = source.a
        local b = source.b
        local x, y = source:GetPosition()
        Menu(x, y, function() return a, b end)
      end
    end
  "#;
  let exercise = r#"
    local callbacks, trace = {}, {}
    local function record(...) trace[#trace + 1] = table.concat({...}, ':') end
    local owner = {a = 8, b = 9, GetPosition = function() return 6, 7 end}
    local control = {
      a = 3, b = 4,
      GetData = function() return 0, 1, 2 end,
      GetPosition = function() return 10, 11 end,
      GetParent = function() return owner end,
      GetType = function() return 'Box' end,
    }
    function GetMember()
      record('member')
      return {GetSelection = function() return 1, 2 end}
    end
    function FindItem() return true end
    function Open(a, b, control) record('open', a, b, control.a) end
    function Menu(x, y, callback)
      record('menu', x, y)
      callbacks[#callbacks + 1] = callback
    end
    ShowItem('popup', control)
    ShowItem('empty', control)
    control.GetType = function() return 'Widget' end
    ShowItem('picker', control)
    record(callbacks[2]())
    record(callbacks[1]())
    return table.concat(trace, ',')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn keeps_a_captured_branch_local_before_implicit_return() -> Result<()> {
  let sample = r#"
    function Schedule()
      if Pending() <= 0 then
        local owner = CurrentFrame
        FrameCall(function() return owner end)
      end
    end
  "#;
  check(
    sample,
    r#"
      local pending, callbacks = 1, {}
      function Pending() return pending end
      function FrameCall(callback) callbacks[#callbacks + 1] = callback end
      CurrentFrame = {}
      Schedule()
      assert(#callbacks == 0)
      pending = 0
      local first = CurrentFrame
      Schedule()
      local second = {}
      CurrentFrame = second
      Schedule()
      CurrentFrame = nil
      assert(#callbacks == 2 and callbacks[1]() == first and callbacks[2]() == second)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_nil_locals_inside_conditional_loops() -> Result<()> {
  let sample = r#"
    function Walk(read, show)
      while true do
        local entry = read()
        if not entry then break end
        local text
        if entry.visible then text = entry.text end
        if text then show(text) end
      end
    end
  "#;
  check(
    sample,
    r#"
      local rows = {{visible = true, text = "first"}, {}, {visible = true, text = "last"}}
      local index, trace = 0, {}
      Walk(function()
        index = index + 1
        assert(index <= 4)
        return rows[index]
      end, function(text) trace[#trace + 1] = text end)
      assert(index == 4 and table.concat(trace, ",") == "first,last")
      return table.concat(trace, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)?;

  check(
    r#"
      function Collect(read, save, done)
        repeat
          local value
          local row = read()
          if row then value = row.value end
          save(function() return value end)
        until done(value)
      end
    "#,
    r#"
      local rows = {{value = 5}, {}, {value = false}, {value = "stop"}}
      local index, callbacks = 0, {}
      Collect(function()
        index = index + 1
        assert(index <= 4)
        return rows[index]
      end, function(callback) callbacks[#callbacks + 1] = callback end,
      function(value) return value == "stop" end)
      assert(index == 4 and #callbacks == 4)
      assert(callbacks[1]() == 5 and callbacks[2]() == nil)
      assert(callbacks[3]() == false and callbacks[4]() == "stop")
      return "captured"
    "#,
    &[],
  )
}

#[test]
fn iterator_names_preserve_scopes_captures_and_result_positions() -> Result<()> {
  let sample = include_str!("corpus/fixtures/iterator_bindings.lua");
  check(
    sample,
    r#"
    local results = {}
    Items({14, 19}, function(v) results[#results+1] = v end)
    assert(table.concat(results, ",") == "14,19")
    Keys({large=8}, function(k,v) assert(k=="large" and v==8) end)
    local f = {}
    Callbacks({{5,6},{7}}, function(cb) f[#f+1]=cb end)
    for i, expected in ipairs({5,6,7}) do
      local index, item=f[i]()
      assert(index == (i==3 and 2 or 1) and item==expected)
    end
    Three(function(_, last) if not last then return 9, false, "third" end end,
      function(v) assert(v=="third"); results[#results+1]=v end)
    _, item = "global", "another global"
    Globals({42}, function(cb)
      local a,b,c=cb()
      assert(a==_ and b==item and c==42)
    end)
    return table.concat(results, ",")
  "#,
    &[" in ipairs(", " in pairs("],
  )?;
  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  let mut debug = Vec::new();
  reconstruct(&chunk, &mut debug)?;
  assert!(String::from_utf8(debug)?.contains("for position, entry in ipairs("));
  strip_debug(&mut chunk.main);
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  let source = String::from_utf8(source)?;
  for expected in [
    "for _, item in ipairs(",
    "for key, value in pairs(",
    "for _, _, ",
    "for index, item_2 in ipairs(",
  ] {
    assert!(source.contains(expected), "missing {expected} in {source}");
  }
  Ok(())
}

#[test]
fn numeric_literals_preserve_power_precedence_and_signs() -> Result<()> {
  check(
    include_str!("corpus/fixtures/numeric_literals.lua"),
    r#"
      local base, exponent = PowerPair(2)
      assert(base==4 and exponent==0.125)
      local t={}; local calls=0
      setmetatable(t,{__pow=function(a,b)
        calls=calls+1
        if a==t then assert(b==-3) else assert(a==-2 and b==t) end
        return calls
      end})
      base,exponent=PowerPair(t)
      assert(base==1 and exponent==2)
      local key,list,tiny,last=NegativeFields(2)
      assert(key==-9 and list==-12 and tiny==1e-8 and last==-9)
      local a,b,c,d=SignedOperands(2)
      assert(a==-0.25 and b==0.25 and c==4 and d=="2-2")
      return tostring(calls)
    "#,
    &[
      "(-2) ^ arg1",
      "arg1 ^ -3",
      "[-4]",
      "1e-8",
      "arg1 - -2",
      "arg1 .. -2",
    ],
  )
}

#[test]
fn floating_point_literals_round_trip_across_exponents_and_layouts() -> Result<()> {
  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load("return 1").into_function()?.dump(false))?;
  let equals = lua
    .load(
      r#"
    local recovered, expected = ...
    local value = recovered()
    if expected ~= expected then return value ~= value end
    return value == expected and (value ~= 0 or 1/value == 1/expected)
  "#,
    )
    .into_function()?;
  chunk.layout = Layout {
    int: 2,
    size_t: 8,
    instruction: 8,
    number: 4,
    integral: false,
    ..chunk.layout
  };
  for (width, fraction_bits, exponents) in [(4, 23, 256), (8, 52, 2048)] {
    chunk.layout.number = width;
    let fraction_mask = (1_u64 << fraction_bits) - 1;
    let infinity = (exponents - 1) << fraction_bits;
    let mut patterns = vec![0, 1, fraction_mask, infinity - 1, infinity, infinity + 1];
    for exponent in 0..exponents {
      let fraction = exponent.wrapping_mul(0x9e3779b97f4a7c15) & fraction_mask;
      patterns.push((exponent << fraction_bits) | fraction);
    }
    for little_endian in [false, true] {
      chunk.layout.little_endian = little_endian;
      for &magnitude in &patterns {
        for sign in [0, 1_u64 << (8 * width - 1)] {
          let bits = magnitude | sign;
          let expected = if width == 4 {
            f64::from(f32::from_bits(bits as u32))
          } else {
            f64::from_bits(bits)
          };
          chunk.main.constants[0] = Constant::Number(bits);
          let bytes = chunk.encode(chunk.layout)?;
          let mut source = Vec::new();
          reconstruct(&Chunk::decode(&bytes)?, &mut source)?;
          assert!(
            equals.call::<_, bool>((lua.load(&source).into_function()?, expected))?,
            "{width}-byte number {bits:x} in {}",
            String::from_utf8_lossy(&source)
          );
        }
      }
    }
  }
  Ok(())
}

#[test]
fn function_declarations_keep_recursive_bindings_and_table_lookup_order() -> Result<()> {
  check(
    include_str!("corpus/fixtures/function_declarations.lua"),
    r#"
      local trace, installed = {}, {}
      local callbacks = setmetatable({}, {
        __newindex=function(_, k, fn) trace[#trace+1]="store."..k; installed[k]=fn end,
        __index=installed
      })
      local api = setmetatable({}, {__index=function(_, k)
        trace[#trace+1]="get."..k
        if k == "callbacks" then return callbacks end
      end})
      local sum = Install(api, function() trace[#trace+1]="key"; return "chosen" end)
      assert(table.concat(trace,",")=="get.callbacks,store.total,key")
      assert(sum(5)==15 and installed.total(8)==36 and api["end"]()==installed.total)
      assert(select('#', api.chosen(9))==3 and select(3,api.chosen(9))==false)
      assert(Replace()()()=="second")
      return table.concat(trace, ",")
    "#,
    &["local function ", ".callbacks.total(", "[\"end\"] = "],
  )
}

#[test]
fn list_constructor_does_not_keep_slots_reserved_for_a_later_recursive_local() -> Result<()> {
  fn assert_instructions_match(before: &Function, after: &Function, source: &str) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert_eq!(before.children.len(), after.children.len(), "{source}");
    assert!(before.constants == after.constants, "{source}");
    for (left, right) in before.children.iter().zip(&after.children) {
      assert_instructions_match(left, right, source);
    }
  }

  let sample = r#"
    local directions = {"north", "south", "east", "west", "inside", "outside"}
    local state = {}
    local function choose(n)
      if n > 2 then return choose(n - 1) end
      return directions[n], state
    end
    Choose = choose

    function CountDown(number)
      local start = math.ceil(number)
      local tick = nil
      tick = function(n)
        if n > 0 then return tick(n - 1) end
        return n
      end
      return tick, start
    end
  "#;
  check(
    sample,
    r#"
      local first, state = Choose(1)
      local second, same = Choose(4)
      assert(first == "north" and second == "south" and same == state)
      local tick, start = CountDown(3.2)
      assert(tick(3) == 0 and start == 4)
      return table.concat({first, second}, ",")
    "#,
    &["\"north\", \"south\"", "local function "],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let source = String::from_utf8_lossy(&recovered);
  assert!(!source.contains("__lua_setlist"), "{source}");
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_instructions_match(&original.main, &compiled.main, &source);
  Ok(())
}

#[test]
fn field_function_declarations_keep_captured_receivers_and_shared_handlers() -> Result<()> {
  check(
    include_str!("corpus/fixtures/field_functions.lua"),
    r#"
      local target, stored, trace = {}, {}, {}
      local original = setmetatable({}, {__newindex=function(self, key, fn)
        trace[#trace+1] = key
        stored[key] = fn
        assert(fn(target) == self)
      end})
      InstallBoard(original)
      assert(table.concat(trace) == "OnScore" and stored.OnReset == nil)
      assert(target.OnReset() == target)
      assert(stored.OnScore(original) == target and target.OnReset() == original)
      local callbacks = {}
      local registered = InstallAliases(callbacks)
      assert(registered == callbacks.OnJoin and registered == callbacks.OnLeave)
      assert(registered() == callbacks)
      return table.concat(trace)
    "#,
    &[".OnScore(", ".OnReset("],
  )
}

#[test]
fn retains_adjacent_scalar_declarations_before_table_locals() -> Result<()> {
  let sample = r#"
    module("LayoutWeights", package.seeall)
    local base = 7000
    local legacyWindowName = "examples/overview"
    local legacyProfile = "examples/details"
    local choices = {COMPACT = 1, EXPANDED = 2}
    local weights = {[1] = 21, [2] = 37}

    function Choose(name)
      return choices[name]
    end

    function Amount(n)
      return base + weights[n]
    end
  "#;
  check(
    sample,
    r#"
      local prize = LayoutWeights
      assert(prize.Choose("COMPACT") == 1 and prize.Choose("EXPANDED") == 2)
      assert(prize.Amount(1) == 7021 and prize.Amount(2) == 7037)
      return tostring(prize.Amount(2))
    "#,
    &["examples/overview", "examples/details", "COMPACT = 1"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn reuses_the_local_returned_by_an_earlier_guard() -> Result<()> {
  let sample = r#"
    function ReadProfile()
      local profile = 1
      local actor = GetActor()
      if not actor then return profile end
      profile = actor.profile
      return profile
    end

    function ReadDirectly()
      local profile = 1
      local actor = GetActor()
      if not actor then return profile end
      return actor.profile
    end
  "#;
  check(
    sample,
    r#"
      function GetActor() return nil end
      assert(ReadProfile() == 1 and ReadDirectly() == 1)
      function GetActor() return {profile = 7} end
      assert(ReadProfile() == 7 and ReadDirectly() == 7)
      return tostring(ReadProfile())
    "#,
    &["if not ", ".profile"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_two_field_stores_with_a_direct_final_operand() -> Result<()> {
  let sample = r#"
    function Update(first, second)
      Scores.attack, Scores.defense = first, second
    end

    function Clear()
      Scores.attack, Scores.defense = nil, nil
    end
  "#;
  check(
    sample,
    r#"
      local events, lookup = {}, 0
      local function record(value) events[#events + 1] = value end
      setmetatable(_G, {__index = function(_, name)
        assert(name == "Scores")
        lookup = lookup + 1
        local id = lookup
        record("lookup " .. id)
        return setmetatable({}, {__newindex = function(_, key, value)
          record(id .. " " .. key .. "=" .. tostring(value))
        end})
      end})
      Update(21, 43)
      Clear()
      setmetatable(_G, nil)
      local trace = table.concat(events, ",")
      assert(trace == "lookup 1,lookup 2,2 defense=43,1 attack=21,lookup 3,lookup 4,4 defense=nil,3 attack=nil")
      return trace
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn parallel_indexed_stores_recover_the_frame_before_a_direct_return() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function log(value) trace[#trace + 1] = value end
    local function sink(name)
      return setmetatable({}, {__newindex = function(_, key, value)
        log(name .. '.' .. key .. '=' .. value)
      end})
    end
    for _, update in ipairs({Parallel, Staged}) do
      local fields = {result = sink('original'), target = 'first'}
      local state = setmetatable({}, {
        __index = function(_, key) log('read ' .. key); return fields[key] end,
        __newindex = function(_, key, value) log('state.' .. key .. '=' .. value) end,
      })
      local element = { Resolve = function()
        log('resolve')
        fields.result, fields.target = sink('replacement'), 'second'
        return 21, 34, 55
      end }
      update(state, element)
    end
    local sequence = 'read result,read target,resolve,original.first=34,state.action=21'
    local actual = table.concat(trace, ',')
    assert(actual == sequence .. ',' .. sequence, actual)
    return actual
  "#;
  for tail in ["return state", "return", ""] {
    let sample = format!(
      "function Parallel(state, element)\n\
         state.action, state.result[state.target] = element:Resolve()\n{tail}\nend\n\
       function Staged(state, element)\n\
         local result, key = state.result, state.target\n\
         local action, value = element:Resolve()\n\
         result[key] = value\nstate.action = action\n{tail}\nend\n\
       function Reassigned(state, element, result)\n\
         Observe('action')\nresult = state.result\nlocal key = state.target\n\
         state.action, result[key] = element:Resolve()\nreturn state\nend\n\
       function Reused(state, element)\n\
         Observe('action')\nlocal result = Old(state)\nUse(result)\n\
         result = state.result\nlocal key = state.target\n\
         state.action, result[key] = element:Resolve()\nreturn state\nend"
    );
    let lua = Lua::new();
    let original = Chunk::decode(&lua.load(&sample).into_function()?.dump(true))?;
    let solved = solve_roundtrip(&original, |source| {
      Chunk::decode(&lua.load(source).into_function()?.dump(true))
    })?;
    let source = String::from_utf8(solved.source)?;
    compare_executable(&original.main, &solved.compiled.main, &source);
    assert!(source.contains(".action,"), "{source}");
    assert_eq!(
      run(sample.as_bytes(), exercise)?,
      run(source.as_bytes(), exercise)?
    );
  }
  Ok(())
}

#[test]
fn recovers_parallel_assignments_with_constructor_results() -> Result<()> {
  let sample = r#"
    local step = DoStep
    function Build(first, second)
      Other.first, Other.second = {key = step('one', first)}, {key = step('two', second)}
      Observe(first)
    end
  "#;
  let sample =
    format!("function DoStep(label, value) Observe(label); return value, 'extra' end\n{sample}");
  check_executable_roundtrip(&sample)?;
  check(
    &sample,
    r#"
      local trace, stored = {}, {}
      function Observe(value) trace[#trace + 1] = tostring(value) end
      Other = setmetatable({}, {__newindex = function(_, key, value)
        Observe(key .. '=' .. value.key)
        stored[key] = value.key
      end})
      Build(8, 13)
      assert(stored.first == 8 and stored.second == 13)
      local actual = table.concat(trace, ',')
      assert(actual == 'one,two,second=13,first=8,8', actual)
      return actual
    "#,
    &["Other.first, Other.second ="],
  )
}

#[test]
fn recovers_parallel_field_stores_without_reordering_writes() -> Result<()> {
  let sample = r#"
    local totals = {}
    function SetTotals(table) totals = table end
    function Update()
      totals.bySeason, totals.overall = GetTotals()
    end
    function UpdateParameter(destination)
      destination.bySeason, destination.overall = GetTotals()
    end
  "#;
  check(
    sample,
    r#"
      local events = {}
      local first = setmetatable({}, {__newindex = function(_, key, value)
        events[#events + 1] = key .. ":" .. value
      end})
      local replacement = {}
      SetTotals(first)
      function GetTotals()
        events[#events + 1] = "call"
        SetTotals(replacement)
        return 6, 17
      end
      Update()
      UpdateParameter(first)
      local trace = table.concat(events, ",")
      assert(trace == "call,overall:17,bySeason:6,call,overall:17,bySeason:6")
      assert(next(replacement) == nil)
      return trace
    "#,
    &[".bySeason,", ".overall = GetTotals()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_constant_order_for_a_staged_global_assignment() -> Result<()> {
  let sample = r#"
    function SetStaged()
      local value = Read(PaletteChoice)
      PaletteResult = value
    end

    function SetDirect()
      PaletteResult = Read(PaletteChoice)
    end
  "#;
  check(
    sample,
    r#"
      for _, setter in ipairs({SetStaged, SetDirect}) do
        local events = {}
        setfenv(setter, setmetatable({}, {
          __index = function(_, key)
            events[#events + 1] = key
            if key == "PaletteChoice" then return 6 end
            assert(key == "Read")
            return function(selection)
              events[#events + 1] = "call"
              assert(selection == 6)
              return 17
            end
          end,
          __newindex = function(_, key, value)
            events[#events + 1] = key .. ":" .. value
          end,
        }))
        setter()
        assert(table.concat(events, ",") == "Read,PaletteChoice,call,PaletteResult:17")
      end
      return "checked"
    "#,
    &["PaletteResult = Read(PaletteChoice)"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn late_call_results_can_be_declared_in_the_for_body() -> Result<()> {
  let sample = r#"
    function Collect(page)
      local active = {}
      for index = 1, ReportCount(page) do
        local key = ReportKey(1, page)
        local kind, id, extra1, extra2 = ReportValue(key, index)
        if kind == OPTION then active[id] = true end
      end
      return active
    end
  "#;
  check(
    sample,
    r#"
      OPTION = 1
      function ReportCount(page) assert(page == 12); return 3 end
      function ReportKey(prefix, page) return prefix + page end
      function ReportValue(key, index)
        return index % 2, key * index, nil, 99
      end
      local active = Collect(12)
      assert(active[13] and not active[26] and active[39])
      return tostring(active[39])
    "#,
    &["for index = 1, ReportCount(", " = ReportValue("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_stores_on_a_local_receiver() -> Result<()> {
  let sample = r#"
    function Move(record, x, y)
      record.x, record.y = x, y
      Show(true, x, y)
    end

    function Save(record, x, y)
      local copy = x
      record.y = y
      record.x = copy
      Show(true, x, y)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local record = setmetatable({}, {__newindex = function(_, key, value)
        trace[#trace + 1] = key .. '=' .. value
      end})
      function Show(enabled, x, y)
        assert(enabled)
        trace[#trace + 1] = 'show=' .. x .. '/' .. y
      end
      Move(record, 12, 31)
      Save(record, 18, 55)
      local result = table.concat(trace, ',')
      assert(result == 'y=31,x=12,show=12/31,y=55,x=18,show=18/55')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_staged_table_receivers_before_parallel_call_results() -> Result<()> {
  let sample = r#"
    function Layout(width, image)
      Panel.x, Panel.y = width, image:GetHeight()
    end

    function Upgrade(slots, key)
      slots[key].row, slots[key].col = Read()
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      local function target(name)
        return setmetatable({}, {__newindex = function(_, field, value)
          record(name .. '.' .. field .. '=' .. value)
        end})
      end
      local left, right = target('left'), target('right')
      local reads = 0
      setfenv(Layout, setmetatable({}, {__index = function(_, key)
        assert(key == 'Panel')
        reads = reads + 1
        record('panel' .. reads)
        return reads == 1 and left or right
      end}))
      local image = {GetHeight = function()
        record('height')
        return 47, 'unused'
      end}
      Layout(81, image)
      reads = 0
      local slots = setmetatable({}, {__index = function(_, key)
        assert(key == 9)
        reads = reads + 1
        record('slot' .. reads)
        return reads == 1 and left or right
      end})
      function Read()
        record('read')
        return 3, 5, 'unused'
      end
      Upgrade(slots, 9)
      local result = table.concat(trace, ',')
      assert(result == 'panel1,panel2,height,right.y=47,left.x=81,slot1,slot2,read,right.col=5,left.row=3')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_results_before_a_table_and_loop_reuse_the_slots() -> Result<()> {
  let sample = r#"
    function Upgrade(read)
      local record = {}
      record.low, record.high = read()
      local notes = {}
      for i = 0, 2 do notes[i] = record.low end
      return record, notes
    end

    function Explicit(read)
      local record = {}
      local first, last = read()
      record.high = last
      record.low = first
      first = {}
      for i = 0, 2 do first[i] = record.low end
      return record, first
    end
  "#;
  check(
    sample,
    r#"
      local reads = 0
      local function read()
        reads = reads + 1
        return reads + 70, reads + 90, 'discarded'
      end
      for call, upgrade in ipairs({Upgrade, Explicit}) do
        local record, notes = upgrade(read)
        assert(record.low == call + 70 and record.high == call + 90)
        for i = 0, 2 do assert(notes[i] == record.low) end
        assert(notes[3] == nil)
      end
      assert(reads == 2)
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_results_before_the_next_call_reuses_the_slots() -> Result<()> {
  let sample = r#"
    function Update(read, notify)
      local row = {}
      row.first, row.second = read()
      notify(row)
    end

    function Explicit(read, notify)
      local row = {}
      local first, second = read()
      row.second = second
      row.first = first
      notify(row)
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local function read()
        calls = calls + 1
        if calls == 1 then return false, 73, 'discarded' end
        return 76, nil, 'discarded'
      end
      Update(read, function(row, ...)
        assert(calls == 1 and select('#', ...) == 0)
        assert(row.first == false and row.second == 73)
      end)
      Explicit(read, function(row, ...)
        assert(calls == 2 and select('#', ...) == 0)
        assert(row.first == 76 and row.second == nil)
      end)
      assert(calls == 2)
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_terminal_field_assignments_from_a_method_on_the_same_receiver() -> Result<()> {
  let sample = r#"
    function Snapshot(find)
      local control = find()
      control.width, control.height = control:GetSize()
    end

    function Explicit(find)
      local control = find()
      local width, height = control:GetSize()
      control.height = height
      control.width = width
    end

    function WithNames(find, notify)
      local known = {'width', 'height', 'GetSize'}
      local control = find(known)
      local width, height = control:GetSize()
      control.height = height
      control.width = width
      notify(control)
    end
  "#;
  check(
    sample,
    r#"
      for index, snapshot in ipairs({Snapshot, Explicit, WithNames}) do
        local trace, control = {}, {}
        local function record(value) trace[#trace + 1] = value end
        function control:GetSize()
          assert(self == control)
          record('size')
          return 72, 49, 'unused'
        end
        setmetatable(control, {__newindex = function(self, key, value)
          record(key .. '=' .. value)
          rawset(self, key, value)
        end})
        snapshot(function(names)
          if index == 3 then
            assert(table.concat(names, '/') == 'width/height/GetSize')
          else
            assert(names == nil)
          end
          record('find')
          return control
        end, function(value)
          assert(value == control and value.width == 72 and value.height == 49)
          record('notify')
        end)
        local expected = 'find,size,height=49,width=72'
        if index == 3 then expected = expected .. ',notify' end
        assert(table.concat(trace, ',') == expected)
      end
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_result_slots_across_consecutive_parallel_field_assignments() -> Result<()> {
  let sample = r#"
    function Snapshot(find, notify)
      local control = find()
      control.width, control.height = control:GetSize()
      control.left, control.top = control:GetRelativePosition()
      notify(control)
    end

    function Explicit(find, notify)
      local control = find()
      local width, height = control:GetSize()
      control.height = height
      control.width = width
      control.left, control.top = control:GetRelativePosition()
      notify(control)
    end
  "#;
  check(
    sample,
    r#"
      for _, snapshot in ipairs({Snapshot, Explicit}) do
        local trace, control = {}, {}
        local function record(value) trace[#trace + 1] = value end
        function control:GetSize()
          assert(self == control)
          record('size')
          return 72, 49, 'unused'
        end
        function control:GetRelativePosition()
          assert(self == control and self.width == 72 and self.height == 49)
          record('position')
          return 11, 17, 'unused'
        end
        setmetatable(control, {__newindex = function(self, key, value)
          record(key .. '=' .. value)
          rawset(self, key, value)
        end})
        snapshot(function() record('find'); return control end, function(value)
          assert(value == control and value.left == 11 and value.top == 17)
          record('notify')
        end)
        assert(table.concat(trace, ',') == 'find,size,height=49,width=72,position,top=17,left=11,notify')
      end
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn reuses_slots_across_parallel_assignments_with_prepared_operands() -> Result<()> {
  let sample = r#"
    function AssignFields(destination, source, notify)
      local target = destination.view
      target.area = source.grid_w * source.grid_h
      target.grid_w, target.grid_h = source.grid_w, source.grid_h
      target.image_w, target.image_h = source.image_w, source.image_h
      target.kind = source.kind
      notify(target)
    end

    function AssignIndexed(destination, source, key, notify)
      destination.grid_w, destination.grid_h = source[key].grid_w, source[key].grid_h
      destination.image_w, destination.image_h = source[key].image_w, source[key].image_h
      destination.kind = destination.kind or source[key].kind
      notify(destination)
    end

    function Translate(dx, dy, dz)
      local target = GetOffsets()
      target.x, target.y, target.z = target.x + dx, target.y + dy, target.z + dz
      target.u, target.v, target.w = target.u + dx, target.v + dy, target.w + dz
      Notify(target)
    end
  "#;
  let exercise = r#"
    local input = {grid_w = 2, grid_h = 3, image_w = 8, image_h = 9, kind = 'grid'}
    local output, trace = {}, {}
    local function record(event) trace[#trace + 1] = event end
    local source = setmetatable({}, {__index = function(_, key)
      record('read:' .. key)
      return input[key]
    end})
    local target = setmetatable({}, {
      __index = function(_, key)
        record('target:' .. key)
        return output[key]
      end,
      __newindex = function(_, key, value)
        record(key .. '=' .. value)
        output[key] = value
      end,
    })
    local function notify(value)
      assert(value == target)
      record('notify')
    end
    local writes = 'read:grid_w,read:grid_h,grid_h=3,grid_w=2,read:image_w,read:image_h,image_h=9,image_w=8,'
    AssignFields({view = target}, source, notify)
    assert(table.concat(trace, ',') == 'read:grid_w,read:grid_h,area=6,' .. writes .. 'read:kind,kind=grid,notify')

    local indexed = setmetatable({}, {__index = function(_, key)
      assert(key == 'selected')
      record('lookup')
      return source
    end})
    local indexed_writes = writes:gsub('read:', 'lookup,read:')
    for _, kind in ipairs({'custom', false}) do
      output.kind, trace = kind, {}
      AssignIndexed(target, indexed, 'selected', notify)
      local expected = kind and 'kind=custom' or 'lookup,read:kind,kind=grid'
      assert(table.concat(trace, ',') == indexed_writes .. 'target:kind,' .. expected .. ',notify')
    end

    output, trace = {x = 1, y = 2, z = 3, u = 10, v = 20, w = 30}, {}
    function GetOffsets() return target end
    Notify = notify
    Translate(1, 2, 3)
    local actual = table.concat(trace, ',')
    assert(actual == 'target:x,target:y,target:z,z=6,y=4,x=2,target:u,target:v,target:w,w=33,v=22,u=11,notify')
    return actual
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_results_before_an_assigned_call_reuses_the_slots() -> Result<()> {
  let sample = r#"
    function ReadBounds(create, total)
      local panel = create()
      panel.x, panel.y = panel:ReadPosition()
      panel.width, panel.height = panel:ReadSize()
      total = math.max(total, panel.x + panel.width)
      return total
    end

    function ReadBoundsUsingLocals(create, total)
      local panel = create()
      panel.x, panel.y = panel:ReadPosition()
      local width, height = panel:ReadSize()
      panel.height = height
      panel.width = width
      total = math.max(total, panel.x + panel.width)
      return total
    end

    function ReadBoundsWithNestedCall(create, limit, getOffset)
      local panel = create()
      panel.x, panel.y = panel:ReadPosition()
      panel.width, panel.height = panel:ReadSize()
      limit = math.max(limit, getOffset(panel.x))
      return limit
    end

    function ReadBoundsWithMethodResult(create, report)
      local panel = create()
      panel.x, panel.y = panel:ReadPosition()
      panel.width, panel.height = panel:ReadSize()
      report = panel:Measure(report, panel.width)
      return report
    end
  "#;
  check(
    sample,
    r#"
      for index, read in ipairs({ReadBounds, ReadBoundsUsingLocals,
                                 ReadBoundsWithNestedCall, ReadBoundsWithMethodResult}) do
        local trace, panel = {}, {}
        local function record(value) trace[#trace + 1] = value end
        function panel:ReadPosition()
          assert(self == panel)
          return 11, 17, 'discarded'
        end
        function panel:ReadSize()
          assert(self == panel and self.x == 11 and self.y == 17)
          return 72, 49, 'discarded'
        end
        function panel:Measure(current, width)
          assert(self == panel and current == 80 and width == 72)
          return current + width, 'discarded'
        end
        setmetatable(panel, {__newindex = function(self, key, value)
          record(key .. '=' .. value)
          rawset(self, key, value)
        end})
        local result = read(function() return panel end, 80, function(x)
          assert(index == 3 and x == 11 and panel.width == 72)
          return x * 8, 97
        end)
        assert(result == ({83, 83, 97, 152})[index])
        assert(table.concat(trace, ',') == 'y=17,x=11,height=49,width=72')
      end
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn scopes_direct_call_results_after_a_nil_argument() -> Result<()> {
  let sample = r#"
    function OnHover()
      local name = this:GetName()
      if name == 'tile' then
        this.hover = true
        local x, y = this:GetPosition()
        local w, h = this:GetSize()
        local dims = {x, y, w, h}
        local name, text, xml, title, shift = Tips.Get(this.id, nil)
        Draw(text, {p = dims, name = name, xml = xml, title = title, shift = shift})
        return true
      end
    end

    function ReadSaved(get)
      local name, text
      if this.active then
        name, text = get(this.id, nil)
      end
      return name, text
    end
  "#;
  check(
    sample,
    r#"
      this = {id = 71, name = 'other'}
      function this:GetName() return self.name end
      function this:GetPosition() return 12, 43 end
      function this:GetSize() return 80, 68 end
      local calls, displayed = 0, 0
      local function read(id, ...)
        assert(id == 71 and select('#', ...) == 1 and ... == nil)
        calls = calls + 1
        return 'preset', 'note', nil, 'source', false, 'discarded'
      end
      Tips = {Get = read}
      function Draw(text, tip)
        assert(text == 'note' and tip.name == 'preset' and tip.xml == nil)
        assert(tip.title == 'source' and tip.shift == false)
        assert(table.concat(tip.p, '/') == '12/43/80/68')
        displayed = displayed + 1
      end
      assert(OnHover() == nil and this.hover == nil)
      local name, text = ReadSaved(read)
      assert(name == nil and text == nil and calls == 0)
      this.name = 'tile'
      this.active = true
      assert(OnHover() and this.hover and displayed == 1)
      name, text = ReadSaved(read)
      assert(name == 'preset' and text == 'note' and calls == 2)
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn scopes_a_captured_method_result_in_an_elseif_arm() -> Result<()> {
  let sample = r#"
    function OnClick()
      local name = this:GetName()
      if name == 'close' then
        Close()
      elseif name == 'choices' then
        local label = this:Lookup('Label')
        local x, y = label:GetRelativePosition()
        local width, height = label:GetSize()
        local root = this:GetRoot()
        local items = {x = x + width, y = y + height}
        for _, choice in ipairs(choices) do
          if choice.enabled then
            table.insert(items, {label = choice.label, action = function()
              Apply(root, choice)
            end})
          end
        end
        ShowMenu(items)
      end
    end
  "#;
  check(
    sample,
    r#"
      local events, menus = {}, {}
      function Apply(root, choice) events[#events + 1] = root.name .. '/' .. choice.label end
      function ShowMenu(items)
        assert(items.x == 19 and items.y == 29 and #items == 2)
        menus[#menus + 1] = items
      end
      function Close() events[#events + 1] = 'close' end
      local function click(name, member)
        this = {name = name, root = {name = member}}
        function this:GetName() return self.name end
        function this:Lookup(name)
          assert(self == this and name == 'Label' and self.name == 'choices')
          return {GetRelativePosition = function() return 3, 5 end, GetSize = function() return 16, 24 end}
        end
        function this:GetRoot()
          assert(self == this and self.name == 'choices')
          return self.root
        end
        choices = {{enabled = true, label = 'first'}, {label = 'locked'}, {enabled = true, label = 'last'}}
        OnClick()
      end
      click('choices', 'Ari')
      click('close', 'Bo')
      click('choices', 'Bo')
      click('ignored', 'other')
      assert(#menus == 2 and #events == 1)
      for menu = #menus, 1, -1 do
        for action = #menus[menu], 1, -1 do menus[menu][action].action() end
      end
      assert(table.concat(events, ',') == 'close,Bo/last,Bo/first,Ari/last,Ari/first')
      return 'checked'
    "#,
    &["elseif ", ":GetRoot()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_locals_used_before_guarded_calls() -> Result<()> {
  let sample = r#"
    function OpenAction(quiet)
      if IsOpen() then return end
      local window = Windows.OpenPanelView('ActionWindow')
      window.startTime = ReadClock()
      if not quiet then PlayCue(AUDIO_SETTINGS.SOUND_CHANNEL, cues.OnShow) end
    end

    function OpenInline(quiet)
      Windows.OpenPanelView('InlineWindow').startTime = ReadClock()
      if not quiet then PlayCue(AUDIO_SETTINGS.SOUND_CHANNEL, cues.OnShow) end
    end

    function OnKey()
      local name = this:GetName()
      local key = FormatInputName(Desktop.GetInputKey())
      if key == 'Enter' then
        if name == 'Min' then
          SetMin(this)
        elseif name == 'Max' then
          SetMax(this)
        end
      end
    end

    function OnInlineKey()
      local name = this:GetName()
      if FormatInputName(Desktop.GetInputKey()) == 'Enter' then
        if name == 'Min' then SetMin(this) end
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(event) trace[#trace + 1] = event end
      local open, now = true, 0
      function IsOpen() return open end
      Windows = {OpenPanelView = function(name)
        record(name)
        return setmetatable({}, {__newindex = function(_, key, value) record(key .. '=' .. value) end})
      end}
      AUDIO_SETTINGS, cues = {SOUND_CHANNEL = 'ui'}, {OnShow = 'open'}
      function PlayCue(channel, action) record(channel .. '/' .. action) end
      function ReadClock() now = now + 7; return now end
      OpenAction(false)
      assert(#trace == 0)
      open = false
      OpenAction(false)
      OpenAction(true)
      OpenInline(false)
      assert(table.concat(trace, ',') ==
        'ActionWindow,startTime=7,ui/open,ActionWindow,startTime=14,InlineWindow,startTime=21,ui/open')

      trace = {}
      local key = 'Escape'
      this = {name = 'Min', GetName = function(self) assert(self == this); return self.name end}
      Desktop = {GetInputKey = function() record('key'); return key, true end}
      function FormatInputName(a, modified) assert(modified == true); return a end
      function SetMin(edit) assert(edit == this and edit.name == 'Min'); record('min') end
      function SetMax(edit) assert(edit == this and edit.name == 'Max'); record('max') end
      OnKey()
      key = 'Enter'
      OnKey()
      OnInlineKey()
      this.name = 'Max'
      OnKey()
      this.name = 'Other'
      OnKey()
      assert(table.concat(trace, ',') == 'key,key,min,key,min,key,max,key')
      return 'checked'
    "#,
    &[
      " = FormatInputName(Desktop.GetInputKey())",
      "Windows.OpenPanelView(\"InlineWindow\").startTime",
    ],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_call_result_assignments_before_arithmetic() -> Result<()> {
  let sample = r#"
    function AfterAssignment(t, update)
      local score = t.count
      if t.active then
        score = update(t)
        score = score + 1
      end
      return score
    end

    function Inline(t, update)
      local score = t.count
      if t.active then
        score = update(t) + 1
      end
      return score
    end

    function AfterMethodAssignment(t, update)
      local score = t.count
      if t.active then
        score = update:Read(t)
        score = 5 - score
      end
      return score
    end
  "#;
  check(
    sample,
    r#"
      local row, trace = {count = 29}, {}
      local function update(value)
        assert(value == row and value.active)
        trace[#trace + 1] = 'call'
        return 14, 'discarded'
      end
      local method = {Read = function(self, value)
        assert(self ~= value and value == row and value.active)
        trace[#trace + 1] = 'method'
        return 7, 'discarded'
      end}
      assert(AfterAssignment(row, update) == 29)
      assert(Inline(row, update) == 29)
      assert(AfterMethodAssignment(row, method) == 29 and #trace == 0)
      row.active = true
      assert(AfterAssignment(row, update) == 15)
      assert(Inline(row, update) == 15)
      assert(AfterMethodAssignment(row, method) == -2)
      assert(table.concat(trace, ',') == 'call,call,method')
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_computed_local_read_by_later_arithmetic() -> Result<()> {
  let sample = r#"
    function ApplyPadding(panel, measure)
      local total = 0
      local top = panel.top
      if panel.visible then
        local content = measure(panel)
        top = top + content + 10
        total = top + 35
      end
      return total
    end

    function InlinePadding(panel, measure)
      local total = 0
      local top = panel.top
      if panel.visible then
        local content = measure(panel)
        total = top + content + 10 + 35
      end
      return total
    end
  "#;
  check(
    sample,
    r#"
      local panel, calls = {top = 23}, 0
      local function measure(value)
        assert(value == panel and panel.visible)
        calls = calls + 1
        return 19
      end
      assert(ApplyPadding(panel, measure) == 0)
      assert(InlinePadding(panel, measure) == 0 and calls == 0)
      panel.visible = true
      assert(ApplyPadding(panel, measure) == 87)
      assert(InlinePadding(panel, measure) == 87 and calls == 2)
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_results_before_arithmetic_reuses_the_slots() -> Result<()> {
  let sample = r#"
    function ScaleDirect(create)
      local row = create()
      row.x, row.y = row:ReadPosition()
      row.w, row.h = row:ReadSize()
      row.x = row.x / GridView.defaultScale
      row.y = row.y / GridView.defaultScale
      row.w = row.w / GridView.defaultScale
      row.h = row.h / GridView.defaultScale
    end

    function ScaleExplicit(create)
      local row = create()
      row.x, row.y = row:ReadPosition()
      local w, h = row:ReadSize()
      row.h = h
      row.w = w
      row.x = row.x / GridView.defaultScale
      row.y = row.y / GridView.defaultScale
      row.w = row.w / GridView.defaultScale
      row.h = row.h / GridView.defaultScale
    end

    function ScaleReassigned(create)
      local row = create()
      row.x, row.y = row:ReadPosition()
      local w, h = row:ReadSize()
      row.h = h
      row.w = w
      w = row.x
      w = w / GridView.defaultScale
      row.x = w
    end
  "#;
  check(
    sample,
    r#"
      for index, scale in ipairs({ScaleDirect, ScaleExplicit, ScaleReassigned}) do
        local entries, row, trace = {}, {}, {}
        local function record(value) trace[#trace + 1] = value end
        function row:ReadPosition()
          assert(self == row)
          record('position')
          return 18, 22, 'discarded'
        end
        function row:ReadSize()
          assert(self == row and entries.x == 18 and entries.y == 22)
          record('size')
          return 30, 34, 'discarded'
        end
        setmetatable(row, {
          __index = function(_, key)
            record('read:' .. key)
            return entries[key]
          end,
          __newindex = function(_, key, value)
            record(key .. '=' .. value)
            entries[key] = value
          end,
        })
        GridView = setmetatable({}, {__index = function(_, key)
          assert(key == 'defaultScale')
          record('scale')
          return 2
        end})
        scale(function() return row end)
        local expected = 'position,y=22,x=18,size,h=34,w=30,read:x,scale,x=9'
        if index ~= 3 then
          expected = expected .. ',read:y,scale,y=11,read:w,scale,w=15,read:h,scale,h=17'
        end
        assert(table.concat(trace, ',') == expected)
      end
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_results_before_return_slots_are_reused() -> Result<()> {
  let sample = r#"
    function Snapshot(read, context)
      local record = {}
      record.id, record.level = read()
      return record, context
    end

    function Explicit(read, context)
      local record = {}
      local id, level = read()
      record.level = level
      record.id = id
      return record, context
    end

    function SnapshotTail(read, emit)
      local record = {}
      record.id, record.level = read()
      return emit(record)
    end

    function ExplicitTail(read, emit)
      local record = {}
      local id, level = read()
      record.level = level
      record.id = id
      return emit(record)
    end

    function ReturnSaved(read)
      local record = {}
      local id, level = read()
      record.level = level
      record.id = id
      return id
    end
  "#;
  check(
    sample,
    r#"
      local context = {}
      local function read() return false, 73, 'discarded' end
      local function emit(record)
        assert(record.id == false and record.level == 73)
        return 91, nil, false
      end
      for _, snapshot in ipairs({Snapshot, Explicit}) do
        local record, owner = snapshot(read, context)
        assert(record.id == false and record.level == 73 and owner == context)
      end
      local function verifyTail(first, middle, last, ...)
        assert(first == 91 and middle == nil and last == false and select('#', ...) == 0)
      end
      verifyTail(SnapshotTail(read, emit))
      verifyTail(ExplicitTail(read, emit))
      local function verifySaved(first, ...)
        assert(first == false and select('#', ...) == 0)
      end
      verifySaved(ReturnSaved(read))
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_field_results_across_lower_register_writes() -> Result<()> {
  let followers = [
    "if active then return notify(row, state) end",
    "if active and state.allowed then return notify(row, state) end",
    r#"if active then
      local function report() return notify(row, state) end
      return report()
    end"#,
  ];
  let mut sample = String::new();
  for (index, follower) in followers.iter().enumerate() {
    sample.push_str(&format!(
      r#"
      function Snapshot{index}(read, state, active, notify)
        local row = {{}}
        row.first, row.second = read()
        active = state.ready
        {follower}
        return row, state
      end
      "#,
    ));
  }
  sample.push_str(
    r#"
    function Saved(read, state, active, notify)
      local row = {}
      local first, second = read()
      row.second = second
      row.first = first
      active = state.ready
      if active then
        local function report() return notify(row, state, first) end
        return report()
      end
      return row, state, first
    end
    "#,
  );
  let exercise = r#"
    local cases = {Snapshot0, Snapshot1, Snapshot2, Saved}
    for index, snapshot in ipairs(cases) do
      for _, ready in ipairs({false, true}) do
        for _, allowed in ipairs({false, true}) do
          local calls = {}
          local state = {ready = ready, allowed = allowed}
          local function read()
            calls[#calls + 1] = 'read'
            return false, 73, 'discarded'
          end
          local function notify(row, context, ...)
            calls[#calls + 1] = 'notify'
            assert(context == state and row.first == false and row.second == 73)
            assert(select('#', ...) == (index == #cases and 1 or 0))
            return row, context, ...
          end
          local row, context, saved = snapshot(read, state, not ready, notify)
          assert(context == state and row.first == false and row.second == 73)
          if index == #cases then assert(saved == false) else assert(saved == nil) end
          local notified = ready and (index ~= 2 or allowed)
          assert(table.concat(calls, ',') == (notified and 'read,notify' or 'read'))
        end
      end
    end
    return 'checked'
    "#;
  check_solved_roundtrip(&sample, exercise)
}

#[test]
fn recovers_assignment_windows_with_saved_keys_and_direct_results() -> Result<()> {
  let sample = r#"
    function Indexed(make, read, input, notify, active, ...)
      local out = make()
      local key, slot = 1, 4
      out[key], key = read(input)
      slot = input.replacement
      if not active then return out, slot end
      return notify(out, slot, key)
    end

    function Direct(make, read, input, notify, active, ...)
      local out = make()
      local key, slot = 1, 4
      out.first, slot = input.first, input.preferred or input.fallback
      slot = input.replacement
      if active and key then notify(out, slot, key) end
      return out, slot, key
    end
  "#;
  check_solved_roundtrip(
    sample,
    r#"
      for _, active in ipairs({false, true}) do
        for _, preferred in ipairs({false, 8}) do
          local trace = {}
          local function record(event) trace[#trace + 1] = event end
          local function make()
            return setmetatable({}, {__newindex = function(out, key, value)
              record('store ' .. key .. '=' .. value)
              rawset(out, key, value)
            end})
          end
          local values = {first = 17, preferred = preferred, fallback = 9, replacement = 6}
          local input = setmetatable({}, {__index = function(_, key)
            record(key)
            return values[key]
          end})
          local function read(value)
            assert(value == input)
            record('read')
            return 17, 2, 'unused'
          end
          local function notify(out, slot, key)
            record('notify')
            return out, slot, key
          end
          local indexed, slot, key = Indexed(make, read, input, notify, active)
          assert(indexed[1] == 17 and indexed[2] == nil and slot == 6)
          assert(key == (active and 2 or nil))
          local notification = active and ',notify' or ''
          assert(table.concat(trace, ',') == 'read,store 1=17,replacement' .. notification)
          trace = {}
          local direct, slot, key = Direct(make, read, input, notify, active)
          assert(direct.first == 17 and slot == 6 and key == 1)
          local fallback = preferred and '' or ',fallback'
          assert(table.concat(trace, ',') ==
            'first,preferred' .. fallback .. ',store first=17,replacement' .. notification)
        end
      end
      return 'checked'
    "#,
  )
}

#[test]
fn recovers_parallel_assignments_from_copied_call_results() -> Result<()> {
  let sample = r#"
    local last
    function Choose()
      local kind, id = Current()
      if kind == "member" then
        kind, id = Target()
      end
      local active
      if kind == "unit" then active = id end
      if active ~= last then
        last = active
        Report(active)
      end
    end
  "#;
  check(
    sample,
    r#"
      local current, target, calls = "unit", "unit", 0
      local reports = {}
      function Current() return current, 37 end
      function Target() calls = calls + 1; return target, 59 end
      function Report(value) reports[#reports + 1] = tostring(value) end
      Choose()
      Choose()
      assert(calls == 0 and #reports == 1)
      current = "member"
      Choose()
      target = "none"
      Choose()
      assert(calls == 2 and table.concat(reports, ",") == "37,59,nil")
      return table.concat(reports, ",")
    "#,
    &[" = Target()", " == \"member\" then"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_assignments_before_lower_register_guards() -> Result<()> {
  let sample = r#"
    function Capture(state, query, callback)
      local first, second
      first, second, state[1], state[2], state[3] = Fetch(state.subject, query, state.position)
      if first then
        state.previous, state.position = state.position, 1 + second
        if callback then callback(Expand(state)) end
        return state
      end
    end

    function Inspect(state, query)
      local first, second = state.first, state.second
      local success, last
      success, last, state.second, state.first = Fetch(first, query, second)
      if success then
        Apply(state)
        return last
      end
    end
  "#;
  let exercise = r#"
    local events = {}
    function Fetch(subject, query, position)
      events[#events + 1] = subject .. ":" .. position
      return query, position + 1, false, nil, 91
    end
    function Expand(state) return state.position, state.previous end
    function Apply(state) assert(state.first == nil and state.second == false) end
    local function state()
      return setmetatable({subject = "position", position = 4}, {
        __newindex = function(target, key, value)
          events[#events + 1] = tostring(key)
          rawset(target, key, value)
        end,
      })
    end
    local current = state()
    local called = false
    assert(Capture(current, true, function(new, old)
      assert(new == 6 and old == 4)
      called = true
    end) == current)
    assert(called and current[1] == false and current[2] == nil and current[3] == 91)
    assert(Capture(state(), false) == nil)
    assert(Inspect({first = "inspect", second = 7}, true) == 8)
    assert(table.concat(events, ",") == "position:4,3,2,1,previous,position:4,3,2,1,inspect:7")
    return table.concat(events, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_a_short_circuit_call_with_a_short_circuit_argument() -> Result<()> {
  let sample = r#"
    local first, second, third
    function Reset(a, b, c)
      first, second, third = a, b, c
    end
    function Update(value)
      first = (first or second or third) and Decide(first or second or third) or Convert(value)
      return first
    end
  "#;
  let exercise = r#"
    local events = {}
    function Decide(value)
      events[#events + 1] = "decide:" .. value
      if value == "second" then return false end
      return value .. "!"
    end
    function Convert(value)
      events[#events + 1] = "convert:" .. value
      return value
    end
    Reset("first", "second", "third")
    assert(Update("unused") == "first!")
    Reset(false, "second", "third")
    assert(Update("fallback") == "fallback")
    Reset(nil, nil, "third")
    assert(Update("unused") == "third!")
    Reset(nil, false, nil)
    assert(Update("empty") == "empty")
    assert(table.concat(events, ",") == "decide:first,decide:second,convert:fallback,decide:third,convert:empty")
    return table.concat(events, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_closure_inside_the_guarded_argument_of_a_method() -> Result<()> {
  let sample = r#"
    function Emit(receiver, text)
      return receiver:write(Ready(text) and Adjust(text, function(part)
        return receiver.prefix .. part
      end) or text)
    end
  "#;
  let exercise = r#"
    local events = {}
    local receiver = setmetatable({prefix = "first:"}, {
      __index = function(target, key)
        assert(key == "write")
        events[#events + 1] = "lookup"
        return function(self, value)
          assert(self == target)
          return value
        end
      end,
    })
    function Ready(text)
      events[#events + 1] = "ready:" .. text
      return text ~= "skip"
    end
    function Adjust(text, callback)
      events[#events + 1] = "adjust:" .. text
      if text == "fallback" then return false end
      return callback(text .. "!")
    end
    assert(Emit(receiver, "value") == "first:value!")
    receiver.prefix = "second:"
    assert(Emit(receiver, "new") == "second:new!")
    assert(Emit(receiver, "skip") == "skip")
    assert(Emit(receiver, "fallback") == "fallback")
    assert(table.concat(events, ",") ==
      "lookup,ready:value,adjust:value,lookup,ready:new,adjust:new,lookup,ready:skip,lookup,ready:fallback,adjust:fallback")
    return table.concat(events, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_the_tested_binding_for_short_circuit_stores() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function record(value) trace[#trace + 1] = tostring(value) end
    local function exercise(input)
      local function probe()
        record("probe")
        return input
      end
      local function fallback()
        record("fallback")
        return "alternate", "extra"
      end
      local receiver = setmetatable({ Probe = probe }, { __index = probe })
      Write(probe, receiver, fallback)
      local saved = Read()
      if type(saved) == "table" then
        record(saved[1])
      else
        record(saved)
      end
      record(Published)
    end
    exercise(false)
    exercise(nil)
    exercise("selected")
    return table.concat(trace, ",")
  "#;
  for producer in ["probe()", "receiver:Probe()", "receiver.ready"] {
    for operator in ["and", "or"] {
      let value = format!("tested {operator} fallback()");
      for store in [
        format!("Published = {value}"),
        format!("saved = {value}"),
        format!("saved = {{ {value} }}"),
      ] {
        let sample = format!(
          "local saved = 'old'
           function Write(probe, receiver, fallback)
             local tested = {producer}
             {store}
           end
           function Read() return saved end"
        );
        check_executable_roundtrip(&sample)?;
        check(&sample, exercise, &[])?;
      }
    }
  }
  Ok(())
}

#[test]
fn keeps_a_short_circuit_operand_in_a_parallel_upvalue_assignment() -> Result<()> {
  let sample = r#"
    local left, right = 0, 0
    local function number(value)
      return Number(value)
    end
    function Assign(first, second)
      left, right = number(first), number(second or 12)
    end
    function Read()
      return left, right
    end
  "#;
  let exercise = r#"
    local events = {}
    function Number(value)
      events[#events + 1] = tostring(value)
      return tonumber(value)
    end
    Assign("5", nil)
    local a, b = Read()
    assert(a == 5 and b == 12)
    Assign("9", "8")
    a, b = Read()
    assert(a == 9 and b == 8)
    assert(table.concat(events, ",") == "5,12,9,8")
    return table.concat(events, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_multi_result_initializers_around_returned_closures() -> Result<()> {
  let sample = r#"
    function OpenAny(mode)
      local succeeded, primary = Try(Open, "primary", mode)
      if succeeded and primary.read and primary.options.clock then
        local clock = primary.options.clock.id
        local function adjust(value)
          return value * 2
        end
        return "primary", adjust(primary.read(clock)), function()
          return adjust(primary.read(clock))
        end
      end
      local found, alternate = Try(Open, "alternate", mode)
      if found and alternate.read then
        return "alternate", 1, function()
          return alternate.read()
        end
      end
      if succeeded and primary.reset then
        local function adjust(value)
          return value + 3
        end
        return "reset", 2, function()
          return adjust(primary.reset())
        end
      end
      if found and alternate.reset then
        return "reset_alternate", 3, alternate.reset
      end
      local available, last = Try(Open, "last", mode)
      if available then
        return "last", 4, last.read
      end
    end
  "#;
  let exercise = r#"
    local events = {}
    function Try(callback, name, mode)
      events[#events + 1] = name
      return pcall(callback, name, mode)
    end
    function Open(name, mode)
      if name == "primary" and mode == "primary" then
        return {read = function(clock) return clock + 5 end, options = {clock = {id = 7}}}
      elseif name == "alternate" and mode == "alternate" then
        return {read = function() return 31 end}
      elseif name == "primary" and mode == "reset" then
        return {reset = function() return 34 end}
      elseif name == "alternate" and mode == "reset_alternate" then
        return {reset = function() return 43 end}
      elseif name == "last" and mode == "last" then
        return {read = function() return 51 end}
      end
      error("unavailable")
    end
    for _, case in ipairs({
      {"primary", 24, 24, "primary"},
      {"alternate", 1, 31, "primary,alternate"},
      {"reset", 2, 37, "primary,alternate"},
      {"reset_alternate", 3, 43, "primary,alternate"},
      {"last", 4, 51, "primary,alternate,last"},
    }) do
      events = {}
      local name, value, callback = OpenAny(case[1])
      assert(name == case[1] and value == case[2] and callback() == case[3])
      assert(table.concat(events, ",") == case[4])
    end
    assert(OpenAny("none") == nil)
    return "checked"
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_parallel_assignments_to_upvalues_and_globals_in_store_order() -> Result<()> {
  let sample = r#"
    local cached = 7
    function Update()
      cached, Left, Right = Fetch()
      return cached
    end
    function UpdateRepeatedGlobals()
      Slot, Slot, cached = Fetch()
      return cached
    end
    function UpdateRepeatedUpvalues()
      cached, cached, Third = Fetch()
      return cached
    end
    function Read()
      return cached
    end
  "#;
  check(
    sample,
    r#"
      local events = {}
      local function bind(callback, first, second, third)
        setfenv(callback, setmetatable({
          Fetch = function()
            events[#events + 1] = "fetch"
            return first, second, third
          end,
        }, {
          __newindex = function(_, key, value)
            events[#events + 1] = key .. ":" .. Read() .. ":" .. value
          end,
        }))
      end
      bind(Update, 41, 44, 43)
      bind(UpdateRepeatedGlobals, 51, 54, 53)
      bind(UpdateRepeatedUpvalues, 61, 64, 63)
      assert(Update() == 41 and Read() == 41)
      assert(UpdateRepeatedGlobals() == 53 and Read() == 53)
      assert(UpdateRepeatedUpvalues() == 61 and Read() == 61)
      local result = table.concat(events, ",")
      assert(result == "fetch,Right:7:43,Left:7:44,fetch,Slot:53:54,Slot:53:51,fetch,Third:53:63")
      return result
    "#,
    &[", Left, Right = Fetch()", "Slot, Slot, "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_the_old_upvalue_in_a_parallel_assignment() -> Result<()> {
  let sample = r#"
    function Pair(iter)
      local current, previous = iter(), nil
      return function()
        current, previous = iter(), current
        if current == nil then return nil end
        return current, previous
      end
    end
  "#;
  let exercise = r#"
    local values = {10, false, 30}
    local position = 0
    local advance = Pair(function()
      position = position + 1
      return values[position]
    end)
    local current, previous = advance()
    assert(current == false and previous == 10)
    current, previous = advance()
    assert(current == 30 and previous == false)
    assert(select('#', advance()) == 1)
    assert(position == 4)
    return tostring(position)
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_the_first_upvalue_references_across_parallel_stores() -> Result<()> {
  let sample = r#"
    local left, right, upper, lower, scale, result = false, false, false, false, 4, nil

    function Copy(a, source)
      left, right = a, source.value
    end

    function Reset()
      left, right = nil
      upper, lower = 1, 2
      local done = Report()
      return done
    end

    function Adjust(value)
      local computed = Record(value / scale) + 1
      result = computed
    end

    function Values()
      return left, right, upper, lower, result
    end
  "#;
  let exercise = r#"
    local events = {}
    local function record(value) events[#events + 1] = value end
    function Report()
      local left, right, upper, lower = Values()
      assert(left == nil and right == nil and upper == 1 and lower == 2)
      record("reset")
      return "done"
    end
    function Record(value)
      local left, right, _, _, previous = Values()
      assert(left == nil and right == nil and previous == nil and value == 3)
      record("computed")
      return 17, "unused"
    end
    Copy(42, setmetatable({}, {__index = function(_, key)
      assert(key == "value")
      local left, right = Values()
      assert(left == false and right == false)
      record("lookup")
      return 24
    end}))
    local left, right = Values()
    assert(left == 42 and right == 24)
    assert(Reset() == "done")
    Adjust(12)
    assert(select(5, Values()) == 18)
    local trace = table.concat(events, ",")
    assert(trace == "lookup,reset,computed")
    return trace
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_concatenated_value_before_its_first_field_store() -> Result<()> {
  let sample = r#"
    function Render(row)
      local label = Title("heading") .. Detail("unit")
      row.tooltip = label
    end
  "#;
  let exercise = r#"
    local events = {}
    local function record(event) events[#events + 1] = event end
    function Title(name)
      record(name)
      return setmetatable({}, {__concat = function(_, suffix)
        record("concat")
        return "active " .. suffix
      end})
    end
    function Detail(name) record(name); return "in stock" end
    Render(setmetatable({}, {__newindex = function(_, key, value)
      record(key .. "=" .. value)
    end}))
    local trace = table.concat(events, ",")
    assert(trace == "heading,unit,concat,tooltip=active in stock")
    return trace
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_staged_concatenation_with_open_call_arguments() -> Result<()> {
  let sample = r#"
    function Render(row, suffix, count, decorate)
      local text = decorate(Format(Collect(count))) .. suffix
      row.tooltip = text
    end
  "#;
  let exercise = r#"
    local events = {}
    local function record(event) events[#events + 1] = event end
    function Collect(count)
      record("collect" .. count)
      if count == 1 then return nil end
      if count == 3 then return 7, nil, false end
    end
    function Format(...)
      local count = select('#', ...)
      assert(count ~= 1 or (...) == nil)
      if count == 3 then
        local first, middle, last = ...
        assert(first == 7 and middle == nil and last == false)
      end
      record("format" .. count)
      return "[" .. count .. "]", "extra"
    end
    local function decorate(text, extra, ...)
      assert(extra == "extra" and select('#', ...) == 0)
      record("decorate")
      return "<" .. text .. ">", "discarded"
    end
    local row = setmetatable({}, {__newindex = function(_, key, value)
      record(key .. "=" .. value)
    end})
    Render(row, "!", 0, decorate)
    Render(row, "?", 1, decorate)
    Render(row, ".", 3, decorate)
    local trace = table.concat(events, ",")
    assert(trace == "collect0,format0,decorate,tooltip=<[0]>!,collect1,format1,decorate,tooltip=<[1]>?,collect3,format3,decorate,tooltip=<[3]>.")
    return trace
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_staged_concatenation_with_open_varargs() -> Result<()> {
  let sample = r#"
    function RenderValues(row, suffix, ...)
      local text = Format(...) .. suffix
      row.tooltip = text
    end
  "#;
  let exercise = r#"
    local row = {}
    function Format(...)
      local first, middle, last = ...
      return table.concat({select('#', ...), tostring(first), tostring(middle), tostring(last)}, "-")
    end
    RenderValues(row, "!")
    assert(row.tooltip == "0-nil-nil-nil!")
    RenderValues(row, "?", false, nil, 7)
    assert(row.tooltip == "3-false-nil-7?")
    return row.tooltip
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn groups_guard_terms_after_a_call_with_a_boolean_argument() -> Result<()> {
  let sample = r#"
    function Apply(count, item, accept, dispatch)
      if count == 2 and accept(item[1] == "number") or count == 3 or count >= 4 then
        dispatch(count)
      end
    end

    function ApplySeparate(count, item, accept, dispatch)
      if count == 2 then
        if accept(item[1] == "number") then dispatch(count) end
      elseif count == 3 or count >= 4 then
        dispatch(count)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(message) trace[#trace + 1] = message end
    local value, accepted
    local item = setmetatable({}, {__index = function(_, key)
      assert(key == 1)
      note("read")
      return value
    end})
    local function accept(isNumber)
      assert(isNumber == (value == "number"))
      note(tostring(isNumber))
      return accepted
    end
    local function dispatch(count) note("dispatch=" .. count) end
    for _, apply in ipairs({Apply, ApplySeparate}) do
      for count = 1, 5 do
        value, accepted = "name", false
        apply(count, item, accept, dispatch)
        value, accepted = "number", "yes"
        apply(count, item, accept, dispatch)
      end
    end
    return table.concat(trace, ",")
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn mixed_assignments_read_the_table_before_the_call() -> Result<()> {
  let sample = r#"
    local selected = 7
    function Select()
      Selection.main, selected, DefaultSelection = Query()
      return selected
    end
    function Read()
      return selected
    end
  "#;
  check(
    sample,
    r#"
      local events = {}
      local first = setmetatable({}, {
        __newindex = function(table, key, value)
          assert(key == "main")
          events[#events + 1] = "field:" .. Read() .. ":" .. value
          rawset(table, key, value)
        end,
      })
      local replacement = {}
      local receiver = first
      setfenv(Select, setmetatable({
        Query = function()
          events[#events + 1] = "query"
          receiver = replacement
          return 33, 41, 44
        end,
      }, {
        __index = function(_, key)
          assert(key == "Selection")
          events[#events + 1] = "lookup:" .. key
          return receiver
        end,
        __newindex = function(_, key, value)
          assert(key == "DefaultSelection")
          events[#events + 1] = "default:" .. Read() .. ":" .. value
        end,
      }))
      assert(Select() == 41 and Read() == 41)
      assert(first.main == 33 and replacement.main == nil)
      local result = table.concat(events, ",")
      assert(result == "lookup:Selection,query,default:7:44,field:41:33")
      return result
    "#,
    &["Selection.main, ", ", DefaultSelection = Query()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_multiple_result_initializers_inside_the_while_body() -> Result<()> {
  let sample = r#"
    function Collect()
      local active = {}
      while Continue() do
        local key = ReadKey()
        local kind, id, extra = ReadResult(key)
        if kind == OPTION then active[id] = true end
      end
      return active
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      OPTION = 1
      function Continue() calls = calls + 1; return calls < 4 end
      function ReadKey() return calls + 10 end
      function ReadResult(key) return key % 2, key * 2, 99 end
      local active = Collect()
      assert(calls == 4 and active[22] and not active[24] and active[26])
      return tostring(calls)
    "#,
    &["while Continue() do", " = ReadResult("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_while_body_locals_after_the_loop_condition_setup() -> Result<()> {
  let sample = r#"
    function Refresh(data)
      local index = 1
      while true do
        local button = Lookup(index)
        if not button then break end
        local info = data[index] or {}
        local label = Find(button, index)
        local title = info.title or ""
        Record(label, title)
        index = index + 1
      end
    end
  "#;
  check(
    sample,
    r#"
      local seen, records = 0, {}
      function Lookup(index)
        seen = seen + 1
        if index <= 2 then return {index = index} end
      end
      function Find(button, index) assert(button.index == index); return "row" .. index end
      function Record(label, title) records[#records + 1] = label .. ":" .. title end
      Refresh({{title = "news"}})
      assert(seen == 3 and table.concat(records, ",") == "row1:news,row2:")
      return table.concat(records, ",")
    "#,
    &[" = Lookup(", " = Find("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn copied_call_results_keep_their_pre_loop_local_slots() -> Result<()> {
  let sample = r#"
    local mapped
    function Refresh(entries)
      mapped = {}
      local current, first, second, third
      for key, entry in pairs(entries) do
        current = ReadKey(key)
        first, second, third = ReadProgress(key, entry, current)
        mapped[RouteKey(key, entry, current)] = {first, second, third}
      end
    end
    function ReadMapped() return mapped end
  "#;
  check(
    sample,
    r#"
      function ReadKey(key) return key * 2 end
      function ReadProgress(key, entry, current) return entry, current, key end
      function RouteKey(key, entry, current) return current + entry end
      Refresh({[5] = 11, [8] = 19})
      local mapped = ReadMapped()
      assert(table.concat(mapped[21], ",") == "11,10,5")
      return table.concat(mapped[35], ",")
    "#,
    &[" in pairs(", " = ReadProgress("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn copied_varargs_keep_their_pre_loop_local_slots() -> Result<()> {
  let sample = r#"
    function Refresh(values, ...)
      local mapped = {}
      local first, second, third
      for key, entry in pairs(values) do
        local row = ReadKey(key, entry)
        first, second, third = ...
        mapped[row] = {first, second, third}
      end
      return mapped
    end
  "#;
  check(
    sample,
    r#"
      function ReadKey(key, entry) return key + entry end
      local mapped = Refresh({[7] = 2, [3] = 9}, 8, nil, 5)
      assert(mapped[9][1] == 8 and mapped[9][2] == nil and mapped[9][3] == 5)
      assert(mapped[12][1] == 8 and mapped[12][2] == nil and mapped[12][3] == 5)
      return tostring(mapped[12][3])
    "#,
    &[" in pairs(", " = ..."],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_scalar_update_below_the_preceding_call_base() -> Result<()> {
  let sample = r#"
    function Update(index)
      local mode = 1
      local record = Read(index)
      if record then
        Rebuild(record)
        mode = 2
      end
      Emit(index)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      function Read(index)
        trace[#trace + 1] = 'read-' .. index
        if index == 2 then return 'record' end
      end
      function Rebuild(record) trace[#trace + 1] = 'rebuild-' .. record end
      function Emit(index) trace[#trace + 1] = 'emit-' .. index end
      Update(1)
      Update(2)
      local outcome = table.concat(trace, ',')
      assert(outcome == 'read-1,emit-1,read-2,rebuild-record,emit-2')
      return outcome
    "#,
    &[" = 2\n"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_local_selected_by_a_returned_logical_expression() -> Result<()> {
  let sample = r#"
    function Complete(key)
      local ready = GetState(key)
      return ready and true
    end

    function Select(key)
      local selected = GetState(key)
      return selected or Default(key)
    end
  "#;
  check(
    sample,
    r#"
      local selected = {}
      function GetState(key)
        if key == "selected" then return selected, "ignored" end
        if key == "disabled" then return false end
      end
      local calls = 0
      function Default(key)
        calls = calls + 1
        return key, "ignored"
      end
      assert(Complete("selected") == true)
      assert(Complete("disabled") == false)
      assert(Complete("missing") == nil)
      assert(Select("selected") == selected and calls == 0)
      local found, extra = Select("disabled")
      assert(found == "disabled" and extra == nil and calls == 1)
      assert(Select("missing") == "missing" and calls == 2)
      return "ok"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_later_nil_declaration_out_of_an_earlier_branch() -> Result<()> {
  let sample = r#"
    function Visit(actor, key)
      if actor then
        local pos = actor.column
        Write(pos)
      end
      if key then Tick() end
      local destination
      if Pick(key) then
        destination = GetA()
      else
        destination = GetB()
      end
      if destination then Report(destination) end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = tostring(value) end
      Write, Report = record, record
      function Tick() record("tick") end
      function Pick(key) record(key or "no-key"); return key == "Ari" end
      function GetA() return 12 end
      function GetB() return 7 end
      local actor = setmetatable({}, {__index = function(_, key) record(key); return 3 end})
      Visit(actor, "Ari")
      Visit(nil, nil)
      local result = table.concat(trace, ",")
      assert(result == "column,3,tick,Ari,12,no-key,7")
      return result
    "#,
    &["then\n    local "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_nil_and_closure_declarations_across_slot_reuse() -> Result<()> {
  let sample = r#"
    function Entry(owner, key)
      if owner then
        local mode = owner.prepare(key)
        local chosen, fallback
        owner.note("one")
        owner.note("two")
        local check = owner.read()
        if mode == 1 then chosen = owner.first(check) else chosen = owner.second(check) end
        if not chosen then return end
        if fallback then owner.note("unexpected") end
        return chosen
      end
    end

    function Staged(opt)
      local member = Current()
      if not opt then
        if member then
          local list = member.read() or {}
          local snapshot = {}
          for _, entry in pairs(list) do
            if entry.id ~= 0 then table.insert(snapshot, entry) end
          end
          return snapshot
        else
          return {}
        end
      end
      if not opt.items then
        local list
        if member then list = member.read() or {} else list = {} end
        local filtered = {}
        for _, entry in pairs(list) do
          if entry.id ~= 0 then table.insert(filtered, entry) end
        end
        local function property(entry) return entry.id end
        table.sort(filtered, function(a, b) return property(a) < property(b) end)
        opt.items = filtered
      end
      return opt.items
    end
  "#;
  let earlier_capture = r#"
    function CaptureBeforeAssignment()
      local get, set
      do
        local value
        get = function() return value end
        local initial = get()
        Record(initial)
        set = function(next) value = next end
        value = function() return 42 end
      end
      return get, set
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = tostring(value) end
    Record = note
    local member = { read = function()
      note("member.read")
      return {{ id = 4 }, { id = 0 }, { id = 2 }}
    end }
    local current = member
    function Current() note("current"); return current end
    local methods = {
      prepare = function(key) note("prepare " .. key); return key end,
      note = note,
      read = function() note("read"); return 80 end,
      first = function(x) note("first"); return x end,
      second = function(_) note("second"); return nil end,
    }
    local owner = setmetatable({}, { __index = function(_, key)
      note("lookup " .. key)
      return methods[key]
    end })
    assert(Entry(nil, 1) == nil and Entry(owner, 1) == 80 and Entry(owner, 2) == nil)
    local first = Staged(nil)
    assert(first[1].id == 4 and first[2].id == 2 and first[3] == nil)
    local out = {}
    local sorted = Staged(out)
    assert(sorted[1].id == 2 and sorted[2].id == 4 and sorted[3] == nil)
    assert(Staged(out) == sorted)
    current = nil
    assert(#Staged(nil) == 0 and #Staged({}) == 0)
    local get, set = CaptureBeforeAssignment()
    assert(get()() == 42)
    set(false)
    assert(get() == false)
    return table.concat(trace, ",")
  "#;
  check(&format!("{sample}{earlier_capture}"), exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn releases_nested_nil_declarations_before_a_cleanup_branch() -> Result<()> {
  let sample = r#"
    function Reuse(active, entry, cleanup)
      if active then
        if entry then
          local unused = entry.kind
        end
        local actor, kind
        if Select() then
          actor = LoadMember()
          kind = "member"
        else
          actor = LoadAlternate()
          kind = "alternate"
        end
        if actor then Publish(actor, kind) end
      end
      if cleanup then
        local first = Remove(1)
        if first then Record(first) end
        local second = Remove(2)
        if second then Record(second) end
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, selectMember = {}, true
      function Record(value) trace[#trace + 1] = tostring(value) end
      function Select() return selectMember end
      function LoadMember() return 'Ari' end
      function LoadAlternate() return 'Bo' end
      function Publish(actor, kind) Record(actor .. '-' .. kind) end
      function Remove(index) Record(index); if index == 2 then return 'removed' end end
      local entry = setmetatable({}, {__index = function(_, key) Record(key) end})
      Reuse(false, entry, true)
      Reuse(true, entry, false)
      selectMember = false
      Reuse(true, nil, true)
      local outcome = table.concat(trace, ',')
      assert(outcome == '1,2,removed,kind,Ari-member,Bo-alternate,1,2,removed')
      return outcome
    "#,
    &["then\n      local ", "then\n    local "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_short_circuit_nil_operand_inside_its_branch() -> Result<()> {
  let sample = r#"
    function Resolve(canRead, key)
      if canRead then
        local id = KeyFor(key)
        local entry = Registry and Registry[id] or nil
        Consume(entry)
      else
        Emit(key)
      end
      Record(key)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      function KeyFor(key) trace[#trace + 1] = key; return key * 2 end
      function Consume(entry) trace[#trace + 1] = tostring(entry) end
      function Emit(key) trace[#trace + 1] = 'skip-' .. key end
      function Record(key) trace[#trace + 1] = 'end-' .. key end
      Resolve(false, 2)
      Resolve(true, 3)
      Registry = {[6] = 'value', [8] = false}
      Resolve(true, 3)
      Resolve(true, 4)
      assert(table.concat(trace, ',') == 'skip-2,end-2,3,nil,end-3,3,value,end-3,4,nil,end-4')
      return table.concat(trace, ',')
    "#,
    &["then\n    local ", " or nil"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn reuses_a_parallel_nil_operand_in_the_following_branch() -> Result<()> {
  let sample = r#"
    function Update(root, key, choose)
      local item = root.current
      local row = root.record
      if choose then
        if item then
          Stop(item)
        end
        item, row = nil, root.rows[key]
      end
      if not item then
        local record = {}
        record.state = row
        Publish(record)
      end
      return item, row
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = tostring(value) end
      local root = {current = 'active', record = 'previous'}
      root.rows = setmetatable({}, {__index = function(_, key)
        record(key)
        return 'selected'
      end})
      function Stop(item) record(item) end
      function Publish(row) record(row.state) end
      local item, row = Update(root, 'row', false)
      assert(item == 'active' and row == 'previous' and #trace == 0)
      item, row = Update(root, 'row', true)
      assert(item == nil and row == 'selected')
      assert(table.concat(trace, ',') == 'active,row,selected')
      return table.concat(trace, ',')
    "#,
    &[" = nil, ", "then\n    local "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn nil_store_temporaries_do_not_hoist_branch_local_initializers() -> Result<()> {
  let handle = r#"
    function Handle(actor)
      local root = actor:GetRoot()
      if Watch(root:GetName(), actor:GetName()) then
        local first = First
        local second = Second
        current = Format(actor, first, second)
        Publish(current)
      end
      if Forward then Forward() end
      current = nil
    end
    function ReadCurrent() return current end
  "#;
  let exercise = r#"
    local actor = {
      GetName = function() return "actor" end,
      GetRoot = function() return {GetName = function() return "root" end} end,
    }
    local watch, updates, forwarded = false, 0, 0
    First, Second = 5, 17
    function Watch(root, name) assert(root == "root" and name == "actor"); return watch end
    function Format(owner, first, second) assert(owner == actor); return first .. ":" .. second end
    function Publish(value)
      assert(value == "5:17" and ReadCurrent() == value)
      updates = updates + 1
    end
    function Forward() forwarded = forwarded + 1 end
    Handle(actor)
    watch = true
    Handle(actor)
    assert(ReadCurrent() == nil and updates == 1 and forwarded == 2)
    return tostring(updates)
  "#;
  for declaration in ["", "local current\n"] {
    let sample = format!("{declaration}{handle}");
    check(&sample, exercise, &["then\n    local ", " = First"])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn keeps_a_nil_declaration_inside_the_guard_that_owns_its_slots() -> Result<()> {
  let sample = r#"
    function Handle(actor)
      if not actor then return end
      if actor.IsReady() then
        actor.Begin()
        local item, status
        local resultValue = actor.GetResultValue()
        if resultValue then item = resultValue.amount end
        local step = actor.GetStep()
        if step then status = step.number end
        if item then actor.Finish(item, status) end
      end
    end
  "#;
  check(
    sample,
    r#"
      local started, result = 0, ""
      Handle(nil)
      Handle({IsReady = function() return false end})
      Handle({
        IsReady = function() return true end,
        Begin = function() started = started + 1 end,
        GetResultValue = function() return {amount = 7} end,
        GetStep = function() return {number = 3} end,
        Finish = function(item, status) result = item .. ":" .. status end,
      })
      assert(started == 1 and result == "7:3")
      return result
    "#,
    &[".IsReady() then", ".Begin()\n    local "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_unread_flag_updates_before_allocating_later_locals() -> Result<()> {
  let sample = r#"
    function Paint(view, data, key)
      local label = view.label
      local flagged = false
      local other = data.current()
      local color = {1, 1, 1}
      if other and view.level > 0 and view.level > other.level then
        label = label .. Format(view.level)
        flagged = true
        color = {2, 2, 2}
      else
        flagged = false
        local alternate = data[key]
        if alternate then
          label = label .. Format(alternate.level)
          color = {3, 4, 5}
        end
      end
      Draw(label, color, other)
    end

    function Show(view, record)
      local active = false
      if view.ready then
        Process(record)
        if view.enabled then Update(record) end
        active = true
      end
      local caption
      if view.title then
        caption = Describe(view.title)
      end
      Record(caption)
    end
  "#;
  let exercise = r#"
    local trace = {}
    function Format(level) return ":" .. level end
    function Draw(label, color, other)
      trace[#trace + 1] = label .. ":" .. table.concat(color, ',') .. ":" .. tostring(other.level)
    end
    function Process(value) trace[#trace + 1] = "process:" .. value end
    function Update(value) trace[#trace + 1] = "update:" .. value end
    function Describe(value) return "description:" .. value end
    function Record(value) trace[#trace + 1] = tostring(value) end
    local data = {current = function() return {level = 2} end, alt = {level = 5}}
    Paint({label = "first", level = 3}, data, "alt")
    Paint({label = "second", level = 0}, data, "alt")
    Paint({label = "third", level = 0}, data, "missing")
    Show({ready = true, enabled = true, title = "title"}, "item")
    Show({ready = false}, "other")
    return table.concat(trace, '/')
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn preserves_an_explicit_empty_else_without_adding_one_to_other_branches() -> Result<()> {
  let sample = r#"
    function Explicit(actor, matched)
      if not actor then return end
      actor.Clear()
      if matched == true and actor.Check() == 1 then
      else
      end
    end

    function Implicit(actor, matched)
      if not actor then return end
      actor.Clear()
      if matched == true and actor.Check() == 1 then
      end
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      local actor = {
        Clear = function() calls[#calls + 1] = "clear" end,
        Check = function() calls[#calls + 1] = "check"; return 1 end,
      }
      Explicit(nil, true)
      Explicit(actor, false)
      Explicit(actor, true)
      Implicit(nil, false)
      Implicit(actor, true)
      return table.concat(calls, ",")
    "#,
    &["else", ".Check()"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), rebuilt.main.children.len());
  for (before, after) in original.main.children.iter().zip(&rebuilt.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn preserves_jumps_from_empty_constant_else_if_arms() -> Result<()> {
  let exercise = r#"
    local trace, flag = {}, true
    function Check() trace[#trace + 1] = "check"; return flag end
    function Act() trace[#trace + 1] = "act" end
    function Continue() trace[#trace + 1] = "continue" end
    Run(true)
    Run(false)
    flag = false
    Run(nil)
    return table.concat(trace, ',')
  "#;
  for count in 0..=2 {
    let empty_arms = "  elseif true then\n".repeat(count);
    let sample = format!(
      "function Run(ready)
         if (ready or Check()) and ready then
           Act()
       {empty_arms}  else
         end
         Continue()
       end"
    );
    check_executable_roundtrip(&sample)?;
    check(&sample, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn preserves_call_result_assignments_to_existing_locals() -> Result<()> {
  let sample = r#"
    function Follow(flag, selectedId, sourceId)
      local source = GetObject(sourceId)
      if not source then return end
      local selected
      if flag then selected = GetObject(selectedId) end
      local target = GetObject(sourceId)
      return target
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      function GetObject(id)
        calls[#calls + 1] = id
        if id ~= "absent" then return id end
      end
      assert(select('#', Follow(true, "chosen", "absent")) == 0)
      assert(Follow(true, "chosen", "source") == "source")
      assert(Follow(false, "unused", "source") == "source")
      return table.concat(calls, ",")
    "#,
    &[" = GetObject(", "if "],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  let (before, after) = (&original.main.children[0], &rebuilt.main.children[0]);
  assert_eq!(before.signature, after.signature, "{source}");
  assert_eq!(before.code, after.code, "{source}");
  assert!(before.constants == after.constants, "{source}");
  Ok(())
}

#[test]
fn keeps_grouped_nil_locals_and_inlines_nil_guard_arguments() -> Result<()> {
  let sample = r#"
    function Apply(id, target)
      local targetMember = GetMember(target)
      if not targetMember then return end
      local source, reserved
      if IsMember(id) then
      else
        source = GetPeer(id)
      end
      if not source then return end
    end

    function Inline(check, action)
      if check(nil, nil) then action() end
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      function GetMember(id)
        calls[#calls + 1] = id
        if id ~= "absent" then return id end
      end
      function IsMember(id) return id == "member" end
      function GetPeer(id)
        calls[#calls + 1] = id
        return id
      end
      Apply("peer", "absent")
      Apply("member", "target")
      Apply("peer", "target")
      Inline(function(...)
        assert(select('#', ...) == 2 and (...) == nil and select(2, ...) == nil)
        return true
      end, function() calls[#calls + 1] = "inline" end)
      return table.concat(calls, ",")
    "#,
    &["(nil, nil)", "local "],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), rebuilt.main.children.len());
  for (before, after) in original.main.children.iter().zip(&rebuilt.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_nil_declaration_frames_below_branch_operands() -> Result<()> {
  let sample = r#"
    function FromMethod(widget, mode)
      if not widget:Open() then return end
      local left, spare, right, last
      local root = widget:Lookup("root/" .. mode)
      if mode == 1 or mode == 2 then
        left, spare, right, last = Lookup(root, mode)
      elseif mode == 3 then
        left, right = Lookup(widget, mode)
      end
      return left, right
    end

    function FromResults(widget, mode)
      if not widget:Open() then return end
      local left, spare, right, last
      local root, enabled = Read(widget, mode)
      if enabled and root then
        left = Lookup(root, mode)
        right = Lookup(root, left)
      elseif mode == 3 then
        left, right = Lookup(widget, mode)
      end
      return left, right
    end

    function FromArithmetic(widget, other, mode)
      if not widget:Open() then return end
      local left, spare, right, last
      local first = widget.first - other.first
      local second = widget.second - other.second
      local distance = first * first + second * second
      if distance > 0 then
        left = distance + Weight(widget)
        right = distance - Weight(other)
      elseif mode == 3 then
        left, right = Lookup(widget, mode)
      end
      return Report(left, right)
    end

    function NilArguments(widget, accept, action)
      if accept(nil, nil, widget:Lookup("root")) then action() end
    end
  "#;
  let exercise = r##"
    local trace = {}
    local function note(value) trace[#trace + 1] = value end
    local methods = {
      Open = function(self) note("open"); return self.enabled end,
      Lookup = function(self, name) note(name); return self end,
    }
    local widget = setmetatable({first = 8, second = 4, enabled = true}, {
      __index = function(_, key) note(key); return methods[key] end,
    })
    function Lookup(object, value)
      assert(object == widget)
      note("lookup " .. value)
      return value + 1, false, value + 2, nil
    end
    function Read(object, mode) note("read " .. mode); return object, mode == 1 end
    function Weight(object) note("weight " .. object.first); return object.first end
    function Report(a, b) return tostring(a) .. "/" .. tostring(b) end

    local a, b = FromMethod(widget, 1)
    assert(a == 2 and b == 3)
    a, b = FromResults(widget, 1)
    assert(a == 2 and b == 3)
    for _, fn in ipairs({FromMethod, FromResults}) do
      a, b = fn(widget, 3)
      assert(a == 4 and b == false)
      a, b = fn(widget, 4)
      assert(a == nil and b == nil)
    end
    assert(FromArithmetic(widget, {first = 5, second = 3}, 1) == "18/5")
    assert(FromArithmetic(widget, widget, 3) == "4/false")
    widget.enabled = false
    assert(select("#", FromResults(widget, 1)) == 0)

    NilArguments(widget, function(...)
      assert(select("#", ...) == 3 and (...) == nil)
      assert(select(2, ...) == nil and select(3, ...) == widget)
      note("accepted")
      return true
    end, function() note("ran") end)
    return table.concat(trace, ",")
  "##;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_scalar_branch_assignments_and_table_value_expressions() -> Result<()> {
  let sample = r#"
    function Wrap(x)
      if x + 1 > 7 then
        x = 1
      else
        x = x + 1
      end
      return x
    end

    function Shape(flag, input)
      return flag and {shape = input} or input
    end
  "#;
  check(
    sample,
    r#"
      assert(Wrap(5) == 6 and Wrap(6) == 7 and Wrap(7) == 1)
      assert(Shape(true, false).shape == false and Shape(false, 7) == 7)
      return tostring(Wrap(7))
    "#,
    &["if ", "else", "and { shape = "],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  let source = String::from_utf8_lossy(&recovered);
  assert_eq!(original.main.children.len(), rebuilt.main.children.len());
  for (before, after) in original.main.children.iter().zip(&rebuilt.main.children) {
    assert_eq!(before.signature, after.signature, "{source}");
    assert_eq!(before.code, after.code, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_guard_locals_before_explicit_nil_declarations() -> Result<()> {
  let sample = r#"
    function Named(id, target)
      local guard = Lookup(target)
      if not guard then return end
      local actor
      if IsMember(id) then actor = Lookup(id) else actor = LookupPeer(id) end
      return actor
    end

    function Inline(id, target)
      if not Lookup(target) then return end
      local actor
      if IsMember(id) then actor = Lookup(id) else actor = LookupPeer(id) end
      return actor
    end
  "#;
  check(
    sample,
    r#"
      local events = {}
      function Lookup(id)
        events[#events + 1] = id
        if id ~= "absent" then return id end
      end
      function IsMember(id) return id == "member" end
      function LookupPeer(id) return "peer:" .. id end
      for _, callback in ipairs({Named, Inline}) do
        assert(select('#', callback("member", "absent")) == 0)
        assert(callback("member", "target") == "member")
        assert(callback("alternate", "target") == "peer:alternate")
      end
      return table.concat(events, ",")
    "#,
    &["if not Lookup(", " = Lookup("],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_eq!(original.main.children.len(), rebuilt.main.children.len());
  for (before, after) in original.main.children.iter().zip(&rebuilt.main.children) {
    let source = String::from_utf8_lossy(&recovered);
    assert_eq!(before.code, after.code, "{source}");
    assert_eq!(before.signature, after.signature, "{source}");
    assert!(before.constants == after.constants, "{source}");
  }
  Ok(())
}

#[test]
fn keeps_explicit_guard_returns_followed_by_boolean_expressions() -> Result<()> {
  let sample = r#"
    function Ready(page)
      local month = GetMonth(page)
      if not month or month == -1 then return false end
      return not IsClaimed(month)
    end
  "#;
  check(
    sample,
    r#"
      local months = {missing = nil, closed = -1, upcoming = 4, claimed = 7}
      local checked = {}
      function GetMonth(page) return months[page] end
      function IsClaimed(month)
        checked[#checked + 1] = month
        return month == 7
      end
      assert(Ready("missing") == false and Ready("closed") == false and #checked == 0)
      assert(Ready("upcoming") == true and Ready("claimed") == false)
      assert(table.concat(checked, ",") == "4,7")
      return table.concat(checked, ",")
    "#,
    &[
      "or month == -1 then\n    return false",
      "return not IsClaimed(month)",
    ],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_materialized_comparison_in_an_unused_short_circuit_value() -> Result<()> {
  let sample = r#"
    function Available(count)
      local available = count and count > 0
      if not count or count == 0 then
        Empty()
      else
        Receive()
      end
      return available
    end

    function IsBlocked(device)
      local blocked = false
      blocked = blocked or device.kind() == "reserved"
      blocked = blocked or device.busy()
      return blocked
    end
  "#;
  let unused = sample.replace("return available", "");
  let exercise = r#"
    local trace = {}
    function Empty() trace[#trace + 1] = "empty" end
    function Receive() trace[#trace + 1] = "receive" end
    local function record(...)
      trace[#trace + 1] = select('#', ...) .. '/' .. tostring((...))
    end
    record(Available(nil))
    record(Available(false))
    record(Available(-1))
    record(Available(0))
    record(Available(2))
    record(IsBlocked({kind = function() return "reserved" end, busy = function() error("busy") end}))
    record(IsBlocked({kind = function() return "regular" end, busy = function() return false end}))
    return table.concat(trace, ',')
  "#;
  for variant in [sample, &unused] {
    check_executable_roundtrip(variant)?;
    check(variant, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn keeps_materialized_comparisons_before_a_truth_test() -> Result<()> {
  let sample = r#"
    function Discount(row, item)
      local price = item.price
      if row.editing then
        local old = row.editing.item
        local changed = old.id ~= item.id
        if not changed then
          price = 0
        end
      elseif IsFree(item) then
        price = 0
      end
      return price
    end

    function Choose(row, previous, key, expected)
      local matching = previous == nil or row.id == previous and row.name == expected
      if matching and row.key == key then
        Emit(row)
      end
    end
  "#;
  let exercise = r#"
    local events, fields = {}, {id = 12, name = 'blue', key = 'chosen'}
    local function record(event) events[#events + 1] = event end
    local row = setmetatable({}, {__index = function(_, key)
      record(key)
      return fields[key]
    end})
    local identity = {__eq = function(left, right)
      record('eq')
      return left.value == right.value
    end}
    local item = {price = 8, id = setmetatable({value = 5}, identity)}
    fields.editing = {item = {id = setmetatable({value = 5}, identity)}}
    function IsFree(value) assert(value == item); record('free'); return true end
    assert(Discount(row, item) == 0)
    fields.editing.item.id.value = 6
    assert(Discount(row, item) == 8)
    fields.editing = nil
    assert(Discount(row, item) == 0)
    function Emit(value) assert(value == row); record('emit') end
    Choose(row, nil, 'chosen', 'wrong')
    Choose(row, 3, 'chosen', 'blue')
    Choose(row, 12, 'chosen', 'wrong')
    Choose(row, 12, 'other', 'blue')
    Choose(row, 12, 'chosen', 'blue')
    local actual = table.concat(events, ',')
    assert(actual == 'editing,editing,eq,editing,editing,eq,editing,free,key,emit,id,id,name,id,name,key,id,name,key,emit')
    return actual
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_staged_constants_in_guards_and_field_stores() -> Result<()> {
  let sample = r#"
    function SetState(row, mode)
      if row.state == 1 then
        if mode == 1 then
          local next_state = 0
          row.state = next_state
        end
        if mode >= 2 then
          local next_state = 1
          row.state = next_state
          return
        end
      end
      if row.state ~= 1 then
        GetNext(row)
        local next_state = 1
        row.state = next_state
      end
    end

    function Select(row, previous, success)
      if success then
        local special = 'named'
        if previous == special then
          Emit(row)
        end
      end
    end
  "#;
  let exercise = r#"
    local state, events = 1, {}
    local function record(event) events[#events + 1] = event end
    local row = setmetatable({}, {
      __index = function(_, key)
        assert(key == 'state')
        record('read')
        return state
      end,
      __newindex = function(_, key, value)
        assert(key == 'state')
        state = value
        record('write=' .. value)
      end,
    })
    function GetNext(value) assert(value == row); record('get') end
    SetState(row, 1)
    assert(state == 1)
    SetState(row, 2)
    function Emit(value) assert(value == row); record('emit') end
    Select(row, 'named', false)
    Select(row, 'other', true)
    Select(row, 'named', true)
    local actual = table.concat(events, ',')
    assert(actual == 'read,write=0,read,get,write=1,read,write=1,emit')
    return actual
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_local_through_consecutive_bare_return_guards() -> Result<()> {
  let sample = r#"
    function Visit(enabled, ready)
      local room = FindRoom()
      if not room then return end
      if not enabled then return end
      if not ready then return end
      Touch(ready)
    end
  "#;
  check(
    sample,
    r##"
      local calls, current = {}, nil
      function FindRoom()
        calls[#calls + 1] = "room"
        return current, "unused"
      end
      function Touch(value) calls[#calls + 1] = value end
      assert(select("#", Visit(true, "absent")) == 0)
      current = false
      assert(select("#", Visit(true, "false")) == 0)
      current = 0
      assert(select("#", Visit(false, "disabled")) == 0)
      assert(select("#", Visit(true, nil)) == 0)
      assert(select("#", Visit(true, "opened")) == 0)
      local trace = table.concat(calls, ",")
      assert(trace == "room,room,room,room,room,opened")
      return trace
    "##,
    &[" = FindRoom()\n  if not "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn terminal_guards_preserve_predicate_evaluation_and_return_arity() -> Result<()> {
  let sample = include_str!("corpus/fixtures/return_guards.lua");
  check(
    sample,
    r#"
      local trace={}
      local function log(x) trace[#trace+1]=x end
      local function get() log("get"); return nil,false,17 end
      for i=1,5 do
        local x=({false,0,"",true})[i]
        local row=setmetatable({}, {__index=function(_,k) log(k); return x end})
        assert(HasFlag(row)==(not not x) and Default(x, 23)==(x or 23))
        assert(select('#',First(x,get))==1)
        if x then assert(First(x,get)==nil and select('#',All(x,get))==3)
        else assert(First(x,get)==false and All(x,get)==false) end
        assert(select('#',Maybe(x,nil,false,nil))==(x and 3 or 0))
        log(tostring(Route(i, log))); log(tostring(Fallback(i,log)))
      end
      local meta={__lt=function(a,b) log(a.id..b.id); return "yes" end}
      local a,b=setmetatable({id="a"},meta),setmetatable({id="b"},meta)
      assert(NotBefore(a,b)==false and NotBefore(0/0,1)==true)
      assert(Between(1,2,3)==true and Between(1,0/0,3)==false)
      assert(Between(a,b,a)==true)
      local frame = {shown = false, IsVisible = function(self) log("visible"); return self.shown end}
      assert(FrameVisible(function() log("absent"); return nil end)==false)
      assert(FrameVisible(function() log("lookup"); return frame end)==false)
      frame.shown = 0
      assert(FrameVisible(function() log("lookup"); return frame end)==true)
      for i=1,5 do
        local x=({false,0,"",true})[i]
        local function get() log("get"); return x,17 end
        local function accept(...) log("accept"); assert(select('#',...)==1 and type((...))=="boolean"); return ... end
        assert(Guarded(get,accept)==(x and "match" or "miss"))
        assert(TestEquality(get)==((type(x)=="boolean") and "equal" or "different"))
        assert(LookupOrCompare({entry=x},3,2)==(not not x))
      end
      return table.concat(trace,",")
    "#,
    &[
      ".flag then",
      "then\n    return false\n  else\n    return true",
      "if arg1 then\n    return arg1\n  end\n  return arg2",
      "return arg1 < arg2 and arg2 < arg3",
      "return not not (arg1.entry or arg2 < arg3)",
      "if not not arg1() and arg2(not not arg1()) then",
    ],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut readable = Vec::new();
  reconstruct_with_optimization(&original, &mut readable, OptimizationLevel::Readable)?;
  let readable = String::from_utf8(readable)?;
  assert!(readable.contains("return arg1 or arg2"));
  assert!(readable.contains("if arg1() and arg2(not not arg1()) then"));
  check_executable_roundtrip(sample)
}

#[test]
fn materialized_negations_preserve_short_circuit_tests() -> Result<()> {
  let exercise = r#"
    local output = {}
    for mask = 0, 15 do
      local trace = {}
      function Probe(index)
        trace[#trace + 1] = index
        if math.floor(mask / 2^(index - 1)) % 2 == 1 then return 0, true end
        if mask % 3 == 0 then return false end
      end
      function Emit(mark) trace[#trace + 1] = mark end
      local row = setmetatable({}, {__index = function() return Probe(3) end})
      Visit(Probe(3), row)
      output[#output + 1] = table.concat(trace, ",")
    end
    return table.concat(output, "/")
  "#;
  for operand in ["value", "Probe(3)", "row.enabled"] {
    for (op, neutral) in [("and", "or false"), ("or", "and true")] {
      for test in [
        format!("not not {operand}"),
        format!("not not not {operand}"),
        format!("not (not not {operand} {neutral})"),
      ] {
        let sample = format!(
          "function Visit(value, row)\n\
           if Probe(1) {op} {test} {op} Probe(2) then Emit(7) else Emit(9) end\n\
           end"
        );
        check_executable_roundtrip(&sample)?;
        check(&sample, exercise, &[])?;
      }
    }
    let nested = format!(
      "function Visit(value, row)\n\
       if not (Probe(1) or not not not not {operand}) and Probe(2) then Emit(7) end\n\
       end"
    );
    check_executable_roundtrip(&nested)?;
    check(&nested, exercise, &[])?;
  }
  let stored = "function Visit(value)\n\
                local flag = not value\n\
                if flag then Emit(7) end\n\
                end";
  check_executable_roundtrip(stored)?;
  check(stored, exercise, &[" = not "])
}

#[test]
fn list_constructors_keep_evaluation_order_and_open_results() -> Result<()> {
  check(
    r#"
      function Pair(arg1, arg2) return {arg1, arg2} end
      function Targets(arg1, arg2) return { arg1, arg2[1].peer, arg2[2].peer } end
      function Snapshot(value, entries)
        local function change() value = "new"; return "tail", nil, false end
        return { value, entries.first, change(), value, change() }
      end
    "#,
    r#"
      local obj = {}
      local pair = Pair(false, obj)
      assert(pair[1] == false and pair[2] == obj)
      local seen = {}
      local function row(i) return setmetatable({}, {__index=function(_, key)
        seen[#seen+1] = i..key
        return i == 1 and obj or 42
      end}) end
      local targets = Targets(false, {row(1), row(2)})
      assert(targets[1] == false and targets[2] == obj and targets[3] == 42)
      local values = Snapshot("old", {first=true})
      assert(values[1]=="old" and values[2] and values[3]=="tail" and values[4]=="new")
      assert(values[5]=="tail" and values[6]==nil and values[7]==false and values[8]==nil)
      return table.concat(seen, ",")
    "#,
    &["{ arg1, arg2 }", "{ arg1, arg2[1].peer, arg2[2].peer }"],
  )
}

#[test]
fn option_constructors_preserve_callbacks_and_nil_arguments() -> Result<()> {
  check(
    include_str!("corpus/fixtures/callback_options.lua"),
    r#"
      local trace = {}
      local token = "first"
      local labels = setmetatable({}, {__index = function(_, k)
        trace[#trace + 1] = k
        return k == "token" and token or k
      end})
      local actions = BuildActions(labels,
        function(value, tag) return tag, value end,
        function(value, tag) return value, tag end)
      assert(actions.title == "title" and actions[1].text == "yes" and actions[2].text == "no")
      assert(table.concat(trace, ",") == "title,yes,no")
      token = "second"
      local tag, value = actions[1].action(false)
      assert(tag == "second" and value == false)
      value, tag = actions[2].action(nil)
      assert(value == nil and tag == "second")
      local t = Bind(false, 4, nil, 6)
      assert(t[1] == false and t[2] == nil and t[3] == nil and t[4] == 4 and t[5] == nil and t[6] == 6)
      Reset(1, 2, 3, function(b, snapshot)
        local a, c = snapshot()
        assert(b == nil and a == nil and c == nil and select('#', snapshot()) == 2)
        trace[#trace + 1] = "reset"
      end)
      return table.concat(trace, ",")
    "#,
    &["return {\n    title =", "nil, nil, ... }"],
  )
}

#[test]
fn rejoins_nested_constructors_after_large_windows_shrink() -> Result<()> {
  use std::fmt::Write;

  let mut sample = String::from("ResultValues = {\n");
  for group in 0..3 {
    writeln!(sample, "[{}] = {{", group + 6)?;
    for row in 0..2200 {
      let id = 10000 * (group + 2) + row * 3;
      writeln!(sample, "[{id}] = {{ {id}, {} }},", id + 1)?;
    }
    sample.push_str("},\n");
  }
  sample.push_str("}\nFallback = { false, true }");
  let exercise = r#"
      local ordered_keys = {}
      for group = 0, 2 do
        local resultValues = ResultValues[group + 6]
        for row = 0, 2199 do
          local id = 10000 * (group + 2) + row * 3
          assert(resultValues[id][1] == id and resultValues[id][2] == id + 1)
        end
        for id in pairs(resultValues) do ordered_keys[#ordered_keys + 1] = id end
      end
      assert(#ordered_keys == 6600 and Fallback[1] == false and Fallback[2] == true)
      return table.concat(ordered_keys, ",")
    "#;
  let lua = Lua::new();
  let original = lua.load(&sample).into_function()?.dump(true);
  let expected = run(&original, exercise)?;
  let chunk = Chunk::decode(&original)?;
  let foreign = Layout {
    little_endian: !chunk.layout.little_endian,
    int: 4,
    size_t: 4,
    instruction: 8,
    ..chunk.layout
  };
  for layout in [chunk.layout, foreign] {
    let input = Chunk::decode(&chunk.encode(layout)?)?;
    for profile in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
      let mut recovered = Vec::new();
      reconstruct_with_optimization(&input, &mut recovered, profile)?;
      assert_eq!(run(&recovered, exercise)?, expected);
      assert!(String::from_utf8_lossy(&recovered).contains("ResultValues = {\n  [6] = {"));
      if profile == OptimizationLevel::Roundtrip {
        let rebuilt = Chunk::decode(&lua.load(&recovered).into_function()?.dump(true))?;
        compare_executable(&input.main, &rebuilt.main, "large nested constructors");
      }
    }
  }
  Ok(())
}

#[test]
fn mixed_record_fields_preserve_staged_values_and_list_flushes() -> Result<()> {
  let mut sample = String::from(
    r#"
      function ResultValues(get)
        return {
          {49, 1, max=1, score=get("weekly"), stage=true},
          {50, false, nil, "boss", score=get("boss"), stage=false}
        }
      end
      function BeforeWrite(box, change)
        return { box.value, score=change(), box.value }
      end
      function WithGaps(box, change, ...)
        return { nil, nil, box.value, score=change(), box.value, ... }
      end
      function Pages(get)
        return {
    "#,
  );
  for i in 1..50 {
    sample.push_str(&format!("{i},"));
  }
  sample.push_str("first=get(1), 50, second=get(2), nil, 52, third=get(3)} end");
  check(
    &sample,
    r#"
      local log = {}
      local function get(k) log[#log+1] = k; return #log, "unused" end
      local rows = ResultValues(get)
      assert(rows[1].score == 1 and rows[1][1] == 49 and rows[1][2] == 1 and rows[1].stage)
      assert(rows[2].score == 2 and rows[2][1] == 50 and rows[2][2] == false)
      assert(rows[2][3] == nil and rows[2][4] == "boss" and rows[2].stage == false)
      local box = {value="old"}
      local mixed = BeforeWrite(box, function() box.value="new"; return false end)
      assert(mixed[1]=="old" and mixed.score==false and mixed[2]=="new")
      local gaps = WithGaps(box, function() box.value="last"; return 5 end, nil, false)
      assert(gaps[1]==nil and gaps[2]==nil and gaps[3]=="new" and gaps[4]=="last")
      assert(gaps.score==5 and gaps[5]==nil and gaps[6]==false)
      local page = Pages(get)
      for i=1,50 do assert(page[i]==i) end
      assert(page.first==3 and page.second==4 and page.third==5 and page[51]==nil and page[52]==52)
      return table.concat(log, ",")
    "#,
    &[
      "{ 49, 1, max = 1",
      "{ 50, false, nil, \"boss\"",
      ".value, score = ",
      "return { nil, nil,",
    ],
  )
}

#[test]
fn staged_list_value_can_remain_live_after_the_flush() -> Result<()> {
  let lua = Lua::new();
  let sample = "function Fill(read) local t = {read(), kind=7}; return t end";
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let code = &mut chunk.main.children[0].code;
  let ret = code
    .iter_mut()
    .find(|word| **word == abc(30, 1, 2, 0))
    .unwrap();
  *ret = abc(30, 1, 3, 0); // Return the table and its staged element.
  let exercise = r#"
    local calls, token = 0, {}
    local row, element = Fill(function() calls=calls+1;return token end)
    assert(calls==1 and row[1]==token and element==token)
    return tostring(row.kind)
  "#;
  assert_eq!(run(&chunk.encode(chunk.layout)?, exercise)?, "7");
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert_eq!(run(&source, exercise)?, "7");
  Ok(())
}

#[test]
fn record_metamethod_can_change_a_staged_list_entry() -> Result<()> {
  let lua = Lua::new();
  let sample = "function Fill(t) local x='pending'; local function change() x='changed' end; t.trigger=change; return t end";
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let fill = &mut chunk.main.children[0];
  fill.code = vec![
    abc(36, 2, 0, 0), // Capture R1 before loading the pending list entry.
    abc(0, 0, 1, 0),
    abc(1, 1, 0, 0),   // R1 = "pending".
    abc(9, 0, 257, 2), // t.trigger = change.
    abc(34, 0, 1, 1),
    abc(30, 0, 2, 0),
    abc(30, 0, 1, 0),
  ];
  let exercise = "return Fill(setmetatable({}, {__newindex=function(_,k,change) assert(k=='trigger'); change() end}))[1]";
  assert_eq!(run(&chunk.encode(chunk.layout)?, exercise)?, "changed");
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert_eq!(run(&source, exercise)?, "changed");
  Ok(())
}

#[test]
fn keyed_constructors_preserve_hash_iteration_and_later_writes() -> Result<()> {
  use std::fmt::Write;
  let mut sample = String::from("function ResultValues() return {\n");
  for i in 1..=350 {
    writeln!(sample, "[{}] = {i},", i * 3)?;
  }
  sample.push_str("[false] = 'flag', [-4] = 'negative' } end\n");
  sample.push_str("function Incremental() local t = {}\n");
  for i in 1..=25 {
    writeln!(sample, "t[{}] = {i}", i * 3)?;
  }
  sample.push_str("return t end\nfunction Overlap() local t = {'list',");
  // The rounded hash allocation leaves room for an extra record, but the
  // following numeric assignment runs after the final partial list flush.
  for i in 1..=17 {
    write!(sample, "k{i}={i},")?;
  }
  sample.push_str("} t[1]='later' return t end");
  sample.push_str(r#"
    function DialogMap(keys, read)
      return { [keys.yes] = read("first"), [keys.no] = read("second"), [read("key")] = read("third") }
    end
  "#);
  check(
    &sample,
    r#"
      local trace = {}
      local function visit(t)
        for k, v in pairs(t) do trace[#trace+1] = tostring(k).."="..tostring(v) end
      end
      local t = ResultValues()
      assert(t[1050]==350 and t[false]=="flag" and t[-4]=="negative")
      visit(t)
      visit(Incremental())
      t = Overlap()
      assert(t[1]=="later" and t.k17==17)
      visit(t)
      local keys = setmetatable({}, {__index=function(_, k)
        trace[#trace+1] = k
        return k=="yes" and 0 or 1
      end})
      t = DialogMap(keys, function(k) trace[#trace+1]=k; return k=="key" and 0 or k end)
      assert(t[0]=="third" and t[1]=="second")
      visit(t)
      return table.concat(trace, ",")
    "#,
    &[
      "return {\n    [3] = 1,",
      "[1050] = 350,",
      "[false] = \"flag\"",
    ],
  )
}

#[test]
fn large_array_constructors_preserve_native_iteration_across_optimization_windows() -> Result<()> {
  use std::fmt::Write;
  let mut sample = String::from("function Records(read) return {\n");
  for i in 1..=357 {
    writeln!(
      sample,
      "{{id={i}, name='field{i}', count=12, width=0.25, getter=read, update=read, extra='extra{i}'}},"
    )?;
  }
  sample.push_str("} end");
  let exercise = r#"
    local sum = 0
    local function read(n) sum = sum + n end
    local rows = Records(read)
    local previous = 0
    for index, row in pairs(rows) do
      assert(index == previous + 1 and row.id == index)
      assert(row.name == "field"..index and row.extra == "extra"..index and row.getter == read)
      row.update(row.count * row.width)
      previous = index
    end
    assert(previous == 357)
    return tostring(sum)
  "#;
  check(&sample, exercise, &["return {"])?;
  let lua = Lua::new();
  let mut source = Vec::new();
  reconstruct(
    &Chunk::decode(&lua.load(&sample).into_function()?.dump(false))?,
    &mut source,
  )?;
  assert!(!String::from_utf8(source)?.contains("__lua_setlist"));
  Ok(())
}

#[test]
fn finishes_callback_lists_before_reused_slots_are_captured() -> Result<()> {
  let sample = r#"
    local first = 3
    local second = 5
    local callbacks = {
      function(amount)
        first = first + amount
        return first
      end,
      function(amount)
        second = second + amount
        return second
      end,
    }
    local nextCallback = 1
    local function advance()
      nextCallback = 3 - nextCallback
    end
    function Dispatch(amount)
      local result = callbacks[nextCallback](amount)
      advance()
      return result
    end
  "#;
  check(
    sample,
    r#"
      local first = Dispatch(1)
      local second = Dispatch(2)
      local third = Dispatch(4)
      local fourth = Dispatch(8)
      assert(first == 4 and second == 7 and third == 8 and fourth == 15)
      return table.concat({first, second, third, fourth}, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn reconstructs_nested_list_fields_in_slots_captured_by_a_sibling_arm() -> Result<()> {
  let sample = r#"
    function Build(enabled, key, mark)
      if enabled then
        return {
          {mark("first"), mark("second")},
          [1] = mark("overwrite"),
          name = mark("record"),
          {callback = function() return key end},
          mark("last"),
        }
      else
        local first, second, third = 1, 2, 3
        Send(function() return first, second, third, key end)
      end
      return key
    end
  "#;
  check(
    sample,
    r#"
      local trace, callback = {}
      local function mark(label)
        trace[#trace + 1] = label
        return label, "extra"
      end
      function Send(fn) callback = fn end
      assert(Build(false, "sibling", mark) == "sibling")
      local entry = Build(true, "key", mark)
      assert(table.concat(entry[1], ",") == "first,second,extra")
      assert(entry.name == "record" and entry[2].callback() == "key")
      assert(entry[3] == "last" and entry[4] == "extra")
      assert(table.concat({callback()}, ",") == "1,2,3,sibling")
      local calls = table.concat(trace, ",")
      assert(calls == "first,second,overwrite,record,last")
      return calls
    "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  for level in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut source = Vec::new();
    reconstruct_with_optimization(&chunk, &mut source, level)?;
    let source = String::from_utf8(source)?;
    assert!(!source.contains("__lua_setlist"), "{source}");
  }
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  Ok(())
}

#[test]
fn keeps_a_captured_vararg_table_in_its_branch_before_return() -> Result<()> {
  let sample = r#"
    local current
    function SetCurrentPacket(packet)
      current = packet
    end
    local queued
    function Schedule(active, packet, ...)
      if active then
        if current and current ~= packet then
          ScheduleCallback("packet", false)
          current = packet
        end
        local args = {packet, ...}
        ScheduleCallback("packet", 500, function()
          return Deliver(unpack(args, 1, 4))
        end)
        queued = true
      end
      return active
    end
  "#;
  check(
    sample,
    r#"
      local callbacks, cancellations = {}, 0
      function ScheduleCallback(name, delay, callback)
        assert(name == "packet")
        if delay == false then
          cancellations = cancellations + 1
        else
          assert(delay == 500)
          callbacks[#callbacks + 1] = callback
        end
      end
      function Deliver(packet, count, missing, last)
        assert(missing == nil)
        return table.concat({packet, count, last}, ":")
      end
      SetCurrentPacket("Ari")
      assert(Schedule(true, "Ari", 11, nil, "west"))
      assert(not Schedule(false, "unused"))
      assert(Schedule(true, "Bo", 29, nil, "east"))
      assert(cancellations == 1 and #callbacks == 2)
      return callbacks[2]() .. "," .. callbacks[1]()
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn list_write_uses_the_destination_left_by_the_element_call() -> Result<()> {
  let lua = Lua::new();
  let sample = "function Fill() local t={}; return function() t={}; return 'written' end end";
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  let fill = &mut chunk.main.children[0];
  fill.signature[3] = 5;
  fill.code = vec![
    abc(10, 0, 0, 0), // R0 is the destination.
    abc(0, 2, 0, 0),  // Keep the original table.
    abc(36, 1, 0, 0), // The element producer captures R0.
    abc(0, 0, 0, 0),
    abc(28, 1, 1, 2), // Replace R0 and leave one result in R1.
    abc(34, 0, 1, 1),
    abc(0, 3, 2, 0),
    abc(0, 4, 0, 0),
    abc(30, 3, 3, 0),
    abc(30, 0, 1, 0),
  ];
  let exercise = "local old,new=Fill(); assert(old~=new and old[1]==nil); return new[1]";
  assert_eq!(run(&chunk.encode(chunk.layout)?, exercise)?, "written");
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert_eq!(run(&source, exercise)?, "written");
  Ok(())
}

#[test]
fn forward_joins_preserve_values_returns_and_each_loop_visit() -> Result<()> {
  check(
    include_str!("corpus/fixtures/forward_joins.lua"),
    r#"
    local trace = {}
    local function log(v) trace[#trace+1] = tostring(v) end
    local scores = {nil, false, 0, 100, 101}
    for _, group in ipairs({0,99}) do
      for i=1,5 do
        local reads = 0
        local entry = setmetatable({}, {__index=function(_,k)
          log(k)
          if k=='group' then return group end
          reads=reads+1
          return reads==1 and scores[i] or (reads==2 and 103 or scores[i])
        end})
        local result = Eligible(entry)
        local expected = group == 99 and scores[i] and true
        assert(result == expected)
        log(result)
      end
    end
    local bindings = {}
    local frame = {GetBindings=function(self) log('bindings') return bindings end}
    for i=1,4 do
      local index = ({nil,false,0,4})[i]
      Configure(frame,i,"image",index)
      if index then assert(bindings[i].file=='image' and bindings[i].frame==index)
      else assert(bindings[i]=='image') end
      Configure(frame,i,nil,index)
    end
    local rows={{level=275},{level=275},{level=8},{level=275}}
    assert(RemoveLevel(rows,log)==2 and #rows==1 and rows[1].level==8)
    assert(RemoveLevel({},log)==1)
    local settings=setmetatable({}, {__index=function(_,k) log(k) return 3 end})
    for i=-8,9 do assert(Wrap(1,i,settings)==i%3+1) end
    for _, initial in ipairs({false, true}) do
      for _, total in ipairs({0, 3}) do
        local obj={total=total, ready=initial}
        local function dispatch(src) assert(src==obj); log("dispatch"); src.ready="yes" end
        local selected=Selected(obj,dispatch)
        if total==0 then assert(selected==nil) else assert(selected==(initial or "yes")) end
      end
    end
    return table.concat(trace, ",")
  "#,
    &[" and ", " or ", ":GetBindings()", "while ", "table.remove("],
  )
}

#[test]
fn forwarded_breaks_preserve_iterator_visits_and_the_shared_continuation() -> Result<()> {
  check(
    include_str!("corpus/fixtures/loop_exits.lua"),
    r#"
    local log = {}
    local function visit(key) log[#log+1] = tostring(key) end
    local rows = {{take=true,value=false},{take=false},{take=true}}
    assert(Pick("keys", rows, visit) == false)
    assert(Pick("reverse", rows, visit) == nil)
    rows[1].take, rows[3].take = false, false
    assert(Pick("keys", rows, visit) == "missing")
    assert(Pick("reverse", {}, visit) == "missing")
    assert(Pick("unused", rows, visit) == "missing")
    local trace = table.concat(log, ",")
    assert(trace == "1,done,3,done,1,2,3,done,done,0,done", trace)
    return trace
    "#,
    &[" in ipairs(", "for ", "break", "elseif "],
  )
}

#[test]
fn long_event_dispatch_keeps_later_conditions_lazy() -> Result<()> {
  use std::fmt::Write;
  let mut program = String::from("function Dispatch(key, match, action)\nlocal result\n");
  for i in 1..=300 {
    let keyword = if i == 1 { "if" } else { "elseif" };
    writeln!(
      program,
      "{keyword} match(key, {i}) then result = action({i})"
    )?;
  }
  program.push_str("else result = action(0) end\nreturn result\nend");
  check(
    &program,
    r#"
    local summary = {}
    for _, wanted in ipairs({1, 39, 150, 255, 300, 301}) do
      local visited, called = 0, 0
      local function match(key, index)
        visited = visited + 1
        assert(index == visited)
        return key == index
      end
      local function action(index)
        called = called + 1
        assert(index == (wanted > 300 and 0 or wanted))
        if index == 300 then return nil end
        return false
      end
      local value = Dispatch(wanted, match, action)
      assert(visited == math.min(wanted, 300) and called == 1)
      if wanted == 300 then assert(value == nil) else assert(value == false) end
      summary[#summary+1] = tostring(visited)
    end
    return table.concat(summary, ",")
    "#,
    &["elseif ", "300)"],
  )
}

#[test]
fn keeps_a_long_disjunction_in_one_event_arm() -> Result<()> {
  let refresh_events = (1..=30)
    .map(|index| format!("event == 'REFRESH_{index}'"))
    .collect::<Vec<_>>()
    .join(" or ");
  let sample = format!(
    r#"
    function OnEvent(event, collected)
      if event == 'UI_SCALED' then
      elseif event == 'COUNTER' or event == 'SYNC_COUNTER' then
        Counter()
      elseif {refresh_events} then
        Refresh()
      elseif event == 'COLLECT' or event == 'COLLECT_EXTRA' then
        if collected then Refresh() end
      elseif event == 'SYNC_DATA' then
        Sync()
      end
    end
  "#
  );
  check(
    &sample,
    r#"
      local trace = {}
      function Counter() trace[#trace + 1] = 'counter' end
      function Refresh() trace[#trace + 1] = 'refresh' end
      function Sync() trace[#trace + 1] = 'sync' end
      OnEvent('COUNTER')
      OnEvent('SYNC_COUNTER')
      for index = 1, 30 do OnEvent('REFRESH_' .. index) end
      OnEvent('UI_SCALED')
      OnEvent('REFRESH_31')
      OnEvent('COLLECT', false)
      OnEvent('COLLECT_EXTRA', true)
      OnEvent('SYNC_DATA')
      local result = table.concat(trace, ',')
      assert(result == 'counter,counter,' .. string.rep('refresh,', 31) .. 'sync')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(&sample)
}

#[test]
fn nested_task_guard_keeps_lookup_order_and_wraps_its_alternatives() -> Result<()> {
  let alternatives = (1..=16)
    .map(|i| format!("member() and member().task({i})"))
    .collect::<Vec<_>>()
    .join(" or ");
  let sample = format!(
    "function Open(kind, member) if kind == 'panel' and ({alternatives}) then return 'open' end end"
  );
  check(
    &sample,
    r#"
    local result = {}
    for hit=0,17 do
      local visits, reads = 0, 0
      local function member()
        visits = visits + 1
        return {task=function(index)
          reads = reads + 1
          assert(index == reads)
          if index == hit then return 0 end
        end}
      end
      assert(Open("other", member) == nil and visits == 0)
      local open = Open("panel", member)
      if hit >= 1 and hit <= 16 then assert(open == "open" and reads == hit)
      else assert(open == nil and reads == 16) end
      assert(visits == 2 * reads)
      result[#result+1] = tostring(visits)
    end
    return table.concat(result, ",")
    "#,
    &["\n          or "],
  )
}

#[test]
fn wide_registers_keep_captures_separate_across_the_128th_slot() -> Result<()> {
  let params = (1..=126)
    .map(|i| format!("p{i}"))
    .collect::<Vec<_>>()
    .join(",");
  let sample = format!(
    r#"
    function Store({params})
      local low = p126
      local read, write
      do
        local high = p1
        read = function() return low, high end
        write = function(a,b) low, high = a,b end
      end
      local later = p2
      return read, write, function() return later end
    end
  "#
  );
  check(
    &sample,
    r#"
    local args = {[1]="first",[2]="second",[126]="last"}
    local read, write, later = Store(unpack(args, 1, 126))
    local a,b = read()
    assert(a == "last" and b == "first")
    write(false, nil)
    a,b = read()
    assert(a == false and b == nil and later() == "second")
    return later()
  "#,
    &["function Store(", "function()"],
  )
}

#[test]
fn oversized_return_lists_still_compile_as_source() -> Result<()> {
  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load("function many() end").into_function()?.dump(false))?;
  let f = &mut chunk.main.children[0];
  strip_debug(f);
  f.signature[3] = 211;
  f.code = vec![3 | (209 << 23), 30 | (211 << 23), 30 | (1 << 23)];
  let exercise = "return tostring(select('#', many()))";
  let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
  assert_eq!(expected, "210");
  let mut recovered = Vec::new();
  reconstruct(&chunk, &mut recovered)?;
  assert_eq!(run(&recovered, exercise)?, expected);
  Ok(())
}

#[test]
fn a_large_initializer_with_a_branch_round_trips() -> Result<()> {
  use std::fmt::Write;
  let mut sample = String::from("Items = {}\n");
  for i in 1..=4800 {
    writeln!(sample, "Items[{i}] = {i}")?;
  }
  sample.push_str("if Items[4800] == 4800 then Items.ready = true end");
  let lua = Lua::new();
  let chunk = Chunk::decode(&lua.load(&sample).into_function()?.dump(false))?;
  assert!(chunk.main.code.len() > 12000);
  check(
    &sample,
    "assert(Items.ready and #Items==4800); return tostring(Items[3210])",
    &["Items.ready = true"],
  )
}

#[test]
fn keeps_adjacent_scalar_and_nil_declarations_before_branches() -> Result<()> {
  let sample = r#"
    function Read(panel, mode)
      local token = panel.token
      local active = 0
      local deadline
      if mode == 1 then
        active = FirstActive(token)
        deadline = FirstDeadline(token)
      elseif mode == 2 then
        active = SecondActive(token)
        deadline = SecondDeadline(token)
      elseif mode == 3 then
        active = ThirdActive(token)
        deadline = ThirdDeadline(token)
      else
        return false, 0
      end
      local isActive = active > 0
      local left = 0
      if type(deadline) == "number" and deadline >= 0 then
        left = deadline
      end
      return isActive, left, active
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function result(label, value)
        return function(token)
          assert(token == 7)
          trace[#trace+1] = label
          return value
        end
      end
      FirstActive, FirstDeadline = result("first", 1), result("deadline1", 9)
      SecondActive, SecondDeadline = result("second", 0), result("deadline2", -1)
      ThirdActive, ThirdDeadline = result("third", 2), result("deadline3", nil)
      local panel = {token = 7}
      local active, left, count = Read(panel, 1)
      assert(active and left == 9 and count == 1)
      active, left, count = Read(panel, 2)
      assert(not active and left == 0 and count == 0)
      active, left, count = Read(panel, 3)
      assert(active and left == 0 and count == 2)
      active, left, count = Read(panel, 4)
      assert(not active and left == 0 and count == nil)
      return table.concat(trace, ",")
    "#,
    &["elseif "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unused_scalars_before_a_group_of_nil_locals() -> Result<()> {
  let sample = r#"
    module("TaskPanel", package.seeall)
    local layout = "task.ini"
    local defaultTab = 1
    local window, option, callback

    function ConfigureWindow(nextWindow, nextOption, nextCallback)
      window = nextWindow
      option = nextOption
      callback = nextCallback
    end

    function ConfirmWindow()
      return callback(window, option)
    end
  "#;
  check(
    sample,
    r#"
      local function confirm(window, option)
        assert(window.ready)
        return window.member .. ":" .. option
      end
      TaskPanel.ConfigureWindow({member = "Ari", ready = true}, 4, confirm)
      local first = TaskPanel.ConfirmWindow()
      TaskPanel.ConfigureWindow({member = "Bo", ready = true}, 9, confirm)
      return first .. "," .. TaskPanel.ConfirmWindow()
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_nil_before_an_adjacent_scalar_initializer() -> Result<()> {
  let sample = r#"
    function Read(useSample)
      Begin()
      local spare = nil
      local estimate = 2
      if useSample then
        spare = Sample(estimate)
      else
        spare = Default(estimate)
      end
      return spare, estimate
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      function Begin() calls[#calls+1] = "begin" end
      function Sample(estimate)
        assert(estimate == 2)
        calls[#calls+1] = "sample"
        return 4
      end
      function Default(estimate)
        assert(estimate == 2)
        calls[#calls+1] = "default"
      end
      local spare, estimate = Read(true)
      assert(spare == 4 and estimate == 2)
      spare, estimate = Read(false)
      assert(spare == nil and estimate == 2)
      assert(table.concat(calls, ",") == "begin,sample,begin,default")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_nil_declaration_before_an_effectful_call() -> Result<()> {
  let sample = r#"
    function CreatePreview(factory, available)
      BeginPreview()
      local preview
      factory:ShowPreview(available)
      preview = factory:CreatePreview(available)
      if not preview then return false end
      return preview.id
    end
  "#;
  check(
    sample,
    r#"
      local trace, factory = {}, {}
      function BeginPreview() trace[#trace + 1] = "begin" end
      function factory:ShowPreview(available)
        assert(self == factory)
        trace[#trace + 1] = tostring(available)
      end
      function factory:CreatePreview(available)
        assert(self == factory)
        trace[#trace + 1] = "create"
        if available then return {id = 17} end
      end
      assert(CreatePreview(factory, true) == 17 and CreatePreview(factory, false) == false)
      local result = table.concat(trace, ",")
      assert(result == "begin,true,create,begin,false,create")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_nil_local_groups_below_loop_controls() -> Result<()> {
  let sample = r#"
    function PickRow(actor, rows, count)
      local choice = 1
      local spare, rejected, selected
      for index = 1, count do
        rejected = false
        if not rows[index] or not rows[index][actor.kind] then
          rejected = true
        end
        if not rejected then
          choice = Pick(#rows[index][actor.kind])
          if not rows[index][actor.kind][choice] then rejected = true end
        end
        if not rejected then
          selected = rows[index][actor.kind][choice]
          if selected == actor.skip then rejected = true end
        end
        if not rejected then return selected end
      end
      return false
    end

    function PickFromIterator(rows)
      local index = 0
      local spare, rejected, selected
      for key, row in ipairs(rows) do
        rejected = not row.enabled
        if not rejected then
          selected = row.name
          index = key
          break
        end
      end
      return selected, index
    end
  "#;
  check(
    sample,
    r#"
      local picks = {}
      function Pick(count) picks[#picks + 1] = count; return 1 end
      local rows = {{other = {'ignored'}}, {good = {'skip'}}, {good = {'selected', 'unused'}}}
      assert(PickRow({kind = 'good', skip = 'skip'}, rows, 3) == 'selected')
      assert(PickRow({kind = 'missing'}, rows, 3) == false and table.concat(picks, ',') == '1,2')
      local label, index = PickFromIterator({{enabled = false}, {enabled = true, name = 'second'}})
      assert(label == 'second' and index == 2)
      label, index = PickFromIterator({{enabled = false}})
      assert(label == nil and index == 0)
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_call_results_with_a_key_interned_before_the_call() -> Result<()> {
  let sample = r#"
    function Parse(key, look)
      local args = {}
      local name
      name, args[1] = string.match(key, "([^%d]+)(%d+)")
      if not name then name = key end
      local result, status
      if look then result, status = look(name, args) end
      return result, status, name, args
    end

    function ParseSeparate(key, look)
      local args = {}
      local name
      local candidate, number = string.match(key, "([^%d]+)(%d+)")
      args[1] = number
      name = candidate
      if not name then name = key end
      local result, status
      if look then result, status = look(name, args) end
      return result, status, name, args
    end
  "#;
  let exercise = r#"
    local trace = {}
    local nativeMatch = string.match
    string.match = function(key, pattern)
      trace[#trace + 1] = "match:" .. key
      return nativeMatch(key, pattern)
    end
    local function lookup(name, args)
      trace[#trace + 1] = "lookup:" .. name .. ":" .. tostring(args[1])
      return false, #args
    end
    for _, parse in ipairs({Parse, ParseSeparate}) do
      local result, count, name, args = parse("Window12", lookup)
      assert(result == false and count == 1 and name == "Window" and args[1] == "12")
      result, count, name, args = parse("Tool", lookup)
      assert(result == false and count == 0 and name == "Tool" and args[1] == nil)
      result, count, name, args = parse("NoLookup7")
      assert(result == nil and count == nil and name == "NoLookup" and args[1] == "7")
    end
    return table.concat(trace, ",")
  "#;
  check_executable_roundtrip(sample)?;
  check(sample, exercise, &[])
}

#[test]
fn keeps_a_nil_declaration_before_iterator_slots() -> Result<()> {
  let sample = r#"
    function WalkNumeric(rows, record)
      Begin()
      if rows then
        local selected
        for index = 1, #rows do
          selected = Choose(rows[index])
          if selected then record(selected) end
        end
      end
    end
    function WalkGeneric(rows, record)
      Begin()
      if rows then
        local selected
        for _, row in ipairs(rows) do
          selected = Choose(row)
          if selected then record(selected) end
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      function Begin() trace[#trace + 1] = "begin" end
      function Choose(row) if row > 0 then return row end end
      local function record(row) trace[#trace + 1] = row end
      WalkNumeric({7, 0, 9}, record)
      WalkGeneric({0, 11, 0, 13}, record)
      WalkGeneric({}, record)
      local result = table.concat(trace, ",")
      assert(result == "begin,7,9,begin,11,13,begin")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_the_nil_group_before_copying_a_value_used_by_a_numeric_loop() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function note(name) trace[#trace + 1] = name end
    local methods = {
      GetParent = function(self) note("parent:" .. self.id); return self.parent end,
      GetIndex = function(self) note("index:" .. self.id); return self.id end,
      GetKind = function(self) note("type:" .. self.id); return self.kind end,
    }
    local function node(id, kind, parent)
      return setmetatable({id = id, kind = kind, parent = parent}, {__index = methods})
    end
    local frame = node(100, "Frame")
    local leaf = node(7, "Item", node(4, "Item", node(2, "Item", frame)))
    local result = Path(leaf)
    assert(#result == 2 and result[1] == 4 and result[2] == 7)
    assert(#Path(frame) == 0)
    return table.concat(trace, ",")
  "#;
  for initializers in [
    "local kind, cursor, parent\ncursor = node",
    "local cursor = node\nlocal kind, parent",
  ] {
    let sample = format!(
      r#"
        function Path(node)
          local path = {{}}
          {initializers}
          for i = 1, 32 do
            parent = cursor:GetParent()
            kind = nil
            if parent then kind = parent:GetKind() end
            if not parent or kind ~= "Item" then break end
            table.insert(path, 1, cursor:GetIndex())
            cursor = parent
          end
          return path
        end
      "#
    );
    check_executable_roundtrip(&sample).with_context(|| initializers)?;
    check(&sample, exercise, &[]).with_context(|| initializers)?;
  }
  Ok(())
}

#[test]
fn keeps_a_nil_declaration_before_multiple_call_results() -> Result<()> {
  let sample = r#"
    function CreateMarker(source)
      Begin()
      local marker
      local x, y, z = source:Coordinates()
      marker = Place(x, y, z)
      return marker, x, y, z
    end
  "#;
  check(
    sample,
    r#"
      local trace, source = {}, {}
      function Begin() trace[#trace + 1] = "begin" end
      function source:Coordinates()
        assert(self == source)
        trace[#trace + 1] = "read"
        return 8, nil, 4, 25
      end
      function Place(x, y, z)
        assert(x == 8 and y == nil and z == 4)
        trace[#trace + 1] = "place"
        return "marker"
      end
      local marker, x, y, z = CreateMarker(source)
      assert(marker == "marker" and x == 8 and y == nil and z == 4)
      local result = table.concat(trace, ",")
      assert(result == "begin,read,place")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn declares_nil_locals_before_assigning_multiple_call_results() -> Result<()> {
  let sample = r#"
    function Read(source, enabled)
      if not enabled then return end
      local marker, x, y, z
      x, y, z = source:Coordinates()
      if x and z then
        marker = source:Place(x, y, z)
      end
      return marker, x, y, z
    end
  "#;
  let exercise = r##"
    local trace, source = {}, {}
    function source:Coordinates()
      trace[#trace + 1] = "read"
      return 8, nil, 4, 25
    end
    function source:Place(x, y, z)
      assert(x == 8 and y == nil and z == 4)
      trace[#trace + 1] = "place"
      return "marker"
    end
    assert(select("#", Read(source, false)) == 0)
    local marker, x, y, z = Read(source, true)
    assert(marker == "marker" and x == 8 and y == nil and z == 4)
    local result = table.concat(trace, ",")
    assert(result == "read,place")
    return result
  "##;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_nil_locals_when_a_call_assigns_only_the_first_one() -> Result<()> {
  let sample = r#"
    function Read(source)
      Begin()
      local value, label
      value = source:Next()
      if value then label = Name(value) end
      return value, label
    end
  "#;
  check(
    sample,
    r#"
      local trace, source = {}, {values = {8, false, 4}}
      function Begin() trace[#trace + 1] = "begin" end
      function source:Next()
        trace[#trace + 1] = "next"
        return table.remove(self.values, 1), "unused"
      end
      function Name(value)
        trace[#trace + 1] = "name"
        return "value" .. value
      end
      local value, label = Read(source)
      assert(value == 8 and label == "value8")
      value, label = Read(source)
      assert(value == false and label == nil)
      value, label = Read(source)
      assert(value == 4 and label == "value4")
      local result = table.concat(trace, ",")
      assert(result == "begin,next,name,begin,next,begin,next,name")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn solver_retains_comparison_result_locals() -> Result<()> {
  let sample = r#"
    function Scan(source, visit)
      local finished = false
      for index, item in ipairs(source.items) do
        local comparison = index == #source.items
        finished = comparison
        visit(item, finished)
      end
      return finished
    end
    function IsAllowed(source)
      local allowed = false
      local data = Fetch(source)
      if not data then return end
      allowed = data.enabled == true or data.score >= 2
      return allowed
    end
  "#;
  let exercise = r#"
    local trace, items = {}, {"first", "last"}
    local source = setmetatable({}, {__index = function(_, key)
      assert(key == "items")
      trace[#trace + 1] = "items"
      return items
    end})
    local function visit(item, finished)
      trace[#trace + 1] = item .. "=" .. tostring(finished)
    end
    assert(Scan(source, visit) == true)
    assert(Scan({items = {}}, visit) == false)
    function Fetch(value) return value end
    assert(IsAllowed({enabled = true, score = 0}) == true)
    assert(IsAllowed({enabled = false, score = 3}) == true)
    assert(IsAllowed({enabled = false, score = 0}) == false)
    assert(IsAllowed(nil) == nil)
    local result = table.concat(trace, ",")
    assert(result == "items,items,first=false,items,last=true")
    return result
  "#;
  check(sample, exercise, &[])?;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  let solved = solve_roundtrip(&chunk, |source| {
    Chunk::decode(&lua.load(source).into_function()?.dump(true))
  })?;
  let source = String::from_utf8(solved.source)?;
  assert!(solved.solved, "{source}");
  compare_executable(&chunk.main, &solved.compiled.main, &source);
  assert_eq!(run(source.as_bytes(), exercise)?, run(&original, exercise)?);
  Ok(())
}

#[test]
fn keeps_call_initializers_separate_from_reused_closure_slots() -> Result<()> {
  let sample = r#"
    local output = {}
    if ReadMode("file") == "on" then
      output.enabled = true
      function output.Report() return "enabled" end
    else
      output.enabled = false
      function output.Report() return "disabled" end
    end
    local function Result(size, done)
      return output.Report() .. ":" .. size .. ":" .. tostring(done)
    end
    function Inspect(source)
      local size, done = 0, false
      size = Measure(source)
      done = Check(source, size)
      return Result(size, done)
    end
  "#;
  let lua = Lua::new();
  let original = lua.load(sample).into_function()?.dump(true);
  let chunk = Chunk::decode(&original)?;
  for mode in ["on", "off"] {
    for level in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
      let mut source = Vec::new();
      reconstruct_with_optimization(&chunk, &mut source, level)?;
      for tested in [&original, &source] {
        let vm = Lua::new();
        vm.load(format!(
          r#"
            function ReadMode(kind) assert(kind == "file"); return "{mode}" end
            function Measure(input) assert(input == "test"); return 4 end
            function Check(input, size) assert(input == "test"); return size == 4 end
          "#
        ))
        .exec()?;
        vm.load(tested).exec()?;
        let result: String = vm.load("return Inspect('test')").eval()?;
        let label = if mode == "on" { "enabled" } else { "disabled" };
        assert_eq!(result, format!("{label}:4:true"));
      }
    }
  }
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_unused_fallback_local_below_a_following_call_frame() -> Result<()> {
  let sample = r#"
    function Preview(key, target)
      local report = Lookup(key) or {}
      local chapters = report.chapters or {}
      local count, total = Totals(key)
      target:SetProgress(count, total)
      return count, total
    end
  "#;
  check(
    sample,
    r#"
      local trace, target = {}, {}
      local function record(event) trace[#trace + 1] = event end
      function Lookup(key)
        record("lookup " .. key)
        if key == "missing" then return nil end
        return setmetatable({}, {__index = function(_, name)
          record("read " .. name)
          if key == "ready" then return {1, 2} end
          return false
        end})
      end
      function Totals(key)
        record("totals " .. key)
        return key == "ready" and 3 or 0, 7
      end
      function target:SetProgress(count, total)
        assert(self == target and total == 7)
        record("progress " .. count)
      end
      local count, total = Preview("ready", target)
      assert(count == 3 and total == 7)
      assert(Preview("empty", target) == 0)
      assert(Preview("missing", target) == 0)
      local result = table.concat(trace, ",")
      assert(result == "lookup ready,read chapters,totals ready,progress 3,lookup empty,read chapters,totals empty,progress 0,lookup missing,totals missing,progress 0")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn folds_a_flat_arithmetic_chain_without_reordering_calls() -> Result<()> {
  let expression = (1..=180)
    .map(|index| format!("term({index})"))
    .collect::<Vec<_>>()
    .join(" + ");
  let sample = format!(
    "function Calculate(term, finish)\n  local result = finish({expression})\n  return result\nend"
  );
  check(
    &sample,
    r#"
      local calls = 0
      local mt = {}
      function mt.__add(left, right)
        return setmetatable({value = (left.value * 19 + right.value) % 4093}, mt)
      end
      local function term(index)
        calls = calls + 1
        assert(index == calls)
        return setmetatable({value = index}, mt), "surplus"
      end
      local function finish(...)
        assert(select('#', ...) == 1)
        return (...).value
      end
      local expected = 1
      for index = 2, 180 do expected = (expected * 19 + index) % 4093 end
      assert(Calculate(term, finish) == expected and calls == 180)
      return tostring(expected)
    "#,
    &[],
  )?;
  check_executable_roundtrip(&sample)
}

#[test]
fn folds_long_concatenations_into_call_arguments() -> Result<()> {
  for count in [25, 42] {
    let message = (1..=count)
      .map(|index| format!("Words.part{index}"))
      .collect::<Vec<_>>()
      .join(" .. ', ' .. ");
    let tail = (1..=count)
      .map(|index| index.to_string())
      .collect::<Vec<_>>()
      .join(", ");
    let sample = format!(
      "function Emit(sink, channel, tag)\n  sink.send(channel.current, tag, {message}, {tail})\nend"
    );
    let exercise = format!(
      r#"
        local trace, parts = {{}}, {{}}
        for i = 1, {count} do parts[i] = tostring(i) end
        Words = setmetatable({{}}, {{__index = function(_, key)
          local i = tonumber(key:sub(5))
          trace[#trace + 1] = key
          return parts[i]
        end}})
        local channel = setmetatable({{}}, {{__index = function(_, key)
          trace[#trace + 1] = key
          return "test"
        end}})
        local sink = setmetatable({{}}, {{__index = function(_, key)
          trace[#trace + 1] = key
          return function(name, tag, message, ...)
            assert(name == "test" and tag == "info" and message == table.concat(parts, ', '))
            assert(select('#', ...) == {count})
            for i = 1, {count} do assert(select(i, ...) == i) end
          end
        end}})
        Emit(sink, channel, "info")
        return table.concat(trace, ',')
      "#
    );
    check_executable_roundtrip(&sample)?;
    check(&sample, &exercise, &[])?;
  }
  Ok(())
}

#[test]
fn arithmetic_updates_keep_the_original_local_declarations() -> Result<()> {
  let sample = r#"
    function Place(view, area)
      if area then
        local width, height = view:GetSize()
        local x, y = 0, 0
        x = area[1] + area[3]
        y = area[2] + area[4] - height
        view:SetAbsolutePosition(x, y)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, view = {}, {}
      local area = setmetatable({}, {__index = function(_, index)
        trace[#trace + 1] = index
        return index * 10
      end})
      function view:GetSize() return 100, 12 end
      function view:SetAbsolutePosition(x, y)
        assert(self == view and x == 40 and y == 48)
      end
      Place(view, nil)
      Place(view, area)
      local result = table.concat(trace, ",")
      assert(result == "1,3,2,4")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_literal_local_updates_on_both_arithmetic_operands() -> Result<()> {
  let sample = r#"
    function Step(again, record)
      while again() do
        local count = 0
        count = count + 1
        local distance = 2
        distance = 7 - distance
        record(count, distance)
      end
    end
  "#;
  check(
    sample,
    r#"
      local count = 0
      Step(function() return count < 2 end, function(left, right)
        assert(left == 1 and right == 5)
        count = count + 1
      end)
      return tostring(count)
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_local_writes_across_a_short_circuit_call() -> Result<()> {
  let sample = r#"
    function Apply(read, allow, calculate, record)
      local count = read()
      local changed = false
      local extra = calculate()
      if allow() >= 1 and extra then
        changed = true
        count = count + extra.amount
        record(count)
      else
        record(count)
      end
      extra = 0
    end
  "#;
  check(
    sample,
    r#"
      local seen = {}
      local function read() return 3 end
      local function extra() return {amount = 5} end
      local function record(value) seen[#seen + 1] = value end
      Apply(read, function() return 1 end, extra, record)
      Apply(read, function() return 0 end, extra, record)
      assert(seen[1] == 8 and seen[2] == 3)
      return table.concat(seen, ',')
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unused_initializers_below_reused_call_slots() -> Result<()> {
  let sample = r#"
    function Split(items, now, record, format)
      for id, state in pairs(items) do
        if state.limit then
          local value = (state.limit or 0) - now()
          local hours, minutes, seconds = 0, 0, 0
          state.id = id
          state.active = true
          hours = math.floor(value / 3600)
          value = value - hours * 3600
          minutes = math.floor(value / 60)
          value = value - minutes * 60
          seconds = math.floor(value)
          record(format(hours, minutes, seconds))
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local state = {limit = 3668.5}
      local time
      Split({entry = state}, function() return 5 end,
            function(value) time = value end, function(...) return table.concat({...}, ':') end)
      assert(state.id == 'entry' and state.active and time == '1:1:3')
      return time
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn splits_merged_nil_initializers_across_a_capture_scope() -> Result<()> {
  let sample = r#"
    function MakeCounter(initial)
      local function readDefault() return initial end
      local update
      do
        local total
        local function reset() total = readDefault() end
        reset()
        update = function(step)
          if step then total = total + step else reset() end
          return total
        end
      end
      return {update = update, readDefault = readDefault}
    end
  "#;
  check(
    sample,
    r#"
      local first, second = MakeCounter(10), MakeCounter(20)
      assert(first.readDefault() == 10 and second.readDefault() == 20)
      assert(first.update(3) == 13 and second.update(2) == 22)
      assert(first.update() == 10 and second.update(1) == 23)
      return first.update(4) .. "/" .. second.update()
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unused_nil_bindings_below_table_stores() -> Result<()> {
  let sample = r#"
    function Install()
      Begin()
      local mode = 7
      local result, unused
      Registry.entries = {ready = true}
      Finish()
      function Registry.Write(value) result = value end
      function Registry.Read() return result end
    end
    function Reset()
      Begin()
      local previous, unused
      Entries = nil
      Entries = {reset = true}
      function Entries.Read() return previous end
    end
    function Build()
      Begin()
      local previous, unused
      Entries = {}
      function Entries.Read() return previous end
    end
    function Replace()
      Begin()
      First, Second, Published = nil, nil, {7}
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      function Begin() trace[#trace + 1] = "begin" end
      function Finish() trace[#trace + 1] = "finish" end
      Registry = {}
      Install()
      assert(Registry.entries.ready and Registry.Read() == nil)
      Registry.Write("saved")
      assert(Registry.Read() == "saved")
      local stores = {}
      setmetatable(_G, {__newindex = function(env, key, value)
        stores[#stores + 1] = key .. "=" .. type(value)
        rawset(env, key, value)
      end})
      Reset()
      assert(Entries.reset and Entries.Read() == nil)
      Entries = nil
      Build()
      assert(Entries.reset == nil and Entries.Read() == nil)
      Replace()
      assert(Published[1] == 7 and First == nil and Second == nil)
      assert(table.concat(stores, ",") == "Entries=nil,Entries=table,Entries=table,Published=table,Second=nil,First=nil")
      assert(table.concat(trace, ",") == "begin,finish,begin,begin,begin")
      return table.concat(trace, ",")
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_nil_locals_outside_a_repeated_call_inside_an_iterator() -> Result<()> {
  let sample = r#"
    function Collect(count, choose, accept)
      local results = {}
      for index = 1, count do
        local done = false
        local tries = 0
        local x, y
        repeat
          x, y = choose(index)
          tries = tries + 1
          if accept(x, y) then
            results[#results + 1] = {x, y}
            done = true
          end
        until done or tries >= 3
      end
      return results
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      local function choose(index)
        calls[index] = (calls[index] or 0) + 1
        return index, calls[index]
      end
      local results = Collect(3, choose, function(x, y)
        return x < 3 and x == y
      end)
      assert(#results == 2)
      assert(results[1][1] == 1 and results[1][2] == 1)
      assert(results[2][1] == 2 and results[2][2] == 2)
      assert(table.concat(calls, ",") == "1,2,3")
      return table.concat(calls, ",")
    "#,
    &[" = nil\n    repeat"],
  )
}

#[test]
fn keeps_scalar_declarations_before_multiple_call_results() -> Result<()> {
  let sample = r#"
    function Reposition(window, rect, width, height)
      if rect then
        window:SetPos(rect[1], rect[2])
      else
        local x, y = 0, 0
        local clientWidth, clientHeight = ScreenSize()
        x = clientWidth - width
        y = (clientHeight - height) / 2
        window:SetPos(x, y)
      end
      window:AlignPosition()
    end
  "#;
  check(
    sample,
    r#"
      local reads, positions = 0, {}
      local window = {}
      function ScreenSize() reads = reads + 1; return 720, 500 end
      function window:SetPos(x, y)
        assert(self == window)
        positions[#positions + 1] = x .. "/" .. y
      end
      function window:AlignPosition() positions[#positions + 1] = "clamp" end
      Reposition(window, {10, 20}, 280, 140)
      assert(reads == 0)
      Reposition(window, nil, 280, 140)
      assert(reads == 1)
      local result = table.concat(positions, ",")
      assert(result == "10/20,clamp,440/180,clamp")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_nil_declaration_before_a_conditional_call_result() -> Result<()> {
  let sample = r#"
    function Visit(id)
      local member = CurrentMember()
      if member and id == member.entryId then
        local view = member.GetView()
        local frame
        if Accept(view.areaId) then
          frame = FindWindow()
          if not frame then frame = OpenPanelView() end
          frame:Show()
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, map, opened = {}, 1, nil
      local frame = {}
      function frame:Show()
        assert(self == frame)
        trace[#trace + 1] = "show"
      end
      function CurrentMember()
        return {entryId = 5, GetView = function() return {areaId = map} end}
      end
      function Accept(id) return id == 2 end
      function FindWindow()
        trace[#trace + 1] = "find"
        return opened
      end
      function OpenPanelView()
        trace[#trace + 1] = "open"
        opened = frame
        return frame
      end
      Visit(6)
      Visit(5)
      map = 2
      Visit(5)
      Visit(5)
      local result = table.concat(trace, ",")
      assert(result == "find,open,show,find,show")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_nil_declaration_below_a_branch_local_call_result() -> Result<()> {
  let sample = r#"
    function Visit(request)
      local allowed = request.canOpen()
      local reserved
      if allowed == 1 then
        local frame = request.open()
        if not frame then return "missing" end
        request.track(frame.id)
        return frame.id
      end
      return "denied"
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local request = {
        canOpen = function() return 1 end,
        open = function() return {id = 42} end,
        track = function(id) assert(id == 42); calls = calls + 1 end,
      }
      assert(Visit(request) == 42 and calls == 1)
      request.open = function() return nil end
      assert(Visit(request) == "missing" and calls == 1)
      request.canOpen = function() return 0 end
      request.open = function() error("unexpected open") end
      assert(Visit(request) == "denied" and calls == 1)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unread_fallbacks_below_adjacent_value_frames() -> Result<()> {
  let sample = r#"
    function Inspect(owner)
      local unused = owner.saved or {}
      local first = owner.first
      local second = owner.second
      local third = owner.third
      Record(third)
      return first, second
    end

    local settings
    function InstallSettings(value) settings = value end
    function InspectSettings(owner)
      local unused = settings.saved or {}
      local first = settings.first
      local second = owner.second
      local third = owner.third
      Record(third)
      return first, second
    end
  "#;
  let exercise = r#"
    local trace = {}
    local data = {first = "first", second = "second", third = "third"}
    local function note(value) trace[#trace + 1] = value end
    local owner = setmetatable({}, {__index = function(_, key)
      note("read " .. key)
      return data[key]
    end})
    Record = note
    InstallSettings(owner)
    local function probe()
      for _, inspect in ipairs({Inspect, InspectSettings}) do
        local a, b = inspect(owner)
        assert(a == "first" and b == "second")
      end
    end
    probe()
    data.saved = {}
    probe()
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[" or {}"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unread_initializers_below_computed_conditions() -> Result<()> {
  let sample = r#"
    function LengthGuard(items, send)
      local unused = 11
      if #items > 0 then send(items[1]) end
    end

    function ArithmeticGuard(a, b, send)
      local unused = 13
      if a + b > 0 then send(a) end
    end
  "#;
  let reused = r#"
    function ReusedFrame(items, send)
      do local unused = 17 end
      if #items > 0 then send(items[1]) end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = tostring(value) end
    local values = setmetatable({"first"}, {__index = function(_, key) note(key) end})
    for _, invoke in ipairs({LengthGuard, ReusedFrame}) do
      invoke({}, note)
      invoke(values, note)
    end
    local operand = setmetatable({}, {
      __add = function(_, limit) note("add " .. limit); return limit end,
    })
    ArithmeticGuard(operand, 0, note)
    ArithmeticGuard(operand, -1, note)
    ArithmeticGuard(operand, 1, function(value) assert(value == operand); note("sent") end)
    return table.concat(trace, ",")
  "#;
  check(&format!("{sample}{reused}"), exercise, &["#"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_initializers_before_direct_local_reassignments() -> Result<()> {
  let sample = r#"
    function Draw(style, widget)
      local texture, frame = "", -1
      texture = style.texture
      frame = style.frame
      local image = widget:Lookup("Image")
      if texture ~= "" and frame ~= -1 then
        image:SelectFrame(texture, frame)
      end
    end
  "#;
  let exercise = r#"
    local trace = {}
    local data = {texture = "icons", frame = 12}
    local style = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return data[key]
    end})
    local panel = {Lookup = function(_, name)
      trace[#trace + 1] = name
      return {SelectFrame = function(_, texture, frame)
        trace[#trace + 1] = texture .. " " .. frame
      end}
    end}
    Draw(style, panel)
    data.frame = -1
    Draw(style, panel)
    data.texture = ""
    data.frame = 0
    Draw(style, panel)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_local_updates_before_a_lower_arithmetic_destination() -> Result<()> {
  let sample = r#"
    function Volume(state, candidate, enabled)
      local adjusted = 0
      do
        local spare = 0
        if candidate and enabled then
          if state.start < 0 then
            spare = candidate
            spare = spare * (1 - state.scale * spare / state.factor * (state.scale * spare / state.factor))
            adjusted = spare - state.start
          else
            adjusted = candidate
          end
        end
      end
      return adjusted
    end

    function ExpressionOnly(state, candidate, enabled)
      local adjusted = 0
      if candidate and enabled then
        adjusted = candidate * (1 - state.scale * candidate / state.factor * (state.scale * candidate / state.factor)) - state.start
      end
      return adjusted
    end
  "#;
  let exercise = r#"
    local trace = {}
    local fields = {start = -2, scale = 1, factor = 8}
    local state = setmetatable({}, {__index = function(_, key)
      trace[#trace + 1] = key
      return fields[key]
    end})
    assert(Volume(state, 2, true) == 3.875)
    assert(ExpressionOnly(state, 2, true) == 3.875)
    assert(Volume(state, nil, true) == 0)
    assert(ExpressionOnly(state, 2, false) == 0)
    fields.start = 1
    assert(Volume(state, 2, true) == 2)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_the_frame_when_a_guard_jumps_past_an_else_arm() -> Result<()> {
  let sample = r#"
    function Measure(state, delta, time, active, emit)
      if active == 1 then
        local goal = state.start + delta
        local spare = 0
        if delta and time then
          state.speed, state.value = delta / (time * 0.125), state.value + 1
          if goal > 0 then
            spare = delta
            emit(spare)
          end
          emit(state.value)
        end
      else
        emit(active)
      end
      return state.value
    end
  "#;
  let exercise = r#"
    local trace = {}
    local fields = {start = -1, value = 7}
    local state = setmetatable({}, {
      __index = function(_, key)
        trace[#trace + 1] = "read " .. key
        return fields[key]
      end,
      __newindex = function(_, key, value)
        trace[#trace + 1] = "write " .. key .. " " .. value
        fields[key] = value
      end,
    })
    local function emit(value) trace[#trace + 1] = "emit " .. value end
    assert(Measure(state, 2, 4, 1, emit) == 8 and fields.speed == 4)
    assert(Measure(state, 2, nil, 1, emit) == 8)
    assert(Measure(state, 2, 4, 0, emit) == 8)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn ends_computed_local_scopes_before_operand_slots_are_reused() -> Result<()> {
  let sample = r#"
    function ReleaseBoth(state, delta, time, emit)
      do
        local goal = state.start + delta
        local spare = 0
        if delta and time then
          state.speed, state.value = delta / (time * 0.125), state.value + 1
          if goal > 0 then
            spare = delta
            emit(spare)
          end
        end
      end
      return state.value
    end

    function ReleaseOne(state, delta, time, emit)
      local goal = state.start + delta
      do
        local spare = 0
        if delta and time then
          state.speed, state.value = delta / (time * 0.125), state.value + 1
          if goal > 0 then
            spare = delta
            emit(spare)
          end
        end
      end
      return goal + state.value
    end

    function KeepBoth(state, delta, time, emit)
      local goal = state.start + delta
      local spare = 0
      if delta and time then
        state.speed, state.value = delta / (time * 0.125), state.value + 1
        if goal > 0 then
          spare = delta
          emit(spare)
        end
      end
      return goal + state.value + spare
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function state()
      local fields = {start = -1, value = 7}
      return setmetatable({}, {
        __index = function(_, key)
          trace[#trace + 1] = "read " .. key
          return fields[key]
        end,
        __newindex = function(_, key, value)
          trace[#trace + 1] = "write " .. key .. " " .. value
          fields[key] = value
        end,
      })
    end
    local function emit(value) trace[#trace + 1] = "emit " .. value end
    assert(ReleaseBoth(state(), 2, 4, emit) == 8)
    assert(ReleaseOne(state(), 2, 4, emit) == 9)
    assert(KeepBoth(state(), 2, 4, emit) == 11)
    assert(ReleaseOne(state(), -2, nil, emit) == 4)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_short_circuit_values_inside_parallel_stores() -> Result<()> {
  let sample = r#"
    function Assign(out, incoming)
      out.id, out.name = incoming.id, incoming.preferred or incoming.fallback
      Observe(out.id, out.name)
    end

    function KeepSnapshot(out, incoming)
      local id = incoming.id
      out.name = incoming.preferred or incoming.fallback
      out.id = id
      Observe(id, out.name)
      return id
    end

    function Nested(out, incoming, enabled)
      out.id, out.name = incoming.id, enabled and incoming.preferred or incoming.fallback
      Observe(out.id, out.name)
    end

    function CopyToLocal(out, incoming)
      local id
      id, out.name = incoming.id, incoming.preferred and false
      Observe(id, out.name)
      return id, out.name
    end

    function CopyToField(out, incoming)
      local name
      out.id, name = incoming.id, incoming.preferred or incoming.fallback
      Observe(out.id, name)
      return name
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(message) trace[#trace + 1] = message end
    function Observe(id, name)
      note("observe " .. id .. " " .. tostring(name))
    end
    local function inputs(preferred)
      local input = {id = 17, preferred = preferred, fallback = "fallback"}
      local output = {}
      return setmetatable({}, {
        __index = function(_, key)
          note("out " .. key)
          return output[key]
        end,
        __newindex = function(_, key, value)
          note("write " .. key .. " " .. tostring(value))
          if key == "name" then input.id = 29 end
          output[key] = value
        end,
      }), setmetatable({}, {__index = function(_, key)
        note("input " .. key)
        return input[key]
      end}), output
    end
    local out, incoming, values = inputs("preferred")
    Assign(out, incoming)
    assert(values.id == 17 and values.name == "preferred")
    out, incoming, values = inputs(false)
    assert(KeepSnapshot(out, incoming) == 17 and values.name == "fallback")
    out, incoming, values = inputs("preferred")
    Nested(out, incoming, false)
    assert(values.id == 17 and values.name == "fallback")
    out, incoming, values = inputs(nil)
    Nested(out, incoming, true)
    assert(values.id == 17 and values.name == "fallback")
    out, incoming = inputs("preferred")
    local id, name = CopyToLocal(out, incoming)
    assert(id == 17 and name == false)
    out, incoming, values = inputs(false)
    assert(CopyToField(out, incoming) == "fallback" and values.id == 17)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_branch_results_when_the_next_operand_frame_is_higher() -> Result<()> {
  let sample = r#"
    function Retained(out, get, api, key)
      local list = get()
      local present = list and #list > 0
      out.present = present
      out.count = api.Count(key)
      Observe(out.present, out.count)
    end

    function Temporary(out, get, api, key)
      local list = get()
      out.present = list and #list > 0
      out.count = api.Count(key)
      Observe(out.present, out.count)
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(message) trace[#trace + 1] = message end
    for _, input in ipairs({
      {expected = nil},
      {list = false, expected = false},
      {list = {}, expected = false},
      {list = {"rule"}, expected = true},
    }) do
      for _, write in ipairs({Retained, Temporary}) do
        local values = {}
        local out = setmetatable({}, {
          __index = function(_, key)
            note("read " .. key)
            return values[key]
          end,
          __newindex = function(_, key, value)
            note("write " .. key .. " " .. tostring(value))
            values[key] = value
          end,
        })
        local api = {Count = function(key)
          assert(key == "item" and values.present == input.expected)
          note("count " .. key)
          return 21
        end}
        function Observe(result, count)
          assert(result == input.expected and count == 21)
          note("observe " .. tostring(result))
        end
        write(out, function() note("get"); return input.list end, api, "item")
      end
    end
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_nil_declaration_before_a_returning_target_guard() -> Result<()> {
  let sample = r#"
    function Choose(actor)
      local target = actor.getTarget()
      local kind
      if not target then return end
      if IsMember(target.entryId) then
        kind = TARGET.MEMBER
      else
        kind = TARGET.PEER
      end
    end
  "#;
  check(
    sample,
    r#"
      local seen = {}
      TARGET = setmetatable({}, {__index = function(_, key)
        seen[#seen + 1] = key
        return #seen
      end})
      function IsMember(id) return id == 2 end
      Choose({getTarget = function() end})
      Choose({getTarget = function() return {entryId = 2} end})
      Choose({getTarget = function() return {entryId = 3} end})
      local result = table.concat(seen, ",")
      assert(result == "MEMBER,PEER")
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn folds_a_method_receiver_before_scoping_a_captured_entry() -> Result<()> {
  let sample = r#"
    function BuildEntry(handle, box, kind, id, name)
      if kind > 0 and id > 0 then
        local info = ReadEntryInfo(kind, id)
        local appended = handle:AppendEntry(box)
        function appended.Activate()
          local selected = appended:Lookup(name)
          if selected then
            RecordItem(selected.ID)
          end
        end
        local item = appended:Lookup(name)
        function item.Refresh()
          PlayAnnouncement(this:GetParent())
        end
        UpdateBox(item, nil, kind, id)
        return appended
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(label, id) trace[#trace + 1] = label .. id end
      function ReadEntryInfo(kind, id) assert(kind == 17); record("info", id) end
      function RecordItem(id) record("select", id) end
      function PlayAnnouncement(appended) record("refresh", appended.ID) end
      function UpdateBox(item, pad, kind, id)
        assert(item.ID == id and pad == nil and kind == 17)
        record("update", id)
      end
      local handle = {}
      function handle:AppendEntry(box)
        assert(self == handle)
        local appended = {ID = box.ID}
        function appended:Lookup(name) assert(name == box.name); return box end
        function box:GetParent() return appended end
        record("append", box.ID)
        return appended
      end
      local one = {ID = 1, name = "first"}
      local two = {ID = 2, name = "second"}
      assert(BuildEntry(handle, one, 17, 0, one.name) == nil)
      local a = BuildEntry(handle, one, 17, one.ID, one.name)
      local b = BuildEntry(handle, two, 17, two.ID, two.name)
      b.Activate()
      a.Activate()
      this = one
      one.Refresh()
      assert(table.concat(trace, ",") == "info1,append1,update1,info2,append2,update2,select2,select1,refresh1")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_comparison_local_before_updating_an_older_slot() -> Result<()> {
  let sample = r#"
    function Update(member, zone, total)
      local info = Slot.Fetch(zone)
      local count = info.Count
      if count > 0 then
        total = total + 10
        member.PublishNotice(ReadLabel(17, 97))
        HomeAddPersonActive(member, 10)
      end
      return total
    end
    function UpdateInline(member, zone, total)
      local info = Slot.Fetch(zone)
      if info.Count > 0 then
        total = total + 10
        member.PublishNotice(ReadLabel(17, 97))
        HomeAddPersonActive(member, 10)
      end
      return total
    end
  "#;
  check(
    sample,
    r#"
      local trace, count = {}, 0
      local function record(value) trace[#trace + 1] = value end
      Slot = {Fetch = function(zone)
        assert(zone == "hall")
        record("fetch")
        return setmetatable({}, {__index = function(_, key)
          assert(key == "Count")
          record("count")
          return count
        end})
      end}
      local member = {PublishNotice = function(text, extra)
        assert(text == "activity" and extra == 97)
        record("notice")
      end}
      function ReadLabel(group, id)
        assert(group == 17 and id == 97)
        record("editor")
        return "activity", id
      end
      function HomeAddPersonActive(actor, amount)
        assert(actor == member and amount == 10)
        record("activity")
      end
      assert(Update(member, "hall", 7) == 7 and UpdateInline(member, "hall", 7) == 7)
      assert(table.concat(trace, ",") == "fetch,count,fetch,count")
      trace, count = {}, 1
      assert(Update(member, "hall", 7) == 17 and UpdateInline(member, "hall", 20) == 30)
      assert(table.concat(trace, ",") == "fetch,count,editor,notice,activity,fetch,count,editor,notice,activity")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn folds_report_lookup_arguments_before_scoping_the_captured_label() -> Result<()> {
  let sample = r#"
    function ConfigureReportMenu(state)
      function ShowReport(notification)
        local item = state.list[notification.index]
        if item.kind == "FOLLOW" then
          local profile = state.ProfileFromDocument(item, notification.sender)
          local author = Social.DisplayName(profile)
          PopupMenu({{label = Labels.REPORT, callback = function()
            ReportMember(author, "")
          end}})
          return
        end
        PopupMenu({{label = Labels.REPORT_COMMENT, callback = function()
          ReportComment(state.CommentKey(item))
        end}})
      end
    end
  "#;
  check(
    sample,
    r#"
      local menus, trace = {}, {}
      Labels = {REPORT = "member", REPORT_COMMENT = "comment"}
      Social = {DisplayName = function(profile)
        trace[#trace + 1] = "label"
        return profile.display
      end}
      function PopupMenu(items) menus[#menus + 1] = items[1] end
      function ReportMember(author, note)
        assert(note == "")
        trace[#trace + 1] = author
      end
      function ReportComment(key) trace[#trace + 1] = key end
      local first, second = {kind = "FOLLOW"}, {kind = "COMMENT", key = "Bo's comment"}
      ConfigureReportMenu({
        list = {first, second},
        ProfileFromDocument = function(item, sender)
          assert(item == first and sender == "Ari")
          trace[#trace + 1] = "profile"
          return {display = sender}
        end,
        CommentKey = function(item) assert(item == second); return item.key end,
      })
      ShowReport({index = 1, sender = "Ari"})
      ShowReport({index = 2, sender = "Bo"})
      assert(menus[1].label == "member" and menus[2].label == "comment")
      menus[2].callback()
      menus[1].callback()
      assert(table.concat(trace, ",") == "profile,label,Bo's comment,Ari")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_assigned_receiver_for_a_field_written_by_a_later_call() -> Result<()> {
  let sample = r#"
    function UpdateMarker(member, id)
      local marker = member.GetMarker(id)
      if not marker then
        member.AddMarker(id)
        marker = member.GetMarker(id)
        marker.timestamp = CurrentTime()
        return
      end
      AuditMarker(marker.timestamp)
    end
    function UpdateInline(member, id)
      member.GetMarker(id).timestamp = CurrentTime()
    end
  "#;
  check(
    sample,
    r#"
      local marker, trace = nil, {}
      local member = {
        GetMarker = function(id) assert(id == 17); trace[#trace + 1] = "get"; return marker end,
        AddMarker = function(id) assert(id == 17); trace[#trace + 1] = "add"; marker = {} end,
      }
      function CurrentTime() trace[#trace + 1] = "time"; return 47 end
      function AuditMarker(value) assert(value == 47); trace[#trace + 1] = "audit" end
      UpdateMarker(member, 17)
      UpdateMarker(member, 17)
      UpdateInline(member, 17)
      assert(marker.timestamp == 47)
      assert(table.concat(trace, ",") == "get,add,get,time,get,audit,get,time")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_the_lookup_local_reassigned_in_nested_arms() -> Result<()> {
  let sample = r#"
    function EnsureLoaded(host, home)
      local child = host:Lookup("SidePanel")
      if not child then
        if home then
          local temporary = Desktop.OpenPanelView("Home")
          child = temporary:Lookup("SidePanel")
          child:AttachTo(host)
          Desktop.ClosePanelView("Home")
        else
          local temporary = Desktop.OpenPanelView("Talk")
          child = temporary:Lookup("SidePanel")
          child:AttachTo(host)
          Desktop.ClosePanelView("Talk")
        end
      end
      host:Show()
    end
  "#;
  check(
    sample,
    r#"
      local trace, host = {}, {}
      function host:Lookup(name) assert(name == "SidePanel"); return self.child end
      function host:Show() trace[#trace + 1] = "show" end
      Desktop = {
        OpenPanelView = function(name)
          trace[#trace + 1] = "open " .. name
          return {Lookup = function(_, key)
            assert(key == "SidePanel")
            return {AttachTo = function(self, target)
              assert(target == host)
              target.child = self
              trace[#trace + 1] = "attach " .. name
            end}
          end}
        end,
        ClosePanelView = function(name)
          assert(host.child)
          trace[#trace + 1] = "close " .. name
        end,
      }
      EnsureLoaded(host, true)
      EnsureLoaded(host, false)
      host.child = nil
      EnsureLoaded(host, false)
      assert(table.concat(trace, ",") == "open Home,attach Home,close Home,show,show,open Talk,attach Talk,close Talk,show")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_comparison_result_below_the_disjunction_arm() -> Result<()> {
  let sample = r#"
    function SetState(state)
      function Update(rows, cursor)
        local merged = state.Merge(rows)
        if merged < 1 or not cursor then
          state.cursor = nil
          state.more = false
        else
          state.cursor = cursor
          state.more = true
        end
      end
      function Inline(rows, cursor)
        if state.Merge(rows) < 1 or not cursor then
          state.cursor = nil
        else
          state.cursor = cursor
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local fields = {Merge = function(rows)
        trace[#trace + 1] = "merge"
        return #rows
      end}
      local state = setmetatable({}, {__index = fields, __newindex = function(_, key, value)
        trace[#trace + 1] = key
        fields[key] = value
      end})
      SetState(state)
      Update({}, "hidden")
      assert(fields.cursor == nil and fields.more == false)
      Update({1}, "next")
      assert(fields.cursor == "next" and fields.more == true)
      Update({1})
      assert(fields.cursor == nil and fields.more == false)
      Inline({1}, "inline")
      assert(fields.cursor == "inline")
      assert(table.concat(trace, ",") == "merge,cursor,more,merge,cursor,more,merge,cursor,more,merge,cursor")
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_guard_call_result_before_a_branch_local() -> Result<()> {
  let sample = r#"
    function Paint(window)
      local name = window:GetName()
      if name == "Label" then
        local color = window.color
        window:SetColor(color[1], color[2], color[3])
      end
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local selected = "Label"
      local window = {color = {64, 128, 255}}
      function window:GetName() assert(self == window); return selected end
      function window:SetColor(r, g, b)
        assert(self == window and r == 64 and g == 128 and b == 255)
        calls = calls + 1
      end
      Paint(window)
      selected = "Other"
      Paint(window)
      assert(calls == 1)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_returning_guard_result_before_the_next_local() -> Result<()> {
  let sample = r#"
    function UpdateLabel(window)
      local member = GetActiveMember()
      if not member then return end
      local label = Text.WAITING
      window:SetText(label)
    end
  "#;
  check(
    sample,
    r#"
      local member, calls = nil, 0
      Text = {WAITING = "Waiting"}
      function GetActiveMember() return member end
      local window = {}
      function window:SetText(text)
        assert(self == window and text == "Waiting")
        calls = calls + 1
      end
      UpdateLabel(window)
      member = {}
      UpdateLabel(window)
      assert(calls == 1)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_guard_locals_below_prepared_comparisons_and_stores() -> Result<()> {
  let sample = r#"
    function Press()
      local key = MessageKey()
      local name = KeyName(key)
      if name == "Close" then
        if Window.kind == WindowKind.Message then
          ClosePanelView(WindowKind.Message)
        end
        return 1
      end
    end

    function ChangeScore(profile)
      local allowed = profile.GetSelection()
      if not allowed then return end
      profile.score = profile.score + 1
      if profile.GetRank() == 1 then
        profile.score = profile.score + 3
      end
    end

    function SaveScore(profile, names, saved)
      local allowed = profile.GetSelection()
      if allowed then
        saved[names.current] = profile.score + 1
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      local keyName = "Close"
      function MessageKey() record("key"); return 7 end
      function KeyName(key) assert(key == 7); record("name"); return keyName end
      Window = setmetatable({}, {__index = function(_, key) record(key); return 9 end})
      WindowKind = setmetatable({}, {__index = function(_, key) record(key); return 9 end})
      function ClosePanelView(kind) assert(kind == 9); record("close") end
      assert(Press() == 1)
      keyName = "Other"
      assert(Press() == nil)

      local function profile(allowed)
        local fields = {score = 0}
        function fields.GetSelection() record("selection"); return allowed end
        function fields.GetRank() record("rank"); return 1 end
        return setmetatable({}, {
          __index = function(_, key)
            if key == "score" then record("read") end
            return fields[key]
          end,
          __newindex = function(_, key, value)
            record("set " .. value)
            fields[key] = value
          end,
        }), fields
      end
      local first, ari = profile("selected")
      local second, bo = profile(false)
      local names = setmetatable({}, {__index = function(_, key) record(key); return "Ari" end})
      local saved = {}
      ChangeScore(first)
      ChangeScore(second)
      SaveScore(first, names, saved)
      SaveScore(second, names, saved)
      assert(ari.score == 4 and bo.score == 0 and saved.Ari == 5)
      local actual = table.concat(trace, ",")
      assert(actual == "key,name,kind,Message,Message,close,key,name,selection,read,set 1,rank,read,set 4,selection,selection,current,read,selection", actual)
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_guard_results_before_parallel_and_conditional_calls() -> Result<()> {
  let sample = r#"
    function ChooseLimit(actor)
      local color = 10
      local measure = ReadMeasure(actor)
      if measure >= 90 then color = 30 end
      local current, maximum = ReadLimits(actor)
      if current and maximum then
        Record(actor, color, current / maximum)
      end
      return color
    end

    function ChooseAndReport(actor)
      local color = 10
      local measure = ReadMeasure(actor)
      if measure >= 90 then color = 30 end
      if CanReport(actor) then Record(actor, color) end
      Finish(actor)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(entry) trace[#trace + 1] = entry end
      function ReadMeasure(actor)
        record(actor .. ':measure')
        return actor == 'Ari' and 90 or 15
      end
      function ReadLimits(actor)
        record(actor .. ':limits')
        if actor == 'Ari' then return 5, 100 end
        return nil, 100
      end
      function CanReport(actor)
        record(actor .. ':report?')
        return actor == 'Ari'
      end
      function Record(actor, color, ratio)
        assert(color == 30 and (ratio == nil or ratio == 0.05))
        record(actor .. ':record ' .. color)
      end
      function Finish(actor) record(actor .. ':finish') end
      assert(ChooseLimit('Ari') == 30 and ChooseLimit('Bo') == 10)
      assert(select('#', ChooseAndReport('Ari')) == 0)
      assert(select('#', ChooseAndReport('Bo')) == 0)
      return table.concat(trace, ',')
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_guard_locals_before_later_returns_and_constructor_inputs() -> Result<()> {
  let sample = r#"
    function ReadTimedValue(member, data)
      local limit = 0
      local total = member.total
      local days = member.days
      local cutoff = GetCutoff()
      local hour = GetHour()
      if hour < 7 then cutoff = cutoff - 86400 end
      if total > 0 then data.total = total end
      if days < cutoff then
        limit = 1
      else
        data.total = cutoff
      end
      return limit, cutoff, data
    end

    function CopyBeforeConstructor(data)
      local resultValue = data.resultValue
      local originalValue = resultValue
      local result = { amounts = {originalValue} }
      if resultValue > 0 then resultValue = 1 end
      return resultValue, result
    end
  "#;
  check(
    sample,
    r#"
      local hour = 6
      local trace = {}
      function GetCutoff()
        trace[#trace + 1] = 'cutoff'
        return 200000
      end
      function GetHour()
        trace[#trace + 1] = 'hour'
        return hour
      end
      local a, b = {}, {}
      local limit, cutoff, result = ReadTimedValue({total=3, days=113601}, a)
      assert(limit == 0 and cutoff == 113600 and result == a and a.total == cutoff)
      hour = 13
      limit, cutoff, result = ReadTimedValue({total=9, days=100}, b)
      assert(limit == 1 and cutoff == 200000 and result == b and b.total == 9)

      local data = setmetatable({}, {__index = function(_, key)
        assert(key == 'resultValue')
        trace[#trace + 1] = 'resultValue'
        return 12
      end})
      local resultValue, copy = CopyBeforeConstructor(data)
      assert(resultValue == 1 and copy.amounts[1] == 12)
      local none, empty = CopyBeforeConstructor{resultValue=0}
      assert(none == 0 and empty.amounts[1] == 0)
      return table.concat(trace, ',')
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_call_result_reserved_until_the_allocation_after_a_guard() -> Result<()> {
  let sample = r#"
    function ReviveDeadline(member, control)
      local protected = member.protected
      do
        local rank = Rank(member)
        if rank >= 3 then
          if protected then
            control.byMember = true
            control.altar = true
          else
            control.byMember = false
            control.altar = false
          end
        else
          control.byMember = true
          control.altar = true
        end
        if control.frames <= 0 then
          control.deadline = 0
        else
          control.deadline = Now() + control.frames
        end
      end
      return control
    end

    function DirectDeadline(member, control)
      if Rank(member) >= 3 then control.altar = false else control.altar = true end
      if control.frames <= 0 then control.deadline = 0 else control.deadline = Now() + control.frames end
      return control
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function note(event) trace[#trace + 1] = event end
      function Rank(member) note('rank'); return member.rank end
      function Now() note('now'); return 100 end
      local function control(frames)
        return setmetatable({}, {__index = function(_, name)
          assert(name == 'frames'); note('frames'); return frames
        end})
      end
      local ari = ReviveDeadline({rank = 3, protected = true}, control(0))
      assert(ari.byMember and ari.altar and ari.deadline == 0)
      local bo = ReviveDeadline({rank = 3, protected = false}, control(32))
      assert(not bo.byMember and not bo.altar and bo.deadline == 132)
      local other = DirectDeadline({rank = 2}, control(12))
      assert(other.altar and other.deadline == 112)
      local result = table.concat(trace, ',')
      assert(result == 'rank,frames,rank,frames,now,frames,rank,frames,now,frames')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_unused_scalars_that_reserve_slots_across_guards() -> Result<()> {
  let sample = r#"
    function Choose(preferred, alternate, result)
      if preferred then
        result.kind = preferred.kind
      else
        local flag = false
        if alternate then
          local view = alternate.GetView()
          if Check(view) then
            result.kind = 'accepted'
          else
            result.kind = 'rejected'
          end
        end
      end
      return result
    end

    function ChooseAndKeepFlag(result, option)
      local flag = false
      if option then
        if option.accept then
          result.kind = 'accepted'
          flag = true
          result.allowed = true
        else
          result.allowed = false
        end
      end
      result.trace = ReadTrace()
      return result
    end
  "#;
  check(
    sample,
    r#"
      local trace, allow = {}, true
      local view = {}
      local function record(message) trace[#trace + 1] = message end
      local alternate = {GetView = function() record('view'); return view end}
      function Check(value) assert(value == view); record('check'); return allow end
      function ReadTrace() record('trace'); return #trace end
      local chosen = Choose({kind = 'preferred'}, alternate, {})
      assert(chosen.kind == 'preferred' and #trace == 0)
      assert(Choose(nil, nil, {}).kind == nil and #trace == 0)
      assert(Choose(nil, alternate, {}).kind == 'accepted')
      allow = false
      assert(Choose(nil, alternate, {}).kind == 'rejected')

      local writes = setmetatable({}, {__newindex = function(_, key, value) record(key .. '=' .. tostring(value)) end})
      assert(ChooseAndKeepFlag(writes, {accept = true}) == writes)
      assert(ChooseAndKeepFlag(writes, {accept = false}) == writes)
      assert(ChooseAndKeepFlag(writes, nil) == writes)
      local result = table.concat(trace, ',')
      assert(result == 'view,check,view,check,kind=accepted,allowed=true,trace,trace=7,allowed=false,trace,trace=10,trace,trace=12')
      return result
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_guard_slot_before_an_effectful_branch_call() -> Result<()> {
  let sample = r#"
    local callbacks = {}
    function callbacks.refresh(window)
      assert(window.active or window.allowRefresh)
      window.calls = window.calls + 1
    end
    function Hover(window)
      local name = window:GetName()
      if name == "ResultValue" then
        window.active = true
        callbacks.refresh(window)
      end
    end
    function Inline(window)
      if window:GetName() == "ResultValue" then
        window.active = true
        callbacks.refresh(window)
      end
    end
    function After(window)
      local name = window:GetName()
      if not name then return end
      callbacks.refresh(window)
    end
  "#;
  check(
    sample,
    r#"
      for _, check in ipairs({Hover, Inline}) do
        local window = {calls = 0, name = "Other"}
        function window:GetName() return self.name end
        check(window)
        assert(window.active == nil and window.calls == 0)
        window.name = "ResultValue"
        check(window)
        assert(window.active == true and window.calls == 1)
      end
      local window = {calls = 0, allowRefresh = true}
      function window:GetName() return self.name end
      After(window)
      assert(window.calls == 0)
      window.name = "ResultValue"
      After(window)
      assert(window.calls == 1)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_guard_slot_below_loop_control_registers() -> Result<()> {
  let sample = r#"
    function Visit(frame, items)
      local ready = frame:IsReady()
      if ready then
        for i, item in ipairs(items) do
          frame:Track(i, item)
        end
      end
    end

    function After(frame, items)
      local ready = frame:IsReady()
      if not ready then return end
      for index = 1, #items do
        frame:Track(index, items[index])
      end
    end

    local configuration
    function Configure(value) configuration = value end
    function PreviewChanged()
      local actor = GetActiveMember()
      if not actor then return end
      if configuration.multiple then
        for key, value in pairs(configuration.items) do
          if value == 5 then return key end
        end
      else
        return configuration.single
      end
      return false
    end
  "#;
  check(
    sample,
    r#"
      for _, visit in ipairs({Visit, After}) do
        local events = {}
        local frame = {ready = false}
        function frame:IsReady() return self.ready end
        function frame:Track(index, item)
          assert(index == #events + 1)
          events[index] = item
        end
        visit(frame, {"one", "two"})
        assert(#events == 0)
        frame.ready = true
        visit(frame, {"one", "two"})
        assert(table.concat(events, ",") == "one,two")
      end
      local calls, active = 0, false
      function GetActiveMember()
        calls = calls + 1
        if active then return {entryId = 51} end
      end
      assert(select('#', PreviewChanged()) == 0 and calls == 1)
      active = true
      Configure({multiple = true, items = {alpha = 0, bravo = 5}})
      assert(PreviewChanged() == "bravo" and calls == 2)
      Configure({multiple = true, items = {alpha = 0, bravo = 2}})
      assert(PreviewChanged() == false and calls == 3)
      Configure({multiple = false, single = "ready"})
      assert(PreviewChanged() == "ready" and calls == 4)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_guard_slot_below_a_table_assigned_to_a_direct_field() -> Result<()> {
  let sample = r#"
    function Paint(target, check, flags)
      local blocked = check()
      if not blocked and target then
        target.options = {[flags.wide] = {limit = 2}}
      end
      return target
    end

    function PaintNested(owner, check, key)
      if check(key) then
        owner.content[key] = {limit = 2}
      end
    end
  "#;
  let exercise = r#"
    local target, flags = {}, {wide = "wide"}
    assert(Paint(target, function() return true end, flags) == target and target.options == nil)
    assert(Paint(target, function() return false end, flags).options.wide.limit == 2)
    local content, trace = {}, {}
    local owner = setmetatable({}, {__index = function(_, key)
      assert(key == "content")
      trace[#trace + 1] = "lookup"
      return content
    end})
    PaintNested(owner, function() return false end, "other")
    assert(#trace == 0 and content.other == nil)
    PaintNested(owner, function(key)
      assert(key == "wide")
      trace[#trace + 1] = "check"
      return true
    end, "wide")
    assert(content.wide.limit == 2)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_guard_slot_below_return_operands() -> Result<()> {
  let sample = r#"
    function Accept(gate, alternate)
      local found = gate()
      if found then
        return alternate
      else
        return false
      end
      return alternate
    end

    function Selected(panel, alternate)
      local ready = panel:IsReady()
      if ready then return alternate end
      return "waiting"
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local function gate()
        calls = calls + 1
        return calls == 1
      end
      assert(Accept(gate, 12) == 12 and Accept(gate, 12) == false and calls == 2)
      local panel = {}
      function panel:IsReady() return self.ready end
      assert(Selected(panel, 25) == "waiting")
      panel.ready = true
      assert(Selected(panel, 25) == 25)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_declarations_before_adjacent_call_results() -> Result<()> {
  let sample = r#"
    function Read(useSample)
      local result = 0
      local value = Estimate()
      if useSample then
        result = First(value)
      else
        result = Default(value)
      end
      return result, value
    end
    function ReadFrom(source, useSample)
      local result = false
      local value = source:Estimate()
      if useSample then
        result = First(value)
      else
        result = Default(value)
      end
      return result, value
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      function Estimate()
        calls[#calls+1] = "read"
        return 2
      end
      function First(value)
        assert(value == 2)
        calls[#calls+1] = "first"
        return 4
      end
      function Default(value)
        assert(value == 2)
        calls[#calls+1] = "default"
      end
      local source = {}
      function source:Estimate()
        assert(self == source)
        return Estimate()
      end
      local function checkBoth(read)
        local result, value = read(true)
        assert(result == 4 and value == 2)
        result, value = read(false)
        assert(result == nil and value == 2)
      end
      checkBoth(Read)
      checkBoth(function(useSample) return ReadFrom(source, useSample) end)
      assert(table.concat(calls, ",") == "read,first,read,default,read,first,read,default")
      return "checked"
    "#,
    &[" = Estimate()", ":Estimate()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_declarations_before_adjacent_expression_results() -> Result<()> {
  for (expression, operation) in [
    ("input.estimate", "field"),
    ("-input", "negate"),
    ("input + 3", "add"),
  ] {
    let sample = format!(
      r#"
      function Read(input, present)
        local choice = 0
        local estimate = {expression}
        if present then
          choice = First(estimate)
        else
          choice = Default(estimate)
        end
        return choice, estimate
      end
    "#
    );
    let exercise = format!(
      r#"
      local calls = {{}}
      local function read(kind)
        calls[#calls+1] = kind
        return 7
      end
      local input = {{}}
      setmetatable(input, {{
        __index = function(_, key) assert(key == "estimate"); return read("field") end,
        __unm = function(value) assert(value == input); return read("negate") end,
        __add = function(left, right) assert(left == input and right == 3); return read("add") end,
      }})
      function First(value)
        assert(value == 7)
        calls[#calls+1] = "first"
        return 31
      end
      function Default(value)
        assert(value == 7)
        calls[#calls+1] = "default"
      end
      local choice, estimate = Read(input, true)
      assert(choice == 31 and estimate == 7)
      choice, estimate = Read(input, false)
      assert(choice == nil and estimate == 7)
      assert(table.concat(calls, ",") == "{operation},first,{operation},default")
      return "checked"
    "#
    );
    check(&sample, &exercise, &[])?;
    check_executable_roundtrip(&sample)?;
  }
  Ok(())
}

#[test]
fn roundtrips_bare_returns_and_fallthrough() -> Result<()> {
  let sample = r#"
    function Explicit()
      Touch("explicit")
      return
    end
    function Implicit()
      Touch("implicit")
    end
    function Exhaustive(first)
      if first then
        Touch("first")
        return
      else
        Touch("second")
        return
      end
    end
    function Guarded(active)
      if active then
        Touch("early")
        return
      end
      Touch("fallthrough")
    end
  "#;
  check(
    sample,
    r##"
      local calls = {}
      function Touch(label) calls[#calls+1] = label end
      assert(select("#", Explicit()) == 0)
      assert(select("#", Implicit()) == 0)
      assert(select("#", Exhaustive(true)) == 0)
      assert(select("#", Exhaustive(false)) == 0)
      assert(select("#", Guarded(true)) == 0)
      assert(select("#", Guarded(false)) == 0)
      local trace = table.concat(calls, ",")
      assert(trace == "explicit,implicit,first,second,early,fallthrough")
      return trace
    "##,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_explicit_short_circuit_return_branches_by_default() -> Result<()> {
  let sample = r#"
    function Choose(read, fallback)
      local value = read()
      if value then return value end
      return (fallback())
    end
    function LiteralPair()
      do return false, "live" end
      return true, "unreachable"
    end
  "#;
  check(
    sample,
    r##"
      local calls = {}
      local function produce(label, value)
        return function()
          calls[#calls + 1] = label
          return value, "extra"
        end
      end
      local value = {}
      assert(Choose(produce("table", value), produce("unused", 0)) == value)
      assert(Choose(produce("zero", 0), produce("unused", 0)) == 0)
      assert(Choose(produce("nil", nil), produce("false fallback", false)) == false)
      assert(select("#", Choose(produce("false", false), produce("nil fallback", nil))) == 1)
      local flag, text = LiteralPair()
      assert(flag == false and text == "live")
      local trace = table.concat(calls, ",")
      assert(trace == "table,zero,nil,false fallback,false,nil fallback")
      return trace
    "##,
    &["if ", "unreachable"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_unreachable_regions_after_an_explicit_return_in_roundtrip_mode() -> Result<()> {
  let sample = r#"
    function DisabledTaskCheck()
      do return true end
      local tasks = FindTasks(7)
      local id = tasks[#tasks]
      if not id then
        Log('missing task')
        return false
      end
      local task = ReadTask(id)
      if task then return task.finished end
      return false
    end

    function ReturnsInSeparateBlocks()
      do return end
      do
        Log('second block')
        return false
      end
      return ReadTask(12)
    end

    function LiveFallback(skip)
      if skip then return true end
      local task = ReadTask(12)
      return task.finished
    end
  "#;
  check(
    sample,
    r#"
      function FindTasks() error('unreachable task lookup') end
      function Log() error('unreachable warning') end
      local reads = 0
      function ReadTask(id) assert(id == 12); reads = reads + 1; return {finished = false} end
      assert(DisabledTaskCheck() == true and reads == 0)
      assert(select('#', ReturnsInSeparateBlocks()) == 0 and reads == 0)
      assert(LiveFallback(true) == true and reads == 0)
      assert(LiveFallback(false) == false and reads == 1)
      return 'checked'
    "#,
    &["FindTasks(7)", "missing task", "second block"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_empty_table_declarations_before_reassignment() -> Result<()> {
  let sample = r#"
    function Read(present)
      Begin()
      local report = {}
      if present then
        report = First()
      else
        report = Default()
      end
      return report
    end
    function Refresh()
      Begin()
      local report = {}
      report = First()
      return report
    end
    function ReadMode(input, present)
      Begin()
      local report = {}
      local mode = input.mode
      if present then
        report = First()
      else
        report = Default()
      end
      return report, mode
    end
  "#;
  check(
    sample,
    r#"
      local calls, expected = {}, {score = 12}
      function Begin() calls[#calls+1] = "begin" end
      function First() calls[#calls+1] = "first"; return expected end
      function Default() calls[#calls+1] = "default" end
      assert(Read(true) == expected and Read(false) == nil and Refresh() == expected)
      local input = setmetatable({}, {__index = function(_, key)
        assert(key == "mode")
        calls[#calls+1] = "mode"
        return false
      end})
      local report, mode = ReadMode(input, true)
      assert(report == expected and mode == false)
      report, mode = ReadMode(input, false)
      assert(report == nil and mode == false)
      assert(table.concat(calls, ",") == "begin,first,begin,default,begin,first,begin,mode,first,begin,mode,default")
      return "checked"
    "#,
    &[" = {}"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_entry_initializers_and_reassigned_results() -> Result<()> {
  let sample = r#"
    function Group(key)
      local member = {}
      member = Directory.rows[key]
      local group = GetGroup().Lookup(member.id, 3)
      group = group or Directory.missing
      return group
    end

    function GroupInline()
      return GetGroup().Lookup(1, 3) or Directory.missing
    end

    function Search(level)
      local marker = {}
      return (Tables.Settings:Search(level))
    end

    function Filename(url)
      local filename = ''
      local parts = Split(url, '/')
      filename = parts[4]
      return filename .. '.jpg'
    end

    function Sort()
      local items, keys = {}, {}
      items, keys = GetItems()
      BeginSort(items, keys)
    end

    function Constructor(input)
      return {input, Lookup()}
    end
  "#;
  check(
    sample,
    r#"
      local trace, fallbackReads = {}, 0
      local function record(event) trace[#trace + 1] = event end
      Directory = setmetatable({rows = {{id = 1}, {id = 2}, {id = 3}}}, {
        __index = function(_, key)
          assert(key == 'missing')
          fallbackReads = fallbackReads + 1
          return 'none'
        end,
      })
      function GetGroup()
        return {Lookup = function(id, request)
          assert(request == 3)
          record('group/' .. id)
          if id == 1 then return 'Orchid' end
          if id == 2 then return false end
        end}
      end
      assert(Group(1) == 'Orchid' and GroupInline() == 'Orchid' and fallbackReads == 0)
      assert(Group(2) == 'none' and Group(3) == 'none' and fallbackReads == 2)

      local video = {}
      function video:Search(level)
        assert(self == video)
        record('search/' .. level)
        return 'settings', false
      end
      Tables = {Settings = video}
      local settings, extra = Search(4)
      assert(settings == 'settings' and extra == nil)
      function Split(url, separator)
        assert(url == '/plans/parts' and separator == '/')
        record('split')
        return setmetatable({}, {__index = function(_, index)
          assert(index == 4)
          record('filename')
          return 'preview'
        end})
      end
      assert(Filename('/plans/parts') == 'preview.jpg')

      local items, keys = {}, {}
      function GetItems() record('items'); return items, keys end
      function BeginSort(gotItems, gotKeys) assert(gotItems == items and gotKeys == keys); record('sort') end
      Sort()
      function Lookup() record('lookup'); return items, keys end
      local list = Constructor('prefix')
      assert(#list == 3 and list[1] == 'prefix' and list[2] == items and list[3] == keys)
      assert(table.concat(trace, ',') == 'group/1,group/1,group/2,group/3,search/4,split,filename,items,sort,lookup')
      return 'checked'
    "#,
    &[" = GetGroup().Lookup", " = Split(", " = {}"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_first_use_member_keys_before_the_field_store() -> Result<()> {
  let sample = r#"
    function Snapshot(key, entry)
      local saved = {}
      saved.title = entry.title
      local index = Config.GroupIndex(key)
      saved.index = index
      saved.flags = entry.flags
      return saved
    end

    local config = Config
    function CapturedSnapshot(key, entry)
      local saved = {}
      saved.title = entry.title
      local index = config.GroupIndex(key)
      saved.index = index
      saved.flags = entry.flags
      return saved
    end

    function InlineSnapshot(key, entry)
      local saved = {}
      saved.title = entry.title
      saved.index = Config.GroupIndex(key)
      saved.flags = entry.flags
      return saved
    end
  "#;
  let sample = format!(
    r#"
    Trace = {{}}
    Config = setmetatable({{}}, {{__index = function(_, member)
      assert(member == 'GroupIndex')
      Trace[#Trace + 1] = member
      return function(key) Trace[#Trace + 1] = key; return key * 10 end
    end}})
    {sample}
    "#
  );
  check(
    &sample,
    r#"
      local entry = setmetatable({}, {__index = function(_, field)
        Trace[#Trace + 1] = field
        return field
      end})
      for key, snapshot in ipairs({Snapshot, CapturedSnapshot, InlineSnapshot}) do
        local saved = snapshot(key, entry)
        assert(saved.title == 'title' and saved.flags == 'flags' and saved.index == key * 10)
      end
      assert(table.concat(Trace, ',') == 'title,GroupIndex,1,flags,title,GroupIndex,2,flags,title,GroupIndex,3,flags')
      return 'checked'
    "#,
    &[" = Config.GroupIndex(", ".index = "],
  )?;
  check_executable_roundtrip(&sample)
}

#[test]
fn combines_guard_arms_before_a_call_with_open_arguments() -> Result<()> {
  let sample = r#"
    function OnKeyDown()
      local key = ReadKey()
      if IsLoaded('panel') and Panel.IsActive()
          and (key == Hotkey.Get('TOGGLE_PANEL', 1) or key == Hotkey.Get('TOGGLE_PANEL', 2)) then
        Panel.ToggleVisible()
        SetFocus(GetViewFrame())
        return 1
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, key, loaded, opened, view = {}, 0, false, false, {}
      local function record(name) trace[#trace + 1] = name end
      function ReadKey() record('key'); return key end
      function IsLoaded(name) assert(name == 'panel'); record('loaded'); return loaded end
      Panel = {
        IsActive = function() record('opened'); return opened end,
        ToggleVisible = function() record('toggle') end,
      }
      Hotkey = {Get = function(name, index)
        assert(name == 'TOGGLE_PANEL')
        record('hotkey/' .. index)
        return index * 10
      end}
      function GetViewFrame() record('view'); return view, nil, false end
      function SetFocus(...)
        assert(select('#', ...) == 3)
        local actual, spare, flag = ...
        assert(actual == view and spare == nil and flag == false)
        record('focus')
      end
      assert(select('#', OnKeyDown()) == 0)
      loaded = true
      assert(select('#', OnKeyDown()) == 0)
      opened = true
      assert(select('#', OnKeyDown()) == 0)
      key = 10
      assert(OnKeyDown() == 1)
      key = 20
      assert(OnKeyDown() == 1)
      assert(table.concat(trace, ',') == 'key,loaded,key,loaded,opened,key,loaded,opened,hotkey/1,hotkey/2,key,loaded,opened,hotkey/1,toggle,view,focus,key,loaded,opened,hotkey/1,hotkey/2,toggle,view,focus')
      return 'checked'
    "#,
    &[" or ", "SetFocus(GetViewFrame())"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_field_locals_across_guard_exits_and_stores() -> Result<()> {
  let sample = r#"
    function KindList() return {{color = 'pattern', sub = {{code = 'shade'}}}} end

    function Describe(id)
      local view = GetView()
      if not view then return end
      local name = GetName(id)
      local viewId = view.id
      if id ~= viewId then return name end
      local copy = GetVariant(id)
      local studio = GetWorkspaceInfo(id)
      if not copy and not studio then return name end
      if view.copy and view.copy ~= 0 then
        name = name .. '[' .. view.copy .. ']'
      end
      return name
    end

    local kinds = KindList()
    function StylesMatch(left, right)
      for _, kind in ipairs(kinds) do
        local lhs = left[kind.color]
        local rhs = right[kind.color]
        if lhs == rhs then
          if lhs ~= 0 then
            for _, sub in ipairs(kind.sub) do
              local left = left[sub.code]
              local right = right[sub.code]
              if left ~= right then return false end
            end
          end
        else
          return false
        end
      end
      return true
    end

    function CopyFields(target, source)
      local id = source.id
      target.id = id
      target.label = source.label
      target.caption = source.caption
    end
  "#;
  check(
    sample,
    r#"
      local view, trace = nil, {}
      local function record(name) trace[#trace + 1] = name end
      function GetView() return view end
      function GetName(id) record('name/' .. id); return 'Map' end
      function GetVariant(id) record('copy/' .. id); return true end
      function GetWorkspaceInfo(id) record('studio/' .. id) end
      assert(select('#', Describe(4)) == 0)
      view = {id = 4, copy = 2}
      assert(Describe(3) == 'Map' and Describe(4) == 'Map[2]')
      assert(table.concat(trace, ',') == 'name/3,name/4,copy/4,studio/4')

      trace = {}
      local function style(name, pattern, shade)
        local fields = {pattern = pattern, shade = shade}
        return setmetatable({}, {__index = function(_, key)
          record(name .. '/' .. key)
          return fields[key]
        end})
      end
      assert(not StylesMatch(style('left', 1, 3), style('right', 2, 3)))
      assert(StylesMatch(style('left', 0, 3), style('right', 0, 4)))
      assert(not StylesMatch(style('left', 1, 3), style('right', 1, 4)))
      assert(StylesMatch(style('left', 1, 3), style('right', 1, 3)))
      assert(table.concat(trace, ',') == 'left/pattern,right/pattern,left/pattern,right/pattern,left/pattern,right/pattern,left/shade,right/shade,left/pattern,right/pattern,left/shade,right/shade')

      trace = {}
      local source = setmetatable({}, {__index = function(_, key) record('read/' .. key); return key end})
      local target = setmetatable({}, {__newindex = function(_, key, value)
        assert(key == value)
        record('store/' .. key)
      end})
      CopyFields(target, source)
      assert(table.concat(trace, ',') == 'read/id,store/id,read/label,store/label,read/caption,store/caption')
      return 'checked'
    "#,
    &[" = GetVariant(", " in ipairs(", ".id\n"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn clears_a_contiguous_group_of_existing_locals_directly() -> Result<()> {
  let sample = r#"
    function Normalize(scope, value, detail, quiet)
      if type(scope) == 'boolean' then
        quiet = scope
        scope = nil
        value = nil
        detail = nil
      end
      return scope, value, detail, quiet
    end
  "#;
  check(
    sample,
    r#"
      local scope, value, detail, quiet = Normalize(true, 23, 'effects', false)
      assert(scope == nil and value == nil and detail == nil and quiet == true)
      scope, value, detail, quiet = Normalize('ui', 71, 'effects', false)
      assert(scope == 'ui' and value == 71 and detail == 'effects' and quiet == false)
      return 'checked'
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_methods_before_capturing_their_reused_slots() -> Result<()> {
  let sample = r#"
    function Pick()
      if Widget:GetName() == 'member' then
        local name = Widget:Lookup('name'):GetText()
        local id = Widget.id
        PopupMenu({action = function() Notify(name, id) end})
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace, pending = {}, {}
      local function record(message) trace[#trace + 1] = message end
      local function widget(kind, name, id)
        local object, text = {}, {}
        setmetatable(text, {__index = function(_, key)
          assert(key == 'GetText')
          record('find/' .. key)
          return function(self)
            assert(self == text)
            record('text/' .. name)
            return name
          end
        end})
        return setmetatable(object, {__index = function(_, key)
          record('find/' .. key)
          if key == 'GetName' then
            return function(self) assert(self == object); return kind end
          end
          assert(key == 'Lookup')
          Widget = {id = id}
          return function(self, section)
            assert(self == object and section == 'name')
            record('lookup/' .. name)
            return text
          end
        end})
      end
      function PopupMenu(options) pending[#pending + 1] = options.action end
      function Notify(name, id) record('notify/' .. name .. '/' .. id) end
      Widget = widget('heading', 'Ignored', 0)
      Pick()
      assert(#pending == 0)
      Widget = widget('member', 'Mira', 71)
      Pick()
      Widget = widget('member', 'Lin', 82)
      Pick()
      Widget = {id = 0}
      assert(#pending == 2)
      pending[2]()
      pending[1]()
      assert(table.concat(trace, ',') == 'find/GetName,find/GetName,find/Lookup,lookup/Mira,find/GetText,text/Mira,find/GetName,find/Lookup,lookup/Lin,find/GetText,text/Lin,notify/Lin/82,notify/Mira/71')
      return 'checked'
    "#,
    &[":Lookup(", ":GetText()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_tested_locals_before_branch_constructors_and_stores() -> Result<()> {
  let sample = r#"
    function HandleClick()
      local kind = Widget:GetName()
      if kind == 'row' then
        local path = Widget.path
        local prompt = {
          action = function() LoadFile(path) end,
        }
        ShowPrompt(prompt)
      end
    end

    function Refresh(row)
      local version = GetVersion(row)
      if version == 12 then end
      row.width = 1
      row.height = 2
      local score = row.Read('points', 12)
      if score then row.score = score end
    end

    function Apply(id, target)
      local member = GetMember(id)
      local entry = GetEntry(id)
      if not member and not entry then return end
      local recipient = GetEntry(target)
      if not recipient then return end
      if member then
        local source = member.id
        local view = member.GetView()
        if view then
          local owner = view.GetOwner('list')
          if owner then source = owner.id end
        end
        member.Update(source, member.count * 0.5)
      elseif entry then
        entry.count = entry.count - 2
      end
    end
  "#;
  check(
    sample,
    r#"
      local kind, path, pending, trace = 'header', 'first.file', {}, {}
      Widget = setmetatable({GetName = function(self)
        assert(self == Widget)
        trace[#trace + 1] = 'name/' .. kind
        return kind
      end}, {__index = function(_, key)
        assert(key == 'path')
        trace[#trace + 1] = 'path/' .. path
        return path
      end})
      function ShowPrompt(prompt) pending[#pending + 1] = prompt.action end
      function LoadFile(file) trace[#trace + 1] = 'load/' .. file end
      HandleClick()
      assert(#pending == 0)
      kind = 'row'
      HandleClick()
      path = 'second.file'
      HandleClick()
      path = 'unselected.file'
      pending[2]()
      pending[1]()
      assert(table.concat(trace, ',') == 'name/header,name/row,path/first.file,name/row,path/second.file,load/second.file,load/first.file')

      trace = {}
      local writes = {}
      local row = setmetatable({Read = function(unit, scale)
        assert(unit == 'points' and scale == 12)
        trace[#trace + 1] = 'read'
        return 0
      end}, {__newindex = function(_, name, value)
        writes[name] = value
        trace[#trace + 1] = name
      end})
      function GetVersion(input)
        assert(input == row)
        trace[#trace + 1] = 'version'
        return 12
      end
      Refresh(row)
      assert(writes.width == 1 and writes.height == 2 and writes.score == 0)
      assert(table.concat(trace, ',') == 'version,width,height,read,score')

      trace = {}
      local owner
      local member = {id = 10, count = 8}
      function member.GetView()
        trace[#trace + 1] = 'view'
        return {GetOwner = function(group) assert(group == 'list'); return owner end}
      end
      function member.Update(id, amount)
        assert(amount == 4)
        trace[#trace + 1] = 'update/' .. id
      end
      local entries = {saved = {count = 6}, recipient = {}}
      function GetMember(id) if id == 'member' then return member end end
      function GetEntry(id) return entries[id] end
      Apply('missing', 'recipient')
      Apply('member', 'missing')
      Apply('member', 'recipient')
      owner = {id = 20}
      Apply('member', 'recipient')
      Apply('saved', 'recipient')
      assert(entries.saved.count == 4)
      assert(table.concat(trace, ',') == 'view,update/10,view,update/20')
      return 'checked'
    "#,
    &[" = Widget.path", " = GetVersion("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_result_locals_before_branch_index_updates() -> Result<()> {
  let sample = r#"
    function Pick(model, slot, offset)
      local handler = GetHandler()
      local first, count = handler.GetCounts(model)
      local value, state
      slot = slot - 1
      slot = slot - offset
      if slot < count then
        slot = count - 1 - slot
        value, state = handler.Read(model, slot, false)
      else
        slot = slot - count
        value, state = handler.Read(model, slot, true)
      end
      return value, state
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local model = {}
      function GetHandler()
        return {
          GetCounts = function(input)
            assert(input == model)
            trace[#trace + 1] = 'counts'
            return 3, 2
          end,
          Read = function(input, index, remote)
            assert(input == model)
            trace[#trace + 1] = (remote and 'remote/' or 'cache/') .. index
            if remote then return nil, 'ready' end
            return 'message', false
          end,
        }
      end
      local slot = setmetatable({}, {__sub = function(_, amount)
        assert(amount == 1)
        trace[#trace + 1] = 'adjust'
        return 1
      end})
      local value, state = Pick(model, slot, 1)
      assert(value == 'message' and state == false)
      value, state = Pick(model, 4, 1)
      assert(value == nil and state == 'ready')
      assert(table.concat(trace, ',') == 'counts,adjust,cache/1,counts,remote/0')
      return 'checked'
    "#,
    &[" = handler.Read(", " = GetHandler()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_slots_around_guarded_assignments() -> Result<()> {
  let sample = r#"
    function Open(id)
      local info = Find(id)
      if not info then return end
      if not IsActive() then Windows.OpenPanelView('Collection') end
      local member = GetActiveMember()
      if not member then return end
      SetID = id
      UpdateView(id)
    end

    function ClampCall(actor)
      local score = actor.GetScore(11)
      if score <= 0 then score = 5 end
      actor.Notice(actor.id)
    end

    function ClampField(actor)
      local score = actor.score
      if score <= 0 then score = 5 end
      actor.Notice(actor.id)
      return true
    end

    function InlineCall(actor)
      if actor.GetScore(11) <= 0 then return end
      SetID = actor.id
      actor.Notice(actor.id)
    end

    local policy = {}
    function SetBoth(value) policy.both = value end
    function Operate(frame, request)
      local content = frame:Lookup('Wnd_Content', '')
      local item = content:Lookup('Primary')
      local first, second
      first = item.id
      if policy.both then
        second = content:Lookup('Secondary').id
      end
      Send(first, second, request)
    end

    function ScopedChoice()
      Begin()
      do
        local ignored = IsActive() or Windows.OpenPanelView('Effects')
      end
      Complete()
    end
  "#;
  check(
    sample,
    r#"
      local trace, opened, member = {}, false, nil
      local function record(event) trace[#trace + 1] = event end
      local function expect(events)
        assert(table.concat(trace, ',') == events)
        trace = {}
      end
      function Find(id) record('find/' .. id); return id == 7 end
      function IsActive() record('opened'); return opened end
      function GetActiveMember() record('member'); return member end
      function UpdateView(id) assert(SetID == id); record('view/' .. id) end
      Windows = {OpenPanelView = function(name) opened = true; record('open/' .. name); return {} end}
      Open(9)
      Open(7)
      assert(SetID == nil)
      member = {}
      Open(7)
      expect('find/9,find/7,opened,open/Collection,member,find/7,opened,member,view/7')

      local score = -3
      local actor = setmetatable({GetScore = function(which)
        assert(which == 11)
        record('score')
        return score
      end, Notice = function(id) assert(id == 44); record('notice') end}, {
        __index = function(_, key)
          record(key)
          if key == 'id' then return 44 end
          assert(key == 'score')
          return score
        end,
      })
      ClampCall(actor)
      assert(ClampField(actor))
      InlineCall(actor)
      score = 4
      InlineCall(actor)
      assert(SetID == 44)
      expect('score,id,notice,score,id,notice,score,score,id,id,notice')

      local content = {Lookup = function(_, name)
        record(name)
        return {id = name == 'Primary' and 3 or 8}
      end}
      local frame = {Lookup = function(_, name, handle)
        assert(name == 'Wnd_Content' and handle == '')
        return content
      end}
      function Send(...)
        local first, second, request = ...
        assert(select('#', ...) == 3 and first == 3 and request == 7)
        record('send/' .. tostring(second))
      end
      SetBoth(false)
      Operate(frame, 7)
      SetBoth(true)
      Operate(frame, 7)
      expect('Primary,send/nil,Primary,Secondary,send/8')

      function Begin() record('begin') end
      function Complete() record('complete') end
      opened = false
      ScopedChoice()
      ScopedChoice()
      expect('begin,opened,open/Effects,complete,begin,opened,complete')
      return 'checked'
    "#,
    &[
      " = GetActiveMember()",
      "Windows.OpenPanelView(\"Collection\")",
    ],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_entry_slots_across_writes_and_early_returns() -> Result<()> {
  let sample = r#"
    function FirstAbsent(max)
      local result
      for index = 1, max do
        if not Lookup(index) then
          result = index
          return result
        end
      end
    end

    function FirstEnabled(rows)
      local result
      for _, row in ipairs(rows) do
        if row.enabled then
          result = row
          return result
        end
      end
    end

    function Update(preview)
      local limit = 5
      preview.mode = 0
      preview.phase = 0
      Apply(preview)
      return true
    end

    function UpdateMany(preview)
      local reserved = false
      local limit = 4
      preview.ignore = true
      preview.radius = UNIT_SCALE * 20
      return true
    end

    function Store()
      local version = 1
      VERSION = version
      Notify(VERSION)
    end

    function Invalidate(key)
      local pending
      Notify(key)
      pending.reason = key
      return pending
    end
  "#;
  check(
    sample,
    r#"
      local trace, found = {}, false
      local function record(event) trace[#trace + 1] = event end
      function Lookup(index)
        record('find/' .. index)
        return found or index ~= 2
      end
      assert(FirstAbsent(3) == 2)
      found = true
      assert(select('#', FirstAbsent(2)) == 0)
      local candidate = {enabled = true}
      assert(FirstEnabled({{}, candidate, {enabled = true}}) == candidate)
      assert(select('#', FirstEnabled({{enabled = false}})) == 0)

      local preview = setmetatable({}, {__newindex = function(_, key, value)
        record(key .. '/' .. tostring(value))
      end})
      function Apply(obj) assert(obj == preview); record('apply') end
      UNIT_SCALE = 6
      assert(Update(preview) and UpdateMany(preview))
      function Notify(value) record('notice/' .. value) end
      Store()
      assert(VERSION == 1)
      local ok, message = pcall(Invalidate, 'reason')
      assert(not ok and message:find('nil value', 1, true))
      assert(table.concat(trace, ',') ==
        'find/1,find/2,find/1,find/2,mode/0,phase/0,apply,ignore/true,radius/120,notice/1,notice/reason')
      return 'checked'
    "#,
    &["for index =", " in ipairs(", "phase = 0"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_initialized_slots_before_call_reassignment() -> Result<()> {
  let sample = r#"
    function Estimate(input)
      if input then
        local scale = 1
        scale = cofactor(input)
        local limit = modifier()
        return (input + limit) * scale
      else
        return 0
      end
    end
    function Refresh(input)
      Begin(input)
      local previous = nil
      previous = Prepare(input)
      return Display(previous, input)
    end
  "#;
  check(
    sample,
    r#"
      local calls = {}
      function cofactor(input)
        assert(input == 20)
        calls[#calls+1] = "cofactor"
        return 3
      end
      function modifier()
        calls[#calls+1] = "modifier"
        return 2
      end
      assert(Estimate(nil) == 0 and #calls == 0)
      assert(Estimate(20) == 66 and table.concat(calls, ",") == "cofactor,modifier")

      function Begin(input)
        calls[#calls+1] = "begin"
      end
      function Prepare(input)
        calls[#calls+1] = "prepare"
        return input.result
      end
      function Display(value, input)
        calls[#calls+1] = "display"
        assert(value == input.result)
        return value, "shown"
      end
      local missing, first = Refresh({})
      local inactive, second = Refresh({result = false})
      assert(missing == nil and inactive == false and first == "shown" and second == "shown")
      assert(table.concat(calls, ",") == "cofactor,modifier,begin,prepare,display,begin,prepare,display")
      return table.concat(calls, ",")
    "#,
    &[" = 1", " = cofactor(", " = nil", " = Prepare("],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_conditional_copies_from_a_separate_register() -> Result<()> {
  let sample = r#"
    function Select(current, fetch)
      local replacement = fetch(current)
      if replacement then
        current = replacement
      end
      return current, replacement
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local function verify(result, wanted)
        local selected, copied = Select("old", function(old)
          assert(old == "old")
          calls = calls + 1
          return result
        end)
        assert(selected == wanted and copied == result)
      end
      verify(nil, "old")
      verify(false, "old")
      verify(0, 0)
      verify("new", "new")
      assert(calls == 4)
      return calls
    "#,
    &["if "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn short_circuit_updates_keep_the_old_value_on_the_rejected_edge() -> Result<()> {
  let sample = r#"
    function Select(current, available, fetch)
      if available then
        current = fetch(current) or current
      end
      return current
    end
    function Keep(current, fetch)
      current = fetch(current) and current
      return current
    end
  "#;
  check(
    sample,
    r#"
      local calls = 0
      local function fetch(result)
        return function(old)
          assert(old == "old")
          calls = calls + 1
          return result, "discarded"
        end
      end
      assert(Select("old", false, fetch("new")) == "old" and calls == 0)
      assert(Select("old", true, fetch(false)) == "old" and calls == 1)
      assert(Select("old", true, fetch(nil)) == "old" and calls == 2)
      assert(Select("old", true, fetch(0)) == 0 and calls == 3)
      assert(Keep("old", fetch(false)) == false and calls == 4)
      assert(Keep("old", fetch(nil)) == nil and calls == 5)
      assert(Keep("old", fetch(0)) == "old" and calls == 6)
      return calls
    "#,
    &[" or ", " and "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_boolean_assignment_with_a_local_fallback() -> Result<()> {
  let sample = r#"
    function SelectOr(previous)
      previous = not Ready() or previous
      return previous
    end

    function SelectAnd(previous)
      previous = not Ready() and previous
      return previous
    end

    function CompareAnd(previous)
      previous = Ready() == 3 and previous
      return previous
    end

    function NestedOr(previous)
      previous = not Ready() or not Enabled() or previous
      return previous
    end

    function SelectCaptured(previous, change)
      local function update(value) previous = value end
      previous = not change(update) or previous
      return previous
    end
  "#;
  check(
    sample,
    r#"
      local first, second, trace
      function Ready() trace[#trace + 1] = "ready"; return first end
      function Enabled() trace[#trace + 1] = "enabled"; return second end
      local function run(selectValue, ready, enabled, previous, expected, calls)
        first, second, trace = ready, enabled, {}
        assert(selectValue(previous) == expected and table.concat(trace, ",") == calls)
      end
      local token = {}
      run(SelectOr, false, true, nil, true, "ready")
      run(SelectOr, true, false, false, false, "ready")
      run(SelectOr, true, false, nil, nil, "ready")
      run(SelectOr, true, false, token, token, "ready")
      run(SelectAnd, true, false, token, false, "ready")
      run(SelectAnd, false, true, nil, nil, "ready")
      run(CompareAnd, 3, true, token, token, "ready")
      run(CompareAnd, 4, true, token, false, "ready")
      run(NestedOr, false, true, token, true, "ready")
      run(NestedOr, true, true, token, token, "ready,enabled")
      run(NestedOr, true, false, token, true, "ready,enabled")
      assert(SelectCaptured(nil, function(update) update(token); return true end) == token)
      assert(SelectCaptured(nil, function(update) update(token); return false end) == true)
      return "checked"
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn groups_constructor_arguments_inside_boolean_value_guards() -> Result<()> {
  let sample = r#"
    local settings
    function SetSettings(value) settings = value end
    function Record(out, info, present, canUnlock)
      Notify(out)
      out.disabled = not present
        and (settings.credits < info.required
          or Compare({ value = info.item, extra = 0 }, settings.wallet) > 0)
        and not canUnlock
    end

    function List(out, present, enough, canUnlock)
      out.disabled = not present and (enough or Compare({ Read(out), 0 }, "list") > 0)
        and not canUnlock
    end

    function SeparateStore(out, present, enough, canUnlock)
      if not present and not enough then out.count = Read(out) end
      out.disabled = not canUnlock
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = tostring(value) end
    local comparison = { __lt = function(a, b)
      note("compare " .. b.value)
      return a.value < b.value
    end }
    local function amount(value) return setmetatable({ value = value }, comparison) end
    SetSettings(setmetatable({}, { __index = function(_, key)
      note(key)
      if key == "credits" then return amount(1) end
      return "wallet"
    end }))
    local out = setmetatable({}, { __newindex = function(_, key, value)
      assert(key ~= "disabled" or type(value) == "boolean")
      note(key .. "=" .. tostring(value))
    end })
    function Notify(object) assert(object == out); note("notify") end
    function Read(object) assert(object == out); note("read"); return 4, 5 end
    function Compare(values, source)
      if source == "list" then
        assert(values[1] == 4 and values[2] == 0 and values[3] == nil)
        note("list")
        return 1
      end
      assert(source == "wallet" and values.extra == 0)
      note("record " .. values.value)
      return values.value - 3
    end
    local info = setmetatable({}, { __index = function(_, key)
      note(key)
      return key == "required" and amount(1) or 4
    end })
    Record(out, { item = 4, required = amount(2) }, false, false)
    Record(out, info, nil, false)
    Record(out, { item = 1, required = amount(1) }, false, false)
    Record(out, info, false, true)
    Record(out, info, true, false)
    List(out, false, false, false)
    List(out, false, true, false)
    List(out, true, false, false)
    SeparateStore(out, false, false, true)
    SeparateStore(out, false, true, false)
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[" or Compare({", ".count = Read("])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_falsy_guard_value_before_a_constructor_comparison() -> Result<()> {
  let sample = r#"
    function Store(out, blocked, ready, locked, limit)
      out.disabled = not blocked
        and (out.amount < limit or ready and Compare({ value = Read(limit), extra = 0 }) > 0)
        and not locked
      return out.disabled
    end

    function Result(out, blocked, ready, locked, limit)
      return not blocked
        and (out.amount < limit or ready and Compare({ value = Read(limit), extra = 0 }) > 0)
        and not locked
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = tostring(value) end
    function Read(limit) note("read " .. limit); return limit end
    function Compare(record)
      assert(record.extra == 0)
      note("compare " .. record.value)
      return record.value
    end
    for _, fn in ipairs({Store, Result}) do
      local out = setmetatable({}, {
        __index = function(_, key)
          note(key)
          if key == "amount" then return 2 end
        end,
        __newindex = function(t, key, value)
          note(key .. "=" .. tostring(value))
          rawset(t, key, value)
        end,
      })
      assert(fn(out, false, nil, false, 1) == nil)
      assert(fn(out, false, false, false, 1) == false)
      assert(fn(out, false, true, false, 1) == true)
      assert(fn(out, false, true, true, 1) == false)
      assert(fn(out, false, true, false, -1) == false)
      assert(fn(out, false, nil, false, 3) == true)
      assert(fn(out, true, true, false, 3) == false)
    end
    return table.concat(trace, ",")
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn restores_boolean_assignments_that_share_a_jump_with_break() -> Result<()> {
  let sample = r#"
    function Neither(first, second)
      local result = false
      for i = 1, 2 do
        result = not first(i) and not second(i)
        break
      end
      return result
    end

    function EitherMissing(first, second)
      local result = false
      for i = 1, 2 do
        result = not first(i) or not second(i)
        break
      end
      return result
    end
  "#;
  let exercise = r#"
    local first, second, trace
    local function left(i)
      assert(i == 1)
      trace[#trace + 1] = "left"
      return first
    end
    local function right(i)
      assert(i == 1)
      trace[#trace + 1] = "right"
      return second
    end
    local function run(fn, lhs, rhs, expected, calls)
      first, second, trace = lhs, rhs, {}
      assert(fn(left, right) == expected and table.concat(trace, ",") == calls)
    end
    run(Neither, nil, false, true, "left,right")
    run(Neither, false, 0, false, "left,right")
    run(Neither, {}, nil, false, "left")
    run(EitherMissing, false, nil, true, "left")
    run(EitherMissing, 0, "yes", false, "left,right")
    run(EitherMissing, {}, nil, true, "left,right")
    return "checked"
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_wide_method_calls_with_short_circuit_arguments() -> Result<()> {
  let exercise = r#"
    local trace, update = {}, nil
    local function note(value) trace[#trace + 1] = value end
    local replacement = setmetatable({}, {__index = function(_, key)
      note('new:' .. key)
      if key % 2 == 0 then return key end
    end})
    local initial = setmetatable({}, {__index = function(_, key)
      note('old:' .. key)
      if key == 2 then update(replacement) end
      return false
    end})
    local target = {}
    setmetatable(target, {__index = function(_, key)
      note('method:' .. key)
      return function(self, row, ...)
        assert(self == target and (row == 0 or row == 1))
        local values = {...}
        assert(select('#', ...) == width and #values == width)
        assert(values[1] == (row == 0 and 0 or 2))
        note('row:' .. row .. ':' .. table.concat(values, ','))
        return row + 10
      end
    end})
    Display(target, initial, function(f) update = f end, function(value)
      note('sink:' .. value)
    end)
    assert(trace[1] == 'method:emit' and trace[2] == 'old:1' and
      trace[3] == 'old:2' and trace[4] == 'new:3')
    assert(trace[#trace] == 'sink:11')
    return table.concat(trace, '|')
  "#;
  for width in [3, 33, 64] {
    let arguments = std::iter::once("active[index] or 0".to_owned())
      .chain((1..width).map(|offset| format!("active[index + {offset}] or 0")))
      .collect::<Vec<_>>()
      .join(", ");
    let sample = format!(
      "function Display(target, initial, register, consume)
         local active = initial
         register(function(replacement) active = replacement end)
         for index = 1, 2 do
           consume((target:emit(index - 1, {arguments})))
         end
       end"
    );
    let exercise = format!("local width = {width}\n{exercise}");
    check_executable_roundtrip(&sample)?;
    check(&sample, &exercise, &[":emit("])?;
  }
  Ok(())
}

#[test]
fn keeps_lookup_order_when_an_iterator_index_is_reassigned() -> Result<()> {
  let sample = r#"
    function Display(target, initial, replacement, make_index)
      local active = initial
      for index = 1, 1 do
        index = make_index(function() active = replacement end)
        target:emit(active[index + 1] or 0, active[index + 2] or 0)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local target = setmetatable({}, {__index = function(_, key)
        trace[#trace + 1] = key
        return function(_, first, second)
          assert(first == 21 and second == 22)
        end
      end})
      Display(target, {1, 2}, {21, 22}, function(update)
        return setmetatable({}, {__add = function(_, key)
          trace[#trace + 1] = 'key:' .. key
          update()
          return key
        end})
      end)
      local result = table.concat(trace, ',')
      assert(result == 'emit,key:1,key:2')
      return result
    "#,
    &[],
  )
}

#[test]
fn keeps_an_unread_initializer_below_consecutive_method_calls() -> Result<()> {
  let sample = r#"
    function Send(view, ready)
      local active = ready ~= nil
      local label = ""
      view:First(active)
      view:Second(not active)
      local allowed = view:Allowed()
      if active then
        label = Fetch(view, Identity()).value
        view:Show(label, allowed)
      end
    end
  "#;
  let exercise = r#"
    local trace, view = {}, {}
    function view:First(ready)
      assert(self == view)
      trace[#trace + 1] = "first:" .. tostring(ready)
      return "ignored", nil
    end
    function view:Second(inactive)
      assert(self == view)
      trace[#trace + 1] = "second:" .. tostring(inactive)
    end
    function view:Allowed()
      assert(self == view)
      trace[#trace + 1] = "allowed"
      return true
    end
    function Identity()
      trace[#trace + 1] = "identity"
      return "primary", nil, "tail"
    end
    function Fetch(object, first, middle, last)
      assert(object == view and first == "primary" and middle == nil and last == "tail")
      trace[#trace + 1] = "fetch"
      return {value = "label"}
    end
    function view:Show(label, allowed)
      assert(self == view and label == "label" and allowed == true)
      trace[#trace + 1] = label
    end
    Send(view, nil)
    Send(view, true)
    local result = table.concat(trace, ",")
    assert(result == "first:false,second:true,allowed,first:true,second:false,allowed,identity,fetch,label")
    return result
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_guarded_updates_with_an_implicit_fallback() -> Result<()> {
  let sample = r#"
    function Normalize(value)
      value = value == 0 and 1 or value
      return value
    end

    function KeepUnlessRejected(value, enabled, probe)
      value = (not enabled or probe(value)) and value
      return value
    end

    function Update(enabled, ready, resolve)
      local value = 'old'
      local function change(replacement) value = replacement end
      value = enabled and ready() and resolve(change) or value
      return value
    end

    function Clamp(value, limits)
      local bound = value - limits.offset
      if bound < limits.min then bound = limits.min or bound end
      if bound > limits.max then bound = limits.max or bound end
      return bound
    end
  "#;
  check(
    sample,
    r#"
      assert(Normalize(0) == 1 and Normalize(7) == 7)
      assert(Normalize(false) == false and Normalize(nil) == nil)
      local calls, checks = 0, 0
      local function probe(result)
        return function(value)
          assert(value == 'old')
          calls = calls + 1
          return result, 'extra'
        end
      end
      assert(KeepUnlessRejected('old', false, probe(nil)) == 'old' and calls == 0)
      assert(KeepUnlessRejected('old', true, probe(false)) == false and calls == 1)
      assert(KeepUnlessRejected('old', true, probe(nil)) == nil and calls == 2)
      assert(KeepUnlessRejected('old', true, probe(0)) == 'old' and calls == 3)
      local function ready(result)
        return function()
          checks = checks + 1
          return result
        end
      end
      local function resolve(change)
        calls = calls + 1
        change('changed during evaluation')
        return false
      end
      assert(Update(false, ready(true), resolve) == 'old' and checks == 0 and calls == 3)
      assert(Update(true, ready(false), resolve) == 'old' and checks == 1 and calls == 3)
      assert(Update(true, ready(true), resolve) == 'changed during evaluation' and checks == 2 and calls == 4)
      local reads = {}
      local fields = {offset = 1, min = 3, max = 9}
      local limits = setmetatable({}, {__index = function(_, name)
        reads[#reads + 1] = name
        return fields[name]
      end})
      assert(Clamp(3, limits) == 3 and table.concat(reads, ',') == 'offset,min,min,max')
      reads = {}
      assert(Clamp(11, limits) == 9 and table.concat(reads, ',') == 'offset,min,max,max')
      return 'checked'
    "#,
    &[" and 1 or "],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn forward_edges_copy_testset_only_on_the_taken_path() -> Result<()> {
  // The package compiler forwards jumps through both arms of TESTSET.
  // Generate overlapping branch tails that the bundled compiler would
  // otherwise rearrange when compiling an equivalent Lua expression.
  let lua = Lua::new();
  let mut chunk = Chunk::decode(
    &lua
      .load("function route(probe, seed) return seed end")
      .into_function()?
      .dump(false),
  )?;
  strip_debug(&mut chunk.main);
  chunk.main.children[0].signature[3] = 4;
  chunk.main.children[0].constants = (b'a'..=b'd')
    .map(|key| Constant::String(vec![key, 0]))
    .collect();
  let exercise = r#"
    local trace = {}
    for mask = 0, 15 do
      local visited = {}
      local function probe(key)
        visited[#visited+1] = key
        local index = string.byte(key) - string.byte("a") + 1
        if math.floor(mask / 2^(index-1)) % 2 == 1 then return index end
        if index%2 == 0 then return false end
      end
      local selected = route(probe, "seed")
      trace[#trace+1] = table.concat(visited) .. "/" .. tostring(selected)
    end
    return table.concat(trace, ",")
  "#;
  let jump = |pc: u32, dest: u32| 22 | ((131071 + dest - pc - 1) << 14);
  for first in 1..=4 {
    for second in 2..=4 {
      for third in 3..=4 {
        for senses in [0u32, 5, 10, 15] {
          let code = &mut chunk.main.children[0].code;
          code.clear();
          for (i, dest) in [first, second, third, 4].into_iter().enumerate() {
            let i = i as u32;
            code.extend([
              abc(0, 2, 0, 0),                  // MOVE R2, probe
              1 | (3 << 6) | (i << 14),         // LOADK R3, node name
              abc(28, 2, 2, 2),                 // CALL R2 with one result
              abc(27, 1, 2, (senses >> i) & 1), // TESTSET seed, R2
              jump(i * 6 + 4, dest * 6),
              jump(i * 6 + 5, (i + 1) * 6),
            ]);
          }
          code.extend([abc(30, 1, 2, 0), abc(30, 0, 1, 0)]);
          let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
          let mut source = Vec::new();
          reconstruct(&chunk, &mut source)?;
          let source = String::from_utf8(source)?;
          assert_eq!(
            run(source.as_bytes(), exercise)?,
            expected,
            "targets {first}/{second}/{third}, senses {senses}: {source}"
          );
          assert!(!source.contains("local code ="), "{source}");
        }
      }
    }
  }
  Ok(())
}

#[test]
fn preserves_table_receiver_locals_and_temporary_lookups() -> Result<()> {
  let sample = r#"
    function ReadLocal(load, index)
      local items = load()
      return items[index]
    end
    function ReadInline(load, index)
      return load()[index]
    end
    function ReadNamed(load)
      local items = load()
      return items.bonus
    end
    function CallField(load)
      local items = load()
      return items.Current(items)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local object = setmetatable({}, {__index = function(self, key)
        trace[#trace+1] = tostring(key)
        if key == "Current" then return function(items) assert(items == self); return 27, 0 end end
        if key == 1 then return false end
        if key == "bonus" then return 42 end
      end})
      local function load() trace[#trace+1] = "load"; return object end
      assert(ReadLocal(load, 1) == false and ReadInline(load, 1) == false)
      assert(ReadLocal(load, 2) == nil and ReadInline(load, 2) == nil)
      assert(ReadNamed(load) == 42)
      local score, second = CallField(load)
      assert(score == 27 and second == 0)
      return table.concat(trace, ",")
    "#,
    &["()[", ".bonus", ".Current("],
  )?;

  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
    assert!(
      before.constants == after.constants,
      "constant order changed"
    );
  }
  Ok(())
}

#[test]
fn preserves_lexical_table_indexes_and_inlines_temporary_indexes() -> Result<()> {
  let sample = r#"
    function LastLocal(load)
      local values, extra = load()
      local index = #values
      return values[index]
    end
    function LastInline(load)
      local values, extra = load()
      return values[#values]
    end
    function ReadLocalIndex(load, getIndex)
      local values = load()
      local index = getIndex()
      return values[index]
    end
    function ReadInlineIndex(load, getIndex)
      local values = load()
      return values[getIndex()]
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local values = setmetatable({0, false}, {__index = function(_, key)
        trace[#trace+1] = "lookup" .. key
        if key == 3 then return 42 end
      end})
      local function load() trace[#trace+1] = "table"; return values, 27 end
      local function getIndex() trace[#trace+1] = "index"; return 3, false end
      assert(LastLocal(load) == false and LastInline(load) == false)
      assert(ReadLocalIndex(load, getIndex) == 42 and ReadInlineIndex(load, getIndex) == 42)
      return table.concat(trace, ",")
    "#,
    &[" = #", "[#", "()]"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
  }
  Ok(())
}

#[test]
fn preserves_method_receiver_locals_and_inlines_temporary_receivers() -> Result<()> {
  let sample = r#"
    function LocalReceiver(panel, argument)
      local detail = panel.detailsWindow
      return detail:Echo(argument())
    end
    function InlineReceiver(panel, argument)
      return panel.detailsWindow:Echo(argument())
    end
    function LocalFactoryReceiver(get, ...)
      local detail = get()
      return detail:Echo(...)
    end
    function InlineFactoryReceiver(get, ...)
      return get():Echo(...)
    end
    function PassReceiver(panel)
      local detail = panel.detailsWindow
      return detail:Echo(detail)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function push(value) trace[#trace+1] = value end
      local detail = setmetatable({}, {
        __index = function(self, method)
          assert(method == "Echo")
          push("lookup")
          return function(receiver, ...)
            assert(receiver == self)
            push("call")
            return ...
          end
        end
      })
      local panel = setmetatable({}, {
        __index = function(_, field)
          assert(field == "detailsWindow")
          push("detail")
          return detail
        end
      })
      local function argument() push("argument"); return 1, nil, 3 end
      local function factory() push("factory"); return detail end
      for _, fn in ipairs({LocalReceiver, InlineReceiver, LocalFactoryReceiver, InlineFactoryReceiver}) do
        local first, hole, last
        if fn == LocalReceiver or fn == InlineReceiver then
          first, hole, last = fn(panel, argument)
        else
          first, hole, last = fn(factory, 1, nil, 3)
        end
        assert(first == 1 and hole == nil and last == 3)
      end
      assert(PassReceiver(panel) == detail)
      return table.concat(trace, ",")
    "#,
    &["local ", ".detailsWindow:Echo(", "():Echo(...)"],
  )?;
  let lua = Lua::new();
  let mut original = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut original.main);
  let mut recovered = Vec::new();
  reconstruct(&original, &mut recovered)?;
  let compiled = Chunk::decode(&lua.load(&recovered).into_function()?.dump(false))?;
  assert_eq!(original.main.children.len(), compiled.main.children.len());
  for (before, after) in original.main.children.iter().zip(&compiled.main.children) {
    assert_eq!(before.signature, after.signature);
    assert_eq!(before.code, after.code);
  }
  Ok(())
}

#[test]
fn boolean_arms_method_receivers_and_legacy_varargs() -> Result<()> {
  check(
    include_str!("corpus/fixtures/boolean_branches.lua"),
    r#"
    local trace = {}
    local function record(value) trace[#trace+1] = tostring(value) end
    for _, gate in ipairs({false, 0, true, "yes"}) do
      for _, answer in ipairs({false, 0, "nil", "text"}) do
        local function get()
          record("get")
          if answer ~= "nil" then return answer end
        end
        local a, b, c, d = Choose(gate, get)
        record(a) record(b) record(c) record(d)
      end
    end
    for _, collected in ipairs({false, 0, true}) do
      local entry = setmetatable({collected=collected}, {__index=function(_, key)
        record(key)
        return nil
      end})
      record(Uncollected(entry))
    end
    local visits, receivers = 0, 0
    local function object()
      receivers = receivers + 1
      local obj = {}
      return setmetatable(obj, {__index=function(_, name)
        record(name)
        return function(self, ...)
          assert(self == obj and select('#', ...) == 3)
          local first, hole, last = ...
          assert(first == 3 and hole == nil and last == 5)
          return visits < 2
        end
      end})
    end
    for _, enabled in ipairs({false, true}) do
      local checks = 0
      Visit(function() checks = checks + 1 return enabled end, object,
        function() record("args") return 3, nil, 5 end,
        function() visits = visits + 1 record(visits) end)
      assert(checks == 1)
    end
    assert(receivers == 3 and visits == 2)
    local label, args, update = LegacyArgs("a", nil, 2, nil)
    assert(label == "a" and args.n == 3 and args[1] == nil and args[2] == 2)
    assert(update(false) == args and args[2] == false)
    local _, empty = LegacyArgs("b")
    assert(empty.n == 0 and empty ~= args)
    return table.concat(trace, ",")
  "#,
    &[" and ", " or ", ":ready(", "while ", "function LegacyArgs("],
  )
}

#[test]
fn boolean_literals_reached_through_jumps_return_a_strict_boolean() -> Result<()> {
  let lua = Lua::new();
  let original = lua
    .load("function coerce(value) return not not value end")
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&original)?;
  let f = &mut chunk.main.children[0];
  strip_debug(f);
  // Lua 5.1.4 forwards one edge to the true literal. The other jumps
  // past it after loading false.
  let jump = |delta: u32| 22 | ((131071 + delta) << 14);
  let load = |value, skip| 2 | (1u32 << 6) | (value << 23) | (skip << 14);
  f.code = vec![
    26,
    jump(1),
    jump(3),
    load(0u32, 0u32),
    jump(2),
    load(0, 1),
    load(1, 0),
    30 | (1 << 6) | (2 << 23), // RETURN R1, one value
    30 | (1 << 23),
  ];
  let exercise = "local t = {}; local v = {nil, false, 0, '', true}; for i=1,5 do t[i]=tostring(coerce(v[i])) end; return table.concat(t, ',')";
  let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
  assert_eq!(expected, "false,false,true,true,true");
  for (level, spelling) in [
    (OptimizationLevel::Roundtrip, " and true or false"),
    (OptimizationLevel::Readable, "return not not "),
  ] {
    let mut source = Vec::new();
    reconstruct_with_optimization(&chunk, &mut source, level)?;
    let source = String::from_utf8(source)?;
    assert!(source.contains(spelling), "{source}");
    assert_eq!(run(source.as_bytes(), exercise)?, expected);
  }
  Ok(())
}

#[test]
fn generated_literal_booleans_keep_their_values_and_registers() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function Check(value)
      trace[#trace + 1] = "check:" .. tostring(value)
      return value
    end
    function Record(value)
      trace[#trace + 1] = type(value) .. ":" .. tostring(value)
      return value
    end
    for _, value in ipairs({false, true, 0, ""}) do
      local result = Probe(value)
      if type(result) == "table" then result = result.flag end
      Record(result)
    end
    return table.concat(trace, ",")
  "#;
  for input in [
    "a",
    "not a",
    "Check(a)",
    "not Check(a)",
    "Check(a) == true",
    "a and Check(a)",
  ] {
    let value = format!("{input} and true or false");
    for body in [
      format!("return {value}"),
      format!("return Record({value})"),
      format!("return {{flag = {value}}}"),
      format!("local result = {value}\nif result then Record(a) end\nreturn result"),
    ] {
      let sample = format!("function Probe(a)\n{body}\nend");
      check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
      check(&sample, exercise, &[]).with_context(|| sample.clone())?;
    }
  }
  Ok(())
}

#[test]
fn loadbool_skips_an_observable_instruction() -> Result<()> {
  let lua = Lua::new();
  let mut chunk = Chunk::decode(
    &lua
      .load("function checkSkip() local result = false; marker = result; return result end")
      .into_function()?
      .dump(false),
  )?;
  let code = &mut chunk.main.children[0].code;
  let pc = code
    .windows(2)
    .position(|w| w[0] & 63 == 2 && w[1] & 63 == 7)
    .unwrap();
  code[pc] |= 1 << 14; // LOADBOOL C=1 skips the following SETGLOBAL.
  let exercise = "marker = 'untouched'; assert(checkSkip() == false); return marker";
  assert_eq!(run(&chunk.encode(chunk.layout)?, exercise)?, "untouched");
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert!(!String::from_utf8_lossy(&source).contains("local code ="));
  assert_eq!(run(&source, exercise)?, "untouched");
  Ok(())
}

#[test]
fn reconstructs_blocks_around_function_local_closes() -> Result<()> {
  let sample = r#"
    function Build(level)
      local result = {}
      do
        local visit
        visit = function(node)
          result[#result + 1] = node
          if node < level then visit(node + 1) end
        end
        visit(1)
      end
      Publish(result)
      return result
    end

    function Install()
      do
        local pending = {}
        function Append(value) pending[#pending + 1] = value end
        Register('flush', function() return pending end)
      end
      local pending = {}
      function Unrelated(value) pending[#pending + 1] = value end
      return pending
    end

    function Multi(updateNow)
      local result = {}
      do
        local first = {}
        local offset = 7
        local last = {}
        local function update(value)
          local old = first[1]
          first[1] = value
          last[1] = value + offset
          return old, last[1]
        end
        result[1] = update
      end
      local next = {}
      result[2] = next
      if updateNow then result[1](9) end
      return result
    end

    function Staged()
      local first, second
      do
        local bag = {}
        first = function(value) bag[1] = value end
        second = function() return bag[1] end
      end
      local bag = {}
      DoSomething(bag)
      return first, second, bag
    end

    function OnClick()
      local name = this:GetName()
      if name == 'edit' then
        Popup.Close()
        local edit = this
        Defer(10, function() edit:SetFocus() end)
      end
    end
  "#;
  check(
    sample,
    r#"
      local published, deferred, recorded
      function Publish(result) published = result end
      local result = Build(3)
      assert(result == published and table.concat(result, ',') == '1,2,3')
      function Register(name, f) assert(name == 'flush'); recorded = f end
      local replacement = Install()
      Append('original')
      Unrelated('replacement')
      assert(recorded() ~= replacement and recorded()[1] == 'original' and replacement[1] == 'replacement')
      local first = Multi(true)
      local second = Multi(false)
      local old, last = first[1](4)
      assert(old == 9 and last == 11 and next(first[2]) == nil)
      old, last = second[1](3)
      assert(old == nil and last == 10 and first[2] ~= second[2])
      function DoSomething(bag) bag[1] = 12 end
      local write, read, bag = Staged()
      assert(read() == nil and bag[1] == 12)
      write(6)
      assert(read() == 6 and bag[1] == 12)

      local button = {GetName = function(self) return self.name end}
      local edit = {SetFocus = function(self) self.focused = true end}
      Popup = {Close = function() assert(this == button); this = edit end}
      function Defer(delay, callback) assert(delay == 10 and not deferred); deferred = callback end
      this, button.name = button, 'ignored'
      OnClick()
      assert(deferred == nil)
      button.name = 'edit'
      OnClick()
      this = button
      deferred()
      assert(edit.focused and not button.focused)
      return 'checked'
    "#,
    &["do\n", "Popup.Close()", "Defer(10, function()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_a_literal_fallback_before_a_call_in_the_next_slot() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Initialize()
        local panel = LoadPanel()
        local root = panel:Child('main')
        local name = 'ready'
        if not name then name = 'start' end
        local control = root:Child('start', 'setup')
        Finish(control)
      end
    "#,
  )
}

#[test]
fn retains_a_field_receiver_below_a_later_lookup_and_method_calls() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Build(Config)
        return function(panel, view, menu, mode)
          local header = panel.Header
          header.Width = Size(Config.Default)
          local entries = Config.Entries
          view:Update(mode)
          menu:Refresh()
          for key, entry in pairs(entries) do
            menu:Insert(key, entry)
          end
        end
      end
    "#,
  )
}

#[test]
fn releases_a_parallel_call_result_slot_before_a_guarded_field_local() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Refresh(widget, entries, kind)
        for _, item in pairs(entries) do
          local sizes = {}
          local flag
          sizes.left, sizes.top, sizes.width, sizes.height, flag = Arrange(widget, item)
          local label = widget.Label
          if kind and kind ~= 'skip' then
            label = Labels[kind]
            if not label then Log('unknown', kind) end
          end
          widget:Apply(sizes, label, flag, widget.Color)
        end
      end
    "#,
  )
}

#[test]
fn keeps_short_circuit_assignment_jumps_to_the_end_of_the_arm() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Update(active, item)
        local selected, spare = Initial(), false
        if active then
          selected = Limit <= item.size
          selected = selected or Approve(item)
        else
          item:Reset('none')
        end
        Finish(selected, spare)
      end
    "#,
  )
}

#[test]
fn groups_guard_call_operands_before_a_branch_captures_their_slots() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function RenderPanel(panel, mode)
        if Enabled(mode, panel) then
          local label = PanelLabel(panel)
          local format
          if panel.Small then
            format = label .. '/compact'
          else
            format = label
          end
          panel.Handler = Wrap('format', function() return format end)
          Display(label, format)
        end
      end
    "#,
  )
}

#[test]
fn retains_an_arithmetic_reassignment_before_comparing_its_result() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Direction(view, marker, active)
        local label = 'center'
        if active then
          local angle = Bearing(marker.Left - view.Left, marker.Top - view.Top) - marker.Rotation
          angle = (angle + 180) % 360
          if angle < 90 then
            label = 'left'
          else
            label = 'right'
          end
        end
        view:SetLabel(label)
      end
    "#,
  )
}

#[test]
fn preserves_parallel_field_names_when_the_call_reads_the_same_fields() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function NormalizeEntries(entries)
        for _, entry in pairs(entries) do
          entry.Left, entry.Right = Normalize(entry.Left, entry.Right)
        end
      end
    "#,
  )
}

#[test]
fn releases_parallel_results_before_field_stores_with_default_values() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Configure(view, panel)
        local left, right, selected = Defaults()
        if view.Ready then
          local info = panel.Info
          if info and Ready(info) then
            info.Left = left
            info.Right = right
          end
        end
        if panel.Settings.Current then
          left, right = panel.Settings:Current()
          panel.Settings.Left = left or 0
          panel.Settings.Right = right or 0
        else
          panel.Settings.Left = 0
          panel.Settings.Right = 0
        end
        view:Apply(selected)
      end
    "#,
  )
}

#[test]
fn keeps_an_arithmetic_update_to_the_first_of_two_live_call_results() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Adjust(frame, enabled, weight, originX, originY)
        local left, top = 0, 0
        if enabled then
          local x, y = Project(frame)
          x = frame.Left + (x - frame.Left) * weight
          left = x - (frame.Left - originX)
          top = y - (frame.Top - originY)
        end
        return left, top
      end
    "#,
  )
}

#[test]
fn reserves_an_entry_nil_local_before_global_function_declarations() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local current
      function First() return 1 end
      function Second() return 2 end
      current = Build()
      Register(current)
    "#,
  )
}

#[test]
fn preserves_upvalue_order_for_entry_assignments_with_a_self_copy() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local width, height, depth, cache
      function Prepare(w, h, d, reserve, flags)
        width, height, depth, reserve = w, h, d, reserve
        cache = cache or {}
        local timestamp = Time.Now()
        local another, later
        local id = NextId()
        if Validate(id) then return end
        Store(cache, timestamp, width, height, depth, flags)
      end
    "#,
  )
}

#[test]
fn retains_a_constructor_receiver_across_later_arithmetic_guards() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Adjust(mode, id, amount, entry)
        local offsets = { left = entry.Left, right = entry.Right, top = entry.Top }
        amount = offsets[id]
        if amount < 0 then amount = -amount end
        if mode == 'wide' and id == 'left' then amount = amount * 2 + 1 end
        amount = math.floor(amount)
        return amount
      end
    "#,
  )
}

#[test]
fn retains_an_overwritten_literal_before_copied_branch_locals() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local identity, adjusted = HandleIdentity, HandleAdjusted
      function Select(list, current, fallback)
        local key = list.Key or 0
        local count = list.Count or 0
        local duration = list.Duration or 0
        local flags = list.Flags or 0
        local action, argument, limit = 0, key, count
        if key == 0 then
          action, argument = identity, current
        elseif key > 0 and key ~= current and count < Maximum then
          action, argument, limit = adjusted, current, count + 1
        else
          return false
        end
        if flags <= 0 then return false end
        return action(argument, limit, duration, fallback)
      end
    "#,
  )
}

#[test]
fn retains_a_field_fallback_staged_before_a_branch_copy() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Resolve(source, mode, label)
        if mode == 'later' then
          local prepared = Prepare(source)
          local nextValue = Lookup(prepared)
          local fallback = nextValue.Label or 'default'
          label = fallback
        end
        if label then Publish(label) end
      end
    "#,
  )
}

#[test]
fn rejoins_large_record_fields_before_a_later_capture_reuses_the_slot() -> Result<()> {
  use std::fmt::Write;

  let mut sample = String::from("Decorators = {}\nOptions = {\n");
  for index in 0..2400 {
    writeln!(
      sample,
      "[{}] = {{ first = {}, second = 0, enabled = true }},",
      index + 1500,
      (index + 13) % 7
    )?;
  }
  sample.push_str(
    r#"}
      local state = nil
      local pending = nil
      local retries = 0
      function NextUpdate(value)
        state, pending = pending, value
        retries = retries + 1
        return state, retries
      end
    "#,
  );
  check_executable_roundtrip(&sample)
}

#[test]
fn retains_the_final_close_of_a_block_with_multiple_captures() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local app = App()
      app.Active = true
      do
        local state, entries = Initialize(app)
        local mode = app.Mode
        local paint
        paint = function() return state, entries, mode end
        function Draw() return paint(), mode, app end
        function Read() return paint, entries end
      end
    "#,
  )
}

#[test]
fn retains_a_field_choice_local_through_nested_branch_operands() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function SumMatching(kind, cursor)
        local node = cursor:Seek() or nil
        local label = node and node.Category or ''
        if label == kind then
          local visits = node and node.Count or 0
          local total = 0
          if cursor.Items then
            for index = 1, visits + 1 do
              total = total + (cursor.Items[index] or 0)
            end
          end
          Publish(total, visits)
        end
      end
    "#,
  )
}

#[test]
fn preserves_a_short_circuit_binding_separate_from_its_later_fallback() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Score(order)
        local score = 0
        for _, index in ipairs(order) do
          local points = Offers and Offers.Meta and Offers.Meta[index]
          if not points then
            points = Offers and Offers.Default or 0
          end
          score = score + points
        end
        return score
      end
    "#,
  )
}

#[test]
fn ends_a_literal_scope_before_a_wide_field_closure_store() -> Result<()> {
  let constants = (0..275)
    .map(|index| format!("\"sample_{index}\""))
    .collect::<Vec<_>>()
    .join(",");
  let mut sample = format!("Publish({{{constants}}})\n");
  sample.push_str(
    r#"
      do
        local prefix, first, second, suffix = 'part', 0, 0, 'done'
        for index, value in pairs(Data.Items) do
          first = Decode(value)
          if second > first then Show(prefix, index, suffix) end
        end
      end
      Registry.Finish = function() return 'complete' end
      Registry.Read = function() return 'ready' end
    "#,
  );
  check_executable_roundtrip(&sample)
}

#[test]
fn reserves_a_nil_local_below_a_run_of_scalar_global_stores() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Boot()
        Prepare('start')
        local state
        Active = nil
        Pending = nil
        Ready = false
        Mode = 'default'
        Options = { enabled = true, limit = 1 }
      end
    "#,
  )
}

#[test]
fn retains_a_call_result_copy_before_later_terms_of_a_guard() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Update(item, delta, expected)
        local view = GetView(item)
        if view.Source and view.Source == item and view.Delta == delta then
          local changed, clean, same, ready
          changed = false
          if view.Type and view.Type == expected then changed = true end
          clean = true
          if delta then
            for index = 1, #delta do
              if delta[index] ~= view[index] then clean = false end
            end
          else
            clean = false
          end
          same = view.State == expected
          ready = IsEqual(view.Content, delta)
          if changed and clean and same and ready then return end
        end
        Record(view)
      end
    "#,
  )
}

#[test]
fn closes_a_call_initializer_below_the_first_captured_callback() -> Result<()> {
  check_executable_roundtrip(
    r#"
      do
        local cache = InitialiseCache()
        local function done() return false end
        local function reset() return done() end
        if Callback then
          Callback = Attach('reset', Callback)
        end
        Callback = Bind('reset', reset)
      end
      local first, second
      function Options() return first, second end
      function Refresh() return first end
    "#,
  )
}

#[test]
fn keeps_a_field_receiver_below_a_record_constructor_and_return() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local model = Model
      function Patch(x, y, width, height)
        local layout = model.Window.Layout
        layout.Bounds = { x = x, y = y, width = width, height = height }
        return model.Window
      end
    "#,
  )
}

#[test]
fn preserves_staged_fields_before_subsequent_stores_and_calls() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Refresh(record, source)
        if record.Version ~= source then
          record.Version = source
          record.A, record.B, record.C, record.D = {}, {}, {}, {}
          record.Wait, record.Message = nil, 'ready'
          record.Size = source
        end
        record.Flags = record.Flags or {}
        return record
      end

      function Build(record, first, second)
        local saved
        saved = { first = first.Field, second = second.Field, count = NextCount() }
        record.Saved = saved
        Send(record, first, second)
      end
    "#,
  )
}

#[test]
fn recovers_local_assignments_and_lifetimes_around_iterators() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Filter(list)
        local best, rank = 0, 0
        do local unused = 'unused' end
        for key, value in pairs(list) do
          if rank < value then
            rank = value
            best = key
          end
        end
        return best
      end

      local types = Types
      function Render(items, mode)
        local state
        for index = 1, #items do
          state = types[index]
          if state or mode then Emit(items[index]) end
        end
        Finalize()
      end

      function Draw(n)
        local open = false
        local reverse
        for row = 1, n do
          if Visible(row) then
            reverse = not open
            open = reverse
          end
        end
        return open
      end
    "#,
  )
}

#[test]
fn keeps_list_arguments_in_a_shared_guard() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Refresh(entries, x, y, z, report)
        for _, entry in pairs(entries) do
          local source = Find(entry.Input)
          if source and not Intersects({x, y, z}, {entry.X, entry.Y, entry.Z}, source.Offset) then
            entry.X = source.Left
            entry.Y = source.Top
            entry.Z = source.Depth
          else
            report(entry, 'skip')
          end
        end
      end
    "#,
  )
}

#[test]
fn preserves_adjacent_jumps_out_of_nested_repeat_arms() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Decide(value)
        local ready = true
        repeat
          if Missing(value) then
            Record('missing')
            ready = false
            break
          elseif Unavailable(value) then
            if not Usable(value) then
              Record('invalid')
              ready = false
              break
            end
            ready = false
            break
          end
        until true
        if ready then Finish(value) end
      end
    "#,
  )
}

#[test]
fn retains_arithmetic_locals_across_guarded_values_and_joins() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Accumulate(n)
        for index = 1, n do
          local value = 0
          value = value + (Compute(index) or 0)
          Record(value)
        end
      end

      function Pick(a, b, list)
        local index = 0
        local total = a + b
        if total >= 4 then
          if a == 4 then
            index = 4
          elseif b == 4 then
            index = 7
          else
            index = Draw(4) == 7 and 7 or 4
          end
        end
        local result = 0
        if index == 7 and #list > 0 then
          result = list[Draw(#list)]
        elseif index == 4 then
          result = 4
        end
        return result
      end

      function AccumulateMore(n)
        for index = 1, n do
          local value = 0
          local change = Compute(index) or 0
          value = value + change
          local count = 0
          if (Other() or 1) > 0 then count = 1 end
          Record(value, count)
        end
      end
    "#,
  )
}

#[test]
fn keeps_a_tested_field_local_below_a_nil_binding() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Compare(record, kind)
        local data, amount = Input(record)
        if not data then return end
        local threshold = record.Threshold
        local status
        if amount < threshold then
          local callback = function() return kind end
          local value = Prepare(data, amount)
          status = {callback, value}
        else
          status = Fallback(data)
        end
        if not status then return end
        Report(status)
      end
    "#,
  )
}

#[test]
fn preserves_an_unused_nil_above_a_conditional_arithmetic_update() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function MaxEnabled(items)
        local best = 0
        for _, item in pairs(items) do
          if item.Enabled then
            Touch(item)
            local score = item:Rank() + 1
            local unused
            if best < score then best = score end
          end
          Touch(item)
        end
        return best
      end
    "#,
  )
}

#[test]
fn reuses_a_guarded_field_slot_for_a_recursive_closure() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Refresh(record)
        if not record.Update then
          record.Update = function() return record.Source end
        end
        local function EmitNext(item)
          if item.Next then EmitNext(item.Next) end
        end
        EmitNext(record)
        Finish(record)
      end
    "#,
  )
}

#[test]
fn keeps_a_local_copy_before_a_closure_fallback() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Selector(root, useDefault)
        local settings = root:GetSettings().Options
        local callback = useDefault
        callback = callback or function() return settings.Contents end
        local target = Connect()
        if not target then return end
        target:Apply(callback)
      end
    "#,
  )
}

#[test]
fn recovers_grouped_method_results_before_later_captures() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Region(object)
        local region = {}
        region.X, region.Y = object:Start()
        region.Left, region.Right = object:Limits()
        Render(region)
        local width = ComputeWidth(region)
        SetCallback(function() return width end)
        return region
      end
    "#,
  )
}

#[test]
fn reuses_assignment_slots_for_an_indexed_upvalue_initializer() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local profiles = Profiles
      local settings = Settings

      function Refresh(layout, props, panel)
        layout.Width, layout.Height = props.Width, props.Height
        local profile = profiles[settings.Profile]
        panel:Child('title'):Set(profile.Title)
        local footer = panel:Child('footer')
        footer:Set(profile.Footer)
        return footer
      end
    "#,
  )
}

#[test]
fn releases_a_table_local_before_a_wide_closure_store() -> Result<()> {
  let mut source = String::from(
    r#"
      function Export()
        local keep = GetValue()
        for index = 1, 3 do Run(index) end
    "#,
  );
  for index in 0..140 {
    source.push_str(&format!("Record('entry-{index}', {index})\n"));
  }
  source.push_str(
    r#"
        do
          local values = {}
          Populate(values)
          Report('prepared', values)
          Exports["a/entry"] = values["a/entry"]
        end
        Exports["a/callback"] = function() return 42 end
        local idle = function() return 43 end
        Exports["a/other"] = function() return keep end
        Register(idle)
      end
    "#,
  );
  check_executable_roundtrip(&source)
}

#[test]
fn reuses_field_assignment_slots_in_following_lookups_and_guards() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Update(record, mode)
        local current = Measure()
        local style = Theme.Find(record.Kind)
        record.Active = true
        record.Left, record.Right = 0, 0
        local preset = Profiles.Values[record.Kind]
        if record.Kind == Profiles.Kinds.Compact then
          Draw(style, preset)
          local data = Fetch(preset)
          if data then
            record.Left, record.Right = data.Left, data.Right
            record.Active = mode ~= 'expanded' and not data.Disabled
          end
        end
        return current, preset
      end
    "#,
  )
}

#[test]
fn keeps_guard_operands_private_and_reserves_nil_before_a_method_loop() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local state = State
      function Refresh(record)
        Observe(record)
        if not state.NoRefresh and not record.Ignore and (record.Ready or record.Alternate) then
          local item = record:Open()
          if not item.Hidden then
            local selected = Find(item)
            Add(function() return item, selected end)
          end
        end
      end

      function Collect(selected, name)
        if not Gate.Ready() then
          Failed()
          return false
        else
          local results = {}
          if name then
            results = {name, 0}
          else
            local list = Build(Prepare(Pick(selected)))
            local item = list:First()
            local current
            while item do
              current = item:Read('left')
              if current:Valid() then Add(results, current) end
              item = item:Next()
            end
          end
          Publish(results)
          return true
        end
      end
    "#,
  )
}

#[test]
fn preserves_operand_slots_after_a_clamp_and_parallel_arithmetic() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Clamp(item, query)
        local limit = 0
        local previous = query.Find(item.Name)
        if previous ~= item.Size then limit = 1 end
        local actual = Read(item.Name, item.Size)
        return actual, limit
      end

      function Normalize(fields, enabled)
        local preferred
        if enabled then
          fields.Left, fields.Right = fields.Left / Scale.Value, fields.Right / Scale.Value
          preferred = fields.Left
        else
          fields.Left, fields.Right = fields.Left + Offset.Value, fields.Right + Offset.Value
          preferred = fields.Right
        end
        return preferred
      end
    "#,
  )
}

#[test]
fn keeps_nil_groups_before_lower_updates_and_field_choices() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Switch(entry, default)
        local field = One()
        local current = Get()
        local first, second
        field = current.Tag
        if entry then
          first = entry.Value
          second = Handle(entry)
        else
          first = current.Value
          second = current.Special or 'normal'
        end
        Publish(first, second)
        return field
      end

      function Prepare(state, options)
        local seed = Seed()
        local first, second, third, fourth
        local left = options and options.Left
        local right = options and options.Right
        if state then
          first = Get(state.X, state.Y)
          second = first.Name or 'other'
          third = state.Depth
          fourth = Finish(first)
        end
        Render(seed, left, right, first, second, third, fourth)
      end

      function SwitchOptional(entry)
        local field = One()
        local current = Get()
        local first, second
        field = current.Tag
        if entry then
          first = entry.Value
          second = Handle(entry)
        else
          second = current and current.Special or 'normal'
          first = current and current.Value or 'empty'
        end
        Publish(first, second)
        return field
      end
    "#,
  )
}

#[test]
fn keeps_list_constructors_in_parallel_field_assignments() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Record(first, force, item)
        local state = {}
        state.Items, state.Label = {first}, 'ready'
        state.Enabled = force or (item and item.Size < Default.Size or nil)
        state.Comment = item.Note or ''
        return state
      end

      function Update(context, first, item)
        local state = Make('initial')
        state.Caption, state.Items, state.Value = 'empty', {first}, item.Value
        state.Visible, state.Tooltip = true, item.Tooltip
        state.Color = 'blue'
        for _, value in pairs(context) do
          if value.Value == first then return state end
        end
        return state
      end
    "#,
  )
}

#[test]
fn recovers_a_guarded_lookup_with_a_nil_fallback() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local values = Values
      function Choose(item, old)
        local first = Check(item.First)
        local okay = item.Kind == Kinds.Hidden
        local value = not okay and values[Lookup(item.Name) or 'none'] or nil
        local name = value and Lookup(value.Name) or 'none'
        return first, value, name, old
      end
    "#,
  )
}

#[test]
fn recovers_consecutive_false_elseif_arms_that_jump_to_the_else_body() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Refresh(first, second)
        local mode = 'default'
        if false then
          first:Enable()
          second:Disable()
          mode = 'opening'
        elseif false then
          first:Enable()
          second:Disable()
          mode = 'closing'
        else
          first:Disable()
          second:Enable()
        end
        Publish(mode)
      end
    "#,
  )
}

#[test]
fn keeps_a_staged_length_copy_before_resetting_loop_bounds() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Scan(items)
        local original = {}
        local count, first, step = 0, 0, 0
        for key, item in pairs(items) do
          original[key] = { value = item, active = Check(item) }
        end
        do
          local length = #original
          count = length
        end
        first = 1
        step = -1
        local context = Context()
        local found = {}
        for index = count, first, step do
          local entry = original[index]
          if entry.active then found[#found + 1] = entry.value end
        end
        Publish(context, found)
      end
    "#,
  )
}

#[test]
fn keeps_a_temporary_table_copy_distinct_from_the_alternate_field_assignment() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Select(key, enabled, mode, defaults)
        local custom = enabled == 'yes'
        local result
        if mode == Config.Custom and custom then
          result = { option = mode, fallback = { key = key, name = 'fallback' } }
        else
          result = defaults[key]
        end
        Apply(key, result)
      end
    "#,
  )
}

#[test]
fn frees_a_field_guard_slot_before_a_call_with_callback_arguments() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Install(panel)
        local entries = { action = function() end }
        local region = panel:Child('region')
        if region.Open then
          View.Setup(entries, { style = Styles.Open, action = function() return region end })
        else
          View.Setup(entries, { style = Styles.Closed, action = function() return panel, region end })
        end
        View.Setup(entries, { style = 'default' })
        local label = panel:Child('label'):Find()
        function Expose() return label end
      end
    "#,
  )
}

#[test]
fn ends_arithmetic_local_scopes_before_a_compound_guard_reuses_the_frame() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Move(item, enabled, bypass)
        local changed = false
        do
          local x, y = 0, 0
          if Input.Left > 0 then x = x - 1 end
          if Input.Right > 0 then x = x + 1 end
          if Input.Up > 0 then y = y - 1 end
          if Input.Down > 0 then y = y + 1 end
          local direction = 'none'
          if x == 0 and y == 0 then
            direction = 'none'
          elseif x > 0 and y > 0 then
            direction = 'downright'
          elseif x < 0 and y < 0 then
            direction = 'upleft'
          elseif y > 0 then
            direction = 'down'
          end
          if Apply(item, direction) then changed = true end
        end
        if enabled and (bypass or item.Ready) and not item.Locked and not item.Pending then
          Notify()
        end
        return changed
      end
    "#,
  )
}

#[test]
fn groups_concatenations_that_reuse_a_short_circuit_value_slot() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Label(item)
        local amount = tonumber(item.Count) or 0
        local title = item.Title
        local label = amount > 0
          and ('[' .. amount .. ']' .. Format(item.Tag or 'empty'))
          or ('Other: ' .. Format(title))
        Print(label)
      end
    "#,
  )
}

#[test]
fn keeps_a_call_result_used_as_a_key_below_a_later_guard() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Paint(rows, canvas)
        local chosen, style
        for index = 1, #rows do
          local row = rows[index]
          local options = row.Options
          local draw = SelectInteger(1, #options)
          chosen = options[draw]
          style = row.Style
          if row.Border and row.Border ~= 'none' then
            local border = row.Border
            canvas.Apply(border, 0)
          end
        end
        return chosen, style
      end
    "#,
  )
}

#[test]
fn keeps_a_comparison_fallback_local_across_a_conditional_break() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Scan(rows, start, limit, target)
        local result = { last = 0, index = 0, moved = false }
        if rows then
          local first = rows[start] and rows[start].Level or 0
          local stop = rows.Length or Default
          for index = start + 1, stop do
            if rows[index] then
              local priority = rows[index].Level or 0
              if limit < priority then break end
              result.last = index
              local feature = rows[index].Data
              if feature then
                if target < Score(feature.Left, feature.Top, feature.Width, feature.Height, feature.Scale, feature.Flags) then
                  break
                end
              end
              result.index = index
            end
          end
          if result.index == 0 and start == Default and start + 1 <= result.last then
            result.index = start + 1
            result.moved = true
          end
          if start == stop and stop < Default and not result.moved then
            if rows[start + 1] and (rows[start + 1].Level or 0) <= limit then
              result.index = stop + 1
              result.moved = true
            end
          end
          local entry = rows[result.index]
          if entry and entry.Data then Save(result, entry, first) end
        end
        return result
      end
    "#,
  )
}

#[test]
fn keeps_field_receiver_setup_with_the_closure_store() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Install(self, input)
        local function ready() return input end
        self.first.Out = function() return ready end
        self.second.Out = function() return ready end
        self.first.Clear = function() end
        self.second.Clear = function() end
        local owner = self
        function Expose() return owner end
      end
    "#,
  )
}

#[test]
fn wide_field_keys_stay_temporary_when_the_closure_captures_the_receiver() -> Result<()> {
  let constants = (0..275)
    .map(|index| format!("\"unused_{index}\""))
    .collect::<Vec<_>>()
    .join(", ");
  check_executable_roundtrip(&format!(
    r#"
      Publish({{{constants}}})
      local low, handle, owner = GetValues()
      function Seed() return owner end
      local registry = {{}}
      registry.First = function() return owner end
      registry.Second = function() return owner, low, registry, handle end
      registry.Third = function() return owner end
      registry.Fourth = function() return handle end
      local extra = NewValue()
      function Expose() return extra end
      return registry
    "#,
  ))
}

#[test]
fn keeps_a_discarded_call_in_the_same_assignment_as_a_constructor() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local version = 'demo'
      SetApp('Settings', User)
      Settings.Options = { enabled = false, logging = false, limit = 10, retry = 10 }, Notify('loaded')
      local cache, pages, rows = {}, {}, {}
      Publish(version, cache, pages, rows)
    "#,
  )
}

#[test]
fn keeps_a_literal_below_a_copied_local_and_field_guard() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Paint(canvas, mode, density)
        local id = canvas.Id
        local changed = false
        local oldDensity = density
        if canvas.Size == 'wide' or canvas.Size == 'tall' then
          local x, y = 0, 0
          if mode == 'scaled' then
            canvas.Weight = canvas.Weight * 2
            x = Settings[id].Left * 2
            y = Settings[id].Top * 2
          end
          local left, top = Settings[id].Left, Settings[id].Top
          canvas.Draw(Palette.Mid, Anchor.Left, x - left, 0)
          canvas.Draw(Palette.Mid, Anchor.Top, y - top, 0)
        end
        return
      end
    "#,
  )
}

#[test]
fn closes_literal_locals_declared_before_the_first_capture_in_their_scope() -> Result<()> {
  check_executable_roundtrip(
    r#"
      do
        local options = {{false, true}, {true, false}, {true, true}}
        local format, offset = 3, 4
        function ReadOptions() return options end
        function AnyOptions() return #options > 0 end
        local dirty = true
        function NeedsUpdate() return dirty end
        function Next() end
        local function readNumbers() return format, offset end
        local enabled = true
        function Enabled() return enabled end
        function Disabled() return not enabled end
        Attach('enabled', function() return enabled end)
        Attach('numbers', function() return readNumbers(), enabled end)
      end

      function Ready() return true end
      function Work() return false end
      local function Review() end
      function Install() end
      Attach('review', Review)
    "#,
  )
}

#[test]
fn closes_callbacks_declared_before_the_first_capture_in_their_scope() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local handlers = {}
      do
        local options = {
          [Keys.Primary] = { weight = 2, size = 3 },
          [Keys.Secondary] = { weight = 5, size = 6 },
        }
        local function empty() return false end
        local function read() return options end
        local function reset() return empty end
        handlers.Options = function() return options end
        handlers.Action = function() return read, reset end
        handlers.Other = function() return handlers end
        handlers.Close = function() end
      end

      App.Ready = function() return handlers end
      App.Stop = function() return false end
      return handlers
    "#,
  )
}

#[test]
fn groups_short_circuit_tests_before_a_break_with_elseif_arms() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Choose(rows)
        for index = 1, #rows do
          local row = rows[index]
          local state = Decode(row.Item)
          if state and (state.Rank > 0 or CanUse(row)) then
            break
          elseif row.Dismissed then
            break
          elseif row.Pending then
            Save(row)
          end
        end
        return rows
      end
    "#,
  )
}

#[test]
fn keeps_comparison_operands_below_a_boolean_updated_in_the_branch() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Check(source, kind, status)
        if status == 'ready' then
          local limit = Threshold('recent', 8, 9, 10)
          local time = Now()
          if time < limit then
            local accepted = false
            if kind == 'all' or kind == 'visible' or kind == 'preview' then
              accepted = true
            end
            if accepted then
              source.Apply('visible', 'first', 'last')
            end
          end
        end
        return Finish()
      end

      function CheckUnless(source, kind, status)
        if status == 'ready' then
          local limit = Threshold('recent', 8, 9, 10)
          local time = Now()
          if time < limit then
            local accepted = true
            if kind == 'hidden' then accepted = false end
            if not accepted then
              source.Apply('visible', 'first', 'last')
            end
          end
        end
        return Finish()
      end
    "#,
  )
}

#[test]
fn retains_comparison_locals_below_branch_operands() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Record(items, expected, sample)
        for index = 1, #items do
          local item = items[index]
          local detail = item.Entry
          if detail then
            local key = detail.Name
            if key == expected.Name then
              local elapsed = (sample or 0) - Now()
              local seconds, minutes, hours = 0, 0, 0
              seconds = math.floor(elapsed / 60)
              elapsed = elapsed - seconds * 60
              minutes = math.floor(elapsed / 60)
              hours = math.floor(elapsed / 3600)
              Save(item, seconds, minutes, hours)
            end
          end
        end
      end

      function Find(items, name)
        local selected
        for index = 1, #items do
          local item = items[index]
          local detail = item.Entry
          if detail then
            local current = detail.Name
            if current == name then
              selected = item
              Report(selected)
              break
            end
          end
        end
        if not selected then return end
        return selected
      end
    "#,
  )
}

#[test]
fn recovers_parallel_field_writes_before_a_call_with_a_callback_field() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Measure(widget, gap)
        local result = {}
        local x, y = widget:Origin()
        local w, h = widget:Size()
        local step = gap:Width()
        result.width = w - step
        result.left, result.height = x + 7, y + h
        Present(result, {
          style = Theme.Default,
          onClose = function() return widget end,
        })
      end
    "#,
  )
}

#[test]
fn retains_matching_unused_literals_after_nested_guards() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Configure(label)
        local item = Resolve(label)
        if not item then return end
        local light = item.Read('light')
        local dark = item.Read('dark')
        if item.Read('theme') == 'bright' then
          item.Set('palette', dark)
          if item.Has('edge', 'outer') then
            item.Set('edge', 'soft')
          end
          local unused = 'ready'
        else
          item.Set('palette', light)
          if item.Has('edge', 'outer') then
            item.Set('edge', 'hard')
          end
          local unused = 'ready'
        end
      end
    "#,
  )
}

#[test]
fn ends_a_guard_scope_before_a_later_branch_reuses_its_call_frame() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Update(handle)
        local item = Resolve(handle)
        if not item then return end

        local changed = false
        do
          local state = item.State()
          if not state then
            changed = true
          elseif State.IsExpired(state) then
            changed = true
          else
            local metadata = item.Read('info', 'revision')
            if not metadata then
              changed = true
            else
              local expected = item.Version + item.Build + item.Patch
              if metadata.Revision ~= expected then
                changed = true
              elseif item.Owner() ~= 'default' then
                changed = true
              elseif item.Environment ~= App.Environment then
                changed = true
              end
            end
          end
        end
        if changed then item.Write('info', 'revision') end
      end
    "#,
  )
}

#[test]
fn keeps_callback_slots_local_to_consecutive_closed_scopes() -> Result<()> {
  check_executable_roundtrip(
    r#"
      do
        local enabled = true
        local function first() return enabled end
        Watch('on', first)
        Watch('off', first)
        function ReadFirst() return enabled, first end
        local function other() return 5 end
        Watch('off', other)
        local function nested() return other end
        Watch('next', nested)
      end

      do
        local enabled = true
        local function second() return enabled end
        Watch('on', second)
        Watch('off', second)
      end

      do
        local enabled = true
        local function third() return enabled end
        Watch('on', third)
        Watch('off', third)
      end

      local function finished() return false end
      Watch('on', finished)
      Watch('off', finished)
    "#,
  )
}

#[test]
fn closed_locals_keep_sibling_writes_and_separate_loop_iterations() -> Result<()> {
  let fixture = include_str!("corpus/fixtures/captured_locals.lua");
  check(
    fixture,
    r#"
    local out = {}
    local function check(get, put, last)
      table.insert(out, tostring(get()))
      put(false)
      assert(get() == false)
      put(nil)
      assert(get() == nil)
      table.insert(out, tostring(last()))
    end
    check(Straight(10))
    check(Branch(true, 20))
    check(Branch(false, 30))
    local n, g, c = Numeric(), Generic({"a", "b", "c"}), Counters()
    c[2][1](7)
    c[1][1](-1)
    for i = 1, 3 do
      local value, index = c[i][2]()
      table.insert(out, n[i]() .. g[i]() .. ":" .. value .. ":" .. index)
    end
    return table.concat(out, ",")
  "#,
    &[
      "function Straight(",
      "function Branch(",
      " in ",
      "return function(",
    ],
  )?;
  let lua = Lua::new();
  let chunk = Chunk::decode(&lua.load(fixture).into_function()?.dump(false))?;
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  let source = String::from_utf8(source)?;
  let loops = source
    .split_once("function Numeric(")
    .unwrap()
    .1
    .split_once("function Counters(")
    .unwrap()
    .0;
  assert!(!loops.contains("Cell"), "{loops}");
  Ok(())
}

#[test]
fn scopes_callbacks_in_slots_reused_after_an_iterator() -> Result<()> {
  let exercise = r#"
    local alpha = {name = 'alpha', value = 1}
    local beta = {name = 'beta', value = 2, enabled = true}
    local gamma = {name = 'gamma', value = 3}
    local delta = {name = 'delta', value = 4, enabled = true}
    local inspected, updates = {}, {}
    local callbacks = Build({{options = {alpha, beta, gamma}}, {options = {gamma}},
                             {options = {delta}}}, function(option)
      inspected[#inspected + 1] = option.name
      return option.enabled
    end, function(name, value)
      updates[#updates + 1] = name .. ':' .. value
    end)
    assert(table.concat(inspected, ',') == 'alpha,beta,gamma,delta')
    assert(#callbacks == 4)
    assert(callbacks[4].set(8) == 8 and callbacks[1].set(5) == 5)
    local name, value = callbacks[1].get()
    assert(name == 'alpha' and value == 5 and alpha.value == 5)
    name, value = callbacks[4].get()
    assert(name == 'delta' and value == 8 and delta.value == 8)
    return table.concat(updates, ',')
  "#;
  let lua = Lua::new();
  for (header, option) in [
    ("_, option in ipairs(group.options)", "option"),
    ("index = 1, #group.options", "group.options[index]"),
  ] {
    for (initial, selected, test) in [
      ("false", "true", "selected"),
      ("nil", "7", "selected"),
      ("0", "1", "selected == 1"),
    ] {
      let sample = format!(
        "function Build(groups, enabled, record)
           local callbacks = {{}}
           for _, group in ipairs(groups) do
             local selected = {initial}
             for {header} do
               if enabled({option}) then
                 selected = {selected}
                 break
               end
             end
             local function set(option, value)
               record(option.name, value)
               option.value = value
               return option.value
             end
             local function get(option)
               return option.name, option.value
             end
             if {test} then
               for _, option in ipairs(group.options) do
                 callbacks[#callbacks + 1] = {{
                   set = function(value) return set(option, value) end,
                   get = function() return get(option) end,
                 }}
               end
             end
           end
           return callbacks
         end"
      );
      check_executable_roundtrip(&sample)?;
      check(&sample, exercise, &["local function "])?;
      let chunk = Chunk::decode(&lua.load(&sample).into_function()?.dump(true))?;
      let mut source = Vec::new();
      reconstruct_with_optimization(&chunk, &mut source, OptimizationLevel::Readable)?;
      let source = String::from_utf8(source)?;
      assert!(!source.contains("Cell"), "{source}");
    }
  }
  Ok(())
}

#[test]
fn loop_exits_preserve_captured_iterator_lifetimes() -> Result<()> {
  for iterator in [
    "item = 1, #items",
    "_, item in ipairs(items)",
    "_, item in pairs(items)",
  ] {
    for (before, after) in [
      ("", ""),
      ("if item == stop then break end", ""),
      ("", "if item == stop then break end"),
      ("", "if item == stop then return results end"),
    ] {
      for callback in ["", ", read = function() return item end"] {
        for (setup, selected) in [
          ("", "item == config.current"),
          ("local current = config.current", "item == current"),
        ] {
          let sample = format!(
            r#"
            local config = {{current = 2}}
            function Choose(items, stop)
              local results = {{}}
              for {iterator} do
                {before}
                {setup}
                local entry = {{label = item, selected = {selected}{callback}}}
                table.insert(results, entry)
                {after}
              end
              return results
            end
          "#,
          );
          let exercise = r#"
            local trace = {}
            for _, stop in ipairs({0, 1, 2, 3}) do
              local results = Choose({1, 2, 3}, stop)
              table.insert(trace, tostring(#results))
              for _, entry in ipairs(results) do
                assert(entry.selected == (entry.label == 2))
                if entry.read then assert(entry.read() == entry.label) end
                table.insert(trace, tostring(entry.label))
              end
            end
            return table.concat(trace, ",")
          "#;
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(&sample, exercise, &["function Choose(", "table.insert("])
            .with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn nested_breaks_close_only_the_iterations_they_exit() -> Result<()> {
  let sample = r#"
    function Nested(stop)
      local out = {}
      for i = 1, 3 do
        for j = 1, 3 do
          out[#out + 1] = function(delta)
            i = i + delta
            j = j - delta
            return i, j
          end
          if j == stop then break end
        end
        if i == stop then break end
      end
      return out
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
    local callbacks = Nested(2)
    assert(#callbacks == 4)
    local i, j = callbacks[1](10)
    assert(i == 11 and j == -9)
    i, j = callbacks[2](0)
    assert(i == 11 and j == 2)
    i, j = callbacks[3](0)
    assert(i == 2 and j == 1)
    i, j = callbacks[1](0)
    assert(i == 11 and j == -9)
    return #callbacks
  "#,
    &["function Nested(", "break"],
  )
}

#[test]
fn sibling_loops_can_capture_the_same_register_independently() -> Result<()> {
  let sample = r#"
    function Choose(items, ascending, stop)
      local callbacks = {}
      if ascending then
        for _, value in ipairs(items) do
          callbacks[#callbacks + 1] = function() return value end
          if value == stop then break end
        end
      else
        for _, value in pairs(items) do
          callbacks[#callbacks + 1] = function() return value end
          if value == stop then break end
        end
      end
      return callbacks
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
    local out = {}
    for _, stop in ipairs({0, 1, 2}) do
      for _, ascending in ipairs({true, false}) do
        local callbacks = Choose({1, 2, 3}, ascending, stop)
        for _, read in ipairs(callbacks) do table.insert(out, read()) end
      end
    end
    return table.concat(out, ",")
  "#,
    &[" in ipairs(", " in pairs("],
  )
}

#[test]
fn generated_for_headers_keep_controls_separate_from_later_captures() -> Result<()> {
  let prelude = r#"
    Events, Trace = {}, {}
    function Start()
      Trace[#Trace + 1] = "start"
      return {Callback = function(x) return x + 10 end, Events = EventsFor}
    end
    function EventsFor(state, values)
      Trace[#Trace + 1] = "factory"
      return function(list, previous)
        local item = list[previous]
        if item then
          Trace[#Trace + 1] = item
          return previous + 1, item
        end
      end, values, 1
    end
    function Low() Trace[#Trace + 1] = "low"; return 1 end
    function High() Trace[#Trace + 1] = "high"; return 3 end
    function Step() Trace[#Trace + 1] = "step"; return 1 end
    function Stop(event)
      Trace[#Trace + 1] = tostring(event)
      return event == 2 or event == "two"
    end
    function Dispatch(a, b, c)
      if type(a) == "table" then return b .. a.Callback(c) end
      return a .. b
    end
  "#;
  let exercise = r#"
    local out = {table.concat(Trace, ",")}
    for _, event in ipairs({"one", "two", "three", 1, 2, 3}) do
      if Events[event] then out[#out + 1] = Events[event](7) end
    end
    out[#out + 1] = table.concat({Publish(3)}, ",")
    return table.concat(out, "|")
  "#;
  for header in [
    r#"_, event in ipairs({"one", "two", "three"})"#,
    r#"_, event in EventsFor(state, {"one", "two", "three"})"#,
    r#"_, event in state:Events({"one", "two", "three"})"#,
    "event = Low(state), High(state), Step(state)",
  ] {
    for returned in ["first(x), second(x), third(x), fourth(x), fifth(x)", "x"] {
      for shared in ["state, ", ""] {
        for exit in ["if Stop(event) then break end", ""] {
          let sample = format!(
            r#"
            local state = Start()
            for {header} do
              Events[event] = function(...) return Dispatch({shared}event, ...) end
              {exit}
            end
            local function first(x) return state.Callback(x) end
            local function second(x) return 2 * x end
            local function third(x) return 3 * x end
            local function fourth(x) return 4 * x end
            local function fifth(x) return 5 * x end
            function Publish(x) return {returned} end
            "#,
          );
          check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
          check(
            &format!("{prelude}\n{sample}"),
            exercise,
            &["function Publish("],
          )
          .with_context(|| sample.clone())?;
        }
      }
    }
  }
  Ok(())
}

#[test]
fn break_that_keeps_an_iterator_capture_open_preserves_register_reuse() -> Result<()> {
  let lua = Lua::new();
  let bytes = lua
    .load(
      r#"
      function Escaped(stop)
        local out = {}
        for i = 1, 3 do
          out[#out + 1] = function() return i end
          if i == stop then break end
        end
        for i = 1, 3 do
          out[#out + 1] = function() return i end
          if i == stop then break end
        end
        sink(88, 79, 70, 61)
        return out
      end
    "#,
    )
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&bytes)?;
  let code = &mut chunk.main.children[0].code;
  let close = code
    .iter()
    .enumerate()
    .filter(|(_, word)| *word & 63 == 35)
    .nth(2)
    .unwrap()
    .0;
  assert_eq!(code[close + 1] & 63, 22);
  // Both loops use the same slot. Leave the second break's upvalue open
  // so a later write changes its value but none of the first loop's values.
  let iterator = ((code[close] >> 6) & 255) + 3;
  code[close] = abc(0, iterator, iterator, 0);
  strip_debug(&mut chunk.main);
  let exercise = r#"
    function sink() end
    local out = Escaped(2)
    return table.concat({out[1](), out[2](), out[3](), out[4]()}, ",")
  "#;
  let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
  assert_eq!(expected, "1,2,1,70");
  for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
    assert_eq!(
      run(&recovered, exercise)?,
      expected,
      "{}",
      String::from_utf8_lossy(&recovered)
    );
  }
  Ok(())
}

#[test]
fn break_that_keeps_a_body_capture_open_preserves_later_writes() -> Result<()> {
  let lua = Lua::new();
  let bytes = lua
    .load(
      r#"
      function Probe(stop)
        local callbacks = {}
        for item = 1, 3 do
          local value = item * 10
          callbacks[item] = function() return value end
          if item == stop then break end
        end
        local a, b, c, d, replacement = 11, 22, 33, 44, 55
        return callbacks, a, b, c, d, replacement
      end
      "#,
    )
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&bytes)?;
  let code = &mut chunk.main.children[0].code;
  let break_close = code.iter().position(|word| word & 63 == 35).unwrap();
  assert_eq!(code[break_close + 1] & 63, 22);
  let body_slot = ((code[break_close] >> 6) & 255) + 4;
  // The terminal close still exists. The taken break keeps the captured
  // slot live until the parent returns, so the later assignment reaches it.
  code[break_close] = abc(0, body_slot, body_slot, 0);
  strip_debug(&mut chunk.main);
  let exercise = "local out = Probe(2); return out[1]() .. ',' .. out[2]()";
  let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
  assert_eq!(expected, "10,55");
  for mode in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut recovered = Vec::new();
    reconstruct_with_optimization(&chunk, &mut recovered, mode)?;
    assert_eq!(
      run(&recovered, exercise)?,
      expected,
      "{}",
      String::from_utf8_lossy(&recovered)
    );
  }
  Ok(())
}

#[test]
fn keeps_menu_callbacks_bound_to_their_iterator_values() -> Result<()> {
  let sample = r#"
    function BuildMenu(control, mapRows)
      local name = control:GetName()
      if control.kindFlag then
        Select(control)
      elseif name == "Map" then
        local root = control:GetRoot()
        local menu = {options = {}}
        for _, row in ipairs(mapRows) do
          local option = {
            label = row.name,
            choose = function()
              root.map = row.id
              return row.name
            end,
          }
          table.insert(menu.options, option)
        end
        Popup(menu)
      else
        Fallback(control)
      end
    end
  "#;
  let exercise = r#"
    local panel, menu = {}, nil
    function Popup(value) menu = value end
    local control = {
      GetName = function() return "Map" end,
      GetRoot = function() return panel end,
    }
    BuildMenu(control, {{id = 5, name = "West"}, {id = 7, name = "East"}})
    assert(menu.options[1].label == "West" and menu.options[2].label == "East")
    assert(menu.options[2].choose() == "East" and panel.map == 7)
    assert(menu.options[1].choose() == "West" and panel.map == 5)
    return menu.options[1].label
  "#;
  check(sample, exercise, &[" in ipairs(", "table.insert("])?;
  check_executable_roundtrip(sample)?;

  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  strip_debug(&mut chunk.main);
  for optimization in [OptimizationLevel::Roundtrip, OptimizationLevel::Readable] {
    let mut source = Vec::new();
    reconstruct_with_optimization(&chunk, &mut source, optimization)?;
    let source = String::from_utf8(source)?;
    assert!(!source.contains("Cell"), "{source}");
  }
  Ok(())
}

#[test]
fn captured_siblings_keep_their_search_locals_in_each_branch() -> Result<()> {
  let sample = r#"
    function Changed(control)
      local name = control:GetName()
      if name == "search" then
        if control:GetText() == "" then
          local parent = control:GetParent()
          parent:ShowPlaceholder()
          parent:HideClearButton()
        end
      elseif name == "near" then
        local source = control
        Schedule(function()
          return source:GetName()
        end)
      elseif name == "far" then
        local source = control
        Schedule(function()
          return source:GetName()
        end)
      end
    end
  "#;
  check(
    sample,
    r#"
      local tasks, events = {}, {}
      function Schedule(callback) tasks[#tasks + 1] = callback end
      local owner = {
        ShowPlaceholder = function() events[#events + 1] = "show" end,
        HideClearButton = function() events[#events + 1] = "hide" end,
      }
      local function input(name, text)
        return {
          GetName = function() return name end,
          GetText = function() return text end,
          GetParent = function() return owner end,
        }
      end
      Changed(input("near"))
      Changed(input("search", ""))
      Changed(input("far"))
      Changed(input("search", "populated"))
      assert(#tasks == 2 and table.concat(events, ",") == "show,hide")
      assert(tasks[2]() == "far" and tasks[1]() == "near")
      return table.concat(events, ",")
    "#,
    &[":GetParent()", ":HideClearButton()"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn block_and_lexical_closures_can_write_the_same_closed_local() -> Result<()> {
  let lua = Lua::new();
  let original = lua
    .load(
      r#"
    function shared()
      local read, write
      for i = 1, 1 do
        local number = i + 6
        read = function() return number end
        write = function(x) number = x end
      end
      local nextNumber = 23
      return read, write, function() return nextNumber end
    end
  "#,
    )
    .into_function()?
    .dump(false);
  let exercise = r#"
    local read, write, last = shared()
    assert(read() == 7)
    write(false)
    assert(read() == false)
    write(31)
    return tostring(read()) .. "/" .. tostring(last())
  "#;
  for child in 0..2 {
    let mut chunk = Chunk::decode(&original)?;
    // The VM accepts more fixed parameters than the source parser can
    // declare. Unused trailing parameters select the block backend for
    // this child while preserving its instructions and captures.
    chunk.main.children[0].children[child].signature[1] = 201;
    chunk.main.children[0].children[child].signature[3] = 202;
    let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
    let mut bytes = Vec::new();
    reconstruct(&chunk, &mut bytes)?;
    let text = String::from_utf8(bytes)?;
    assert!(
      text.contains("function shared(") && text.contains("local code ="),
      "{text}"
    );
    assert_eq!(run(text.as_bytes(), exercise)?, expected);
  }
  Ok(())
}

#[test]
fn a_conditional_close_can_detach_a_captured_parameter() -> Result<()> {
  let lua = Lua::new();
  let original = lua
    .load(
      r#"
    function example(p, close)
      local old = function(x) if x then p = x end return p end
      local token
      if close then
        local n = 3
        token = function() return n end
      end
      p = p + 2
      local now = function(x) if x then p = x end return p end
      return old, now, token
    end
  "#,
    )
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&original)?;
  // Widen the compiler's CLOSE to include p on just the taken edge.
  let close = chunk.main.children[0]
    .code
    .iter_mut()
    .find(|w| **w & 63 == 35)
    .unwrap();
  *close = 35;
  let raw = chunk.encode(chunk.layout)?;
  let exercise = r#"
    local function probe(flag)
      local old, now, token = example(10, flag)
      local a, b = old(), now()
      old(30)
      return table.concat({a, b, now(), token and token() or 0}, ',')
    end
    return probe(true) .. '/' .. probe(false)
  "#;
  let expected = run(&raw, exercise)?;
  assert_eq!(expected, "10,12,12,3/12,12,30,0");
  for strip in [false, true] {
    if strip {
      strip_debug(&mut chunk.main);
    }
    let mut source = Vec::new();
    reconstruct(&chunk, &mut source)?;
    assert!(String::from_utf8_lossy(&source).contains("function example("));
    assert_eq!(run(&source, exercise)?, expected);
  }
  Ok(())
}

#[test]
fn grouped_guards_keep_short_circuit_calls_in_bytecode_order() -> Result<()> {
  check(
    include_str!("corpus/fixtures/grouped_guards.lua"),
    r#"
      local records = {}
      on_remove(nil)
      for first=1,3 do
        for second=1,3 do
          for levels=0,3 do
            local calls, n = {}, 0
            on_remove({
              GetMode=function()
                n=n+1; calls[#calls+1]="attachment"; return n==1 and first or second
              end,
              GetOptionLevel=function(id)
                calls[#calls+1]=id; return math.floor(levels / (id==10 and 1 or 2)) % 2
              end,
              activate=function() calls[#calls+1]="activated" end,
            })
            records[#records+1] = table.concat(calls, ",")
          end
        end
      end
      for mask=0,255 do
        local calls = {}
        local result = select_group(function(i)
          calls[#calls+1]=i
          if math.floor(mask/2^(i-1))%2==1 then return 0 end
        end)
        records[#records+1] = result..table.concat(calls)
      end
      for _, active in ipairs({true, false}) do
        for _, used in ipairs({0, 4, 5, 6, 0/0}) do
          local calls = {}
          local fields = {
            active=active, used=used, capacity=10, hasFlag=function() return false end,
            add=function() calls[#calls+1]="added" end, remove=function() calls[#calls+1]="removed" end
          }
          eligible(setmetatable({}, {__index=function(_,k) calls[#calls+1]=k return fields[k] end}))
          records[#records+1] = table.concat(calls, ",")
        end
      end
      return table.concat(records, "/")
    "#,
    &[
      ".GetMode() == 1 and ",
      "\n      or ",
      "elseif ",
      ".used >= 0.5 * ",
    ],
  )
}

#[test]
fn guards_share_a_return_after_a_comparison_with_a_fallback() -> Result<()> {
  let sample = r#"
    function Accept(record, value)
      if not record or value < (record.limit or 3) then
        return
      end
      Record(value)
    end

    function Reset(record, value, state)
      if not record or value < (record.limit or DefaultLimit()) or value == 11 then
        state.count = 0
        Record(value)
        return
      end
      state.count = value
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
      local calls = {}
      function Record(value) calls[#calls + 1] = "record:" .. value end
      function DefaultLimit() calls[#calls + 1] = "default"; return 5 end
      for _, limit in ipairs({false, 0, 5}) do
        local record = setmetatable({}, {__index = function(_, key)
          calls[#calls + 1] = key
          return limit
        end})
        for _, value in ipairs({0, 4, 11}) do
          local state = {}
          Accept(record, value)
          Reset(record, value, state)
          calls[#calls + 1] = state.count
        end
      end
      Accept(nil, 9)
      Reset(nil, 9, {})
      return table.concat(calls, ',')
    "#,
    &[],
  )
}

#[test]
fn reversed_comparisons_preserve_lookup_and_metamethod_order() -> Result<()> {
  check(
    "function compare(t) return t.left > t.right, t.left >= t.right, not (t.left < t.right) end",
    r#"
      local logs = {}
      for _, useLE in ipairs({false, true}) do
        local meta = {__lt=function(a,b) logs[#logs+1]=a.name.."<"..b.name return true end}
        if useLE then meta.__le=function(a,b) logs[#logs+1]=a.name.."<="..b.name return false end end
        local t=setmetatable({}, {__index=function(_, name)
          logs[#logs+1]=name; return setmetatable({name=name},meta)
        end})
        local a,b,c=compare(t)
        logs[#logs+1]=tostring(a)..tostring(b)..tostring(c)
      end
      return table.concat(logs, ",")
    "#,
    &[".left > ", ".left >= "],
  )
}

#[test]
fn nested_branches_share_a_join_and_skip_dead_code() -> Result<()> {
  check(
    include_str!("corpus/fixtures/shared_join.lua"),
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
    include_str!("corpus/fixtures/guards.lua"),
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
fn generated_logical_values_keep_their_join_before_a_truth_test() -> Result<()> {
  let exercise = r#"
    local trace = {}
    function Record(value) trace[#trace + 1] = type(value) .. ":" .. tostring(value) end
    function Check(value) Record("check"); Record(value); return value end
    function Number(value) Record("number"); return value and 4 or 0 end
    function Predicate(value) Record("predicate"); Record(value); return value end
    function FinishValue(value) Record("finish"); return value end
    function Save(value) Record("save"); return value end
    local values = {false, true, 0, "nil"}
    local current
    Holder = setmetatable({}, {__index = function(_, key)
      Record(key)
      if key == "read" then
        return function(self, value)
          assert(self == Holder)
          return Predicate(value)
        end
      end
      return current
    end})
    for _, a in ipairs(values) do
      if a == "nil" then a = nil end
      for _, b in ipairs(values) do
        if b == "nil" then b = nil end
        current = b
        Record(Probe(a, b))
      end
    end
    return table.concat(trace, ",")
  "#;
  let branch = |test: &str| {
    format!(
      "if {test} then\n  local flag = b or false\n  Record(flag)\n  return flag\nend\nreturn a"
    )
  };
  for expression in [
    "Check(a) == true or Predicate(b)",
    "Check(a) == true and Predicate(b)",
    "Check(a) ~= false and Predicate(b)",
    "Number(a) > 3 or Predicate(b)",
    "Number(a) <= 3 and Predicate(b)",
    "Check(a) or Predicate(b)",
    "Check(a) and Predicate(b)",
    "not Check(a) or Predicate(b)",
    "(Check(a) == true and Predicate(b)) or FinishValue(b)",
    "(Number(a) > 3 and Check(a) ~= false) or Predicate(b)",
    "Check(a) and Number(a) > 3 and Predicate(b)",
    "Check(a) or Number(b) > 3",
    "Check(a) == true or Holder.value",
    "Check(a) == true or Holder:read(b)",
    "Check(a) == true or b",
    "Check(a) == true or false",
  ] {
    let stored = format!("local result = {expression}");
    for body in [
      format!("{stored}\n{}", branch("not result")),
      format!("{stored}\n{}", branch("result")),
      format!(
        "if a then\n{stored}\n{}\nend\nreturn b",
        branch("not result")
      ),
      format!("{stored}\n{}", branch("result and FinishValue(a)")),
      format!(
        "local result = Save(a)\nresult = {expression}\n{}",
        branch("not result")
      ),
      format!("{stored}\nif result then Record(result) end\nreturn result"),
      format!("return {expression}"),
      branch(&format!("not ({expression})")),
      branch(&format!("({expression})")),
    ] {
      let sample = format!("function Probe(a, b)\n{body}\nend");
      check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
      check(&sample, exercise, &[]).with_context(|| sample.clone())?;
    }
  }
  for fallback in ["Predicate(b)", "Holder:read(b)", "{}"] {
    for condition in ["result", "not result"] {
      let sample = format!(
        "function Probe(a, b)\nlocal result = Save(a)\nif {condition} then result = {fallback} end\n{}\nend",
        branch("result")
      );
      check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
      check(&sample, exercise, &[]).with_context(|| sample.clone())?;
    }
  }
  Ok(())
}

#[test]
fn reconstructs_compound_while_guards_with_a_shared_exit() -> Result<()> {
  let sample = r#"
    function Drain(queue)
      local index = 1
      local total = 0
      while queue.Peek(index) and queue.Peek(index).ready ~= nil do
        local entry = queue.Peek(index)
        if entry.ready then
          total = total + entry.value
          index = index + 1
        else
          queue.Remove(index)
        end
      end
      return total
    end
  "#;
  let exercise = r#"
    local trace = {}
    local function record(name, fields)
      return setmetatable({}, {__index = function(_, field)
        trace[#trace + 1] = name .. "." .. field
        return fields[field]
      end})
    end
    local function queue(items)
      return {
        Peek = function(index)
          trace[#trace + 1] = "peek:" .. index
          return items[index]
        end,
        Remove = function(index)
          trace[#trace + 1] = "remove:" .. index
          table.remove(items, index)
        end,
      }
    end
    assert(Drain(queue({})) == 0)
    assert(Drain(queue({
      record("expired", {ready = false}),
      record("ready", {ready = 0, value = 7}),
      record("waiting", {}),
      record("unread", {ready = true, value = 99}),
    })) == 7)
    local actual = table.concat(trace, ",")
    assert(actual == "peek:1,peek:1,peek:1,expired.ready,peek:1,expired.ready,remove:1,"
      .. "peek:1,peek:1,ready.ready,peek:1,ready.ready,ready.value,peek:2,peek:2,waiting.ready")
    return actual
  "#;
  check(sample, exercise, &[" and ", ".ready ~= nil do"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn reconstructs_a_short_circuit_break_in_iterator_loops() -> Result<()> {
  let sample = r#"
    function CountNumbered(records, limit)
      local sum = 0
      for index = 1, limit do
        if not (records[index] and records[index].enabled and records[index].value) then
          break
        end
        sum = sum + records[index].value
      end
      return sum
    end

    function CountEntries(records)
      local sum = 0
      for _, entry in ipairs(records) do
        if not (entry and entry.enabled and entry.value) then
          break
        end
        sum = sum + entry.value
      end
      return sum
    end
  "#;
  let exercise = r#"
    local reads = {}
    local function entry(name, enabled, value)
      return setmetatable({}, {__index = function(_, field)
        reads[#reads + 1] = name .. "." .. field
        if field == "enabled" then return enabled end
        assert(enabled and field == "value")
        return value
      end})
    end
    local good = entry("ready", true, 9)
    local disabled = entry("disabled", false)
    local noValue = entry("empty", true)
    local unread = setmetatable({}, {__index = function() error("iteration continued after break") end})
    assert(CountNumbered({}, 2) == 0 and #reads == 0)
    assert(CountNumbered({good, disabled, unread}, 3) == 9)
    assert(CountEntries({good, noValue, unread}) == 9)
    local trace = table.concat(reads, ",")
    assert(trace == "ready.enabled,ready.value,ready.value,disabled.enabled,ready.enabled,ready.value,ready.value,empty.enabled,empty.value")
    return trace
  "#;
  check(sample, exercise, &["break"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_an_else_break_after_the_last_guard_in_a_for_loop() -> Result<()> {
  let sample = r#"
    function CountRecent(records, now, age)
      local total = 0
      for index = #records, 1, -1 do
        if not (records[index] and records[index].kind and records[index].time) then
          break
        end
        if now - records[index].time < age then
          if records[index].kind == "queued" then total = total + 1 end
        else
          break
        end
      end
      return total
    end

    function CountRecentEntries(records, now, age)
      local total = 0
      for _, record in ipairs(records) do
        if not (record and record.kind and record.time) then
          break
        end
        if now - record.time < age then
          if record.kind == "queued" then total = total + 1 end
        else
          break
        end
      end
      return total
    end
  "#;
  let exercise = r#"
    local reads = {}
    local function record(kind, time)
      local values = {kind = kind, time = time}
      return setmetatable({}, {__index = function(_, field)
        reads[#reads + 1] = kind .. "." .. field
        return values[field]
      end})
    end
    local queued = record("queued", 99)
    local ignored = record("ignored", 90)
    local stale = record("stale", 50)
    local unread = setmetatable({}, {__index = function() error("read after loop exit") end})
    assert(CountRecent({unread, stale, queued, ignored}, 100, 35) == 1)
    assert(CountRecentEntries({ignored, queued, stale, unread}, 100, 35) == 1)
    assert(CountRecentEntries({record("missing"), unread}, 100, 35) == 0)
    local trace = table.concat(reads, ",")
    local oneLoop = "ignored.kind,ignored.time,ignored.time,ignored.kind,queued.kind,queued.time,queued.time,queued.kind,stale.kind,stale.time,stale.time"
    assert(trace == oneLoop .. "," .. oneLoop .. ",missing.kind,missing.time")
    return trace
  "#;
  check(sample, exercise, &["break"])?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_a_shared_break_after_a_conditional_loop_body() -> Result<()> {
  let sample = r#"
    function SendEvent(source, wanted)
      local entries = source.GetEntries()
      if not entries then return end
      local row = nil
      for _, entry in pairs(entries) do
        if entry.id == wanted then
          row = GetRow(entry.key)
          if row then row.Fire(2001, 0, 4) end
          break
        end
      end
    end

    function SendWithEarlyBreak(source, wanted)
      local entries = source.GetEntries()
      if not entries then return end
      local row = nil
      for _, entry in pairs(entries) do
        if entry.id == wanted then
          row = GetRow(entry.key)
          if not row then break end
          row.Fire(2001, 0, 4)
          break
        end
      end
    end

    function SendNumbered(entries, wanted)
      local row = nil
      for index = 1, #entries do
        local entry = entries[index]
        if entry.id == wanted then
          row = GetRow(entry.key)
          if row then row.Fire(2001, 0, 4) end
          break
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local function run(callback, found)
        local trace = {}
        function GetRow(key)
          assert(key == "match", "iteration continued after the first match")
          trace[#trace + 1] = key
          if found then
            return {Fire = function(event, first, second)
              assert(event == 2001 and first == 0 and second == 4)
              trace[#trace + 1] = "fire"
            end}
          end
        end
        callback({{id = 1}, {id = 2, key = "match"}, {id = 2, key = "unread"}}, 2)
        return table.concat(trace, ",")
      end
      pairs = ipairs
      SendEvent({GetEntries = function() end}, 2)
      for _, send in ipairs({SendEvent, SendWithEarlyBreak}) do
        local function wrapped(entries, wanted)
          send({GetEntries = function() return entries end}, wanted)
        end
        assert(run(wrapped, true) == "match,fire" and run(wrapped, false) == "match")
      end
      assert(run(SendNumbered, true) == "match,fire" and run(SendNumbered, false) == "match")
      return "checked"
    "#,
    &["break"],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn recovers_breaks_forwarded_past_an_outer_else() -> Result<()> {
  let sample = r#"
    function Dispatch(member, primary)
      if primary then
        for index = 1, 2 do
          if not member.GetMarker(index) then
            member.AddMarker(index)
            local marker = member.GetMarker(index)
            if marker then
              marker.owner = member.id
              if index == 1 then
                Notify(member, index)
                break
              end
              NotifyOther(member, index)
            end
            break
          end
        end
      else
        Fallback(member)
      end
    end
  "#;
  let explicit_else = sample.replace(
    "              NotifyOther(member, index)\n            end\n            break",
    "              NotifyOther(member, index)\n            else\n              break\n            end",
  );
  assert_ne!(sample, explicit_else);
  let exercise = r#"
      local function run(primary, firstOccupied, acceptsMarker)
        local trace = {}
        local markers = {[1] = firstOccupied and {} or nil}
        local member = {id = 28}
        function member.GetMarker(index)
          trace[#trace + 1] = "get:" .. index
          return markers[index]
        end
        function member.AddMarker(index)
          trace[#trace + 1] = "add:" .. index
          if acceptsMarker then markers[index] = {} end
        end
        function Notify(actor, index)
          assert(actor == member and index == 1 and markers[index].owner == 28)
          trace[#trace + 1] = "notify"
        end
        function NotifyOther(actor, index)
          assert(actor == member and index == 2 and markers[index].owner == 28)
          trace[#trace + 1] = "other"
        end
        function Fallback(actor)
          assert(actor == member)
          trace[#trace + 1] = "fallback"
        end
        Dispatch(member, primary)
        return table.concat(trace, ",")
      end
      assert(run(true, false, true) == "get:1,add:1,get:1,notify")
      assert(run(true, true, true) == "get:1,get:2,add:2,get:2,other")
      assert(run(true, false, false) == "get:1,add:1,get:1")
      assert(run(false, false, false) == "fallback")
      return "checked"
    "#;
  for variant in [sample, explicit_else.as_str()] {
    check(variant, exercise, &["break"])?;
    check_executable_roundtrip(variant)?;
  }
  Ok(())
}

#[test]
fn generated_loop_guards_recover_forwarded_break_arms() -> Result<()> {
  let exercise = r#"
    local trace, saved = {}, {}
    local function record(event, value)
      trace[#trace + 1] = event .. ":" .. tostring(value)
    end
    function Read(mode, i)
      record("read", mode .. "/" .. i)
      if (mode + i) % 4 == 0 then return false end
      local flags = {ready = (mode + i) % 3 ~= 0, rank = mode + i}
      return setmetatable({id = i}, {__index = function(self, key)
        record("lookup", self.id .. "/" .. key)
        return flags[key]
      end})
    end
    function Rows(mode)
      return {Read(mode, 1), Read(mode, 2), Read(mode, 3)}
    end
    function Outer(mode, i)
      record("outer", mode .. "/" .. i)
      return (mode + i) % 2 == 0
    end
    function Gate(row, i)
      record("gate", type(row) == "table" and row.id or row)
      return i % 2 == 0
    end
    function Mark(row, i) record("mark", i) end
    function Next(i) record("next", i) end
    function Done(i)
      record("done", i)
      return i >= 3
    end
    function Keep(fn)
      record("keep", fn())
      saved[#saved + 1] = fn
    end
    for mode = 0, 5 do Probe(mode) end
    for _, fn in ipairs(saved) do record("saved", fn()) end
    return table.concat(trace, ",")
  "#;
  for (header, close) in [
    ("for i = 1, 3 do\nlocal row = Read(mode, i)", "end"),
    ("for i, row in ipairs(Rows(mode)) do", "end"),
    (
      "local i = 0\nwhile i < 3 do\ni = i + 1\nlocal row = Read(mode, i)",
      "end",
    ),
    (
      "local i = 0\nrepeat\ni = i + 1\nlocal row = Read(mode, i)",
      "until Done(i)",
    ),
  ] {
    for test in [
      "row",
      "row and row.ready",
      "row and row.rank > 2",
      "row and (row.ready or Gate(row, i))",
    ] {
      for arm in [
        format!("if {test} then Mark(row, i) else break end\nNext(i)"),
        format!(
          "if Outer(mode, i) then\nif {test} then Mark(row, i) else break end\nelse Next(i) end"
        ),
        format!(
          "if Outer(mode, i) then\nif {test} then Mark(row, i) end\nbreak\nend\nNext(i)"
        ),
        format!(
          "if {test} then\nlocal retained = i\nKeep(function() return retained end)\nelse break end\nNext(i)"
        ),
        format!("if not ({test}) then break end\nMark(row, i)"),
      ] {
        let sample = format!("function Probe(mode)\n{header}\n{arm}\n{close}\nend");
        check_executable_roundtrip(&sample).with_context(|| sample.clone())?;
        check(&sample, exercise, &[]).with_context(|| sample.clone())?;
      }
    }
  }
  Ok(())
}

#[test]
fn breaks_exit_their_own_loops_with_live_values() -> Result<()> {
  check(
    include_str!("corpus/fixtures/break.lua"),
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
fn all_five_operand_shapes_preserve_branches_values_and_call_order() -> Result<()> {
  fn expressions(start: u8, end: u8) -> Vec<String> {
    if end == start {
      return vec![format!("p({start})")];
    }
    let mut shapes = Vec::new();
    for split in start..end {
      let right = expressions(split + 1, end);
      for left in expressions(start, split) {
        for right in &right {
          for op in ["and", "or"] {
            shapes.push(format!("({left} {op} {right})"));
          }
        }
      }
    }
    shapes
  }
  let branch_exercise = r#"
    local result = {}
    for mask=0,31 do
      local calls = {}
      local branch = choose(function(i)
        calls[#calls+1]=i
        if math.floor(mask / 2^(i-1)) % 2 == 1 then return "" end
      end)
      result[#result+1] = branch .. table.concat(calls)
    end
    return table.concat(result,"/")
  "#;
  let value_exercise = r#"
    local result = {}
    local choices = {0, "", {}, 4, "last"}
    for mask = 0, 31 do
      for offset = 0, 1 do
        local calls = {}
        local function operand(i)
          calls[#calls + 1] = i
          if math.floor(mask / 2^(i-1)) % 2 == 1 then return choices[i], 99 end
          if (i + offset) % 2 == 0 then return false, 99 end
          return nil, 99
        end
        local function record(...)
          assert(select('#', ...) == 1)
          local value = ...
          local label = tostring(value)
          for i = 1, 5 do if rawequal(value, choices[i]) then label = "operand" .. i end end
          result[#result + 1] = label .. "/" .. table.concat(calls)
        end
        record(choose(operand))
      end
    end
    return table.concat(result, ",")
  "#;
  let compiler = Lua::new();
  for expr in expressions(1, 5) {
    for (body, exercise) in [
      (
        format!("if {expr} then return 'T' else return 'F' end"),
        branch_exercise,
      ),
      (format!("return {expr}"), value_exercise),
    ] {
      let sample = format!("function choose(p) {body} end");
      let original = compiler.load(&sample).into_function()?.dump(false);
      let mut source = Vec::new();
      reconstruct(&Chunk::decode(&original)?, &mut source)?;
      let text = std::str::from_utf8(&source)?;
      assert!(!text.contains("local code ="), "{sample}\n{text}");
      assert_eq!(
        run(&source, exercise)?,
        run(&original, exercise)?,
        "{sample}\n{text}"
      );
    }
  }
  Ok(())
}

#[test]
fn keeps_short_circuit_operands_in_separate_local_slots() -> Result<()> {
  let sample = r#"
    function Decoration(pin, owner)
      local special = IsSpecial(pin)
      local index = special and Icons.special or Icons.normal
      Mark(owner, pin, index)
    end

    function FromField(panel)
      local enabled = panel.enabled
      local style = enabled and panel.special or panel.regular
      return style
    end

    function CompareProfile(panel)
      local hasProfile = panel.profile ~= nil
      local tag = hasProfile and panel.label or panel.default
      return tag
    end

    function FromGlobal(panel)
      local enabled = StyleAvailable
      local value = enabled and panel.special or panel.regular
      return value
    end

    function MarkEligibility(creditCount)
      local level = GetActiveMember() and GetActiveMember().currentLevel or 0
      local show = level >= OpenLevel and creditCount >= 6000 and not IsOpen()
      SetVisible(show)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      local special = 456
      function IsSpecial(pin)
        record('test:' .. pin)
        return pin ~= 2
      end
      Icons = setmetatable({}, {__index = function(_, key)
        record('icon:' .. key)
        if key == 'special' then return special end
        assert(key == 'normal')
        return 453
      end})
      function Mark(owner, pin, icon)
        assert(owner == 'Ari')
        record('mark:' .. pin .. ':' .. icon)
      end
      Decoration(1, 'Ari')
      Decoration(2, 'Ari')
      special = false
      Decoration(3, 'Ari')
      assert(table.concat(trace, ',') ==
        'test:1,icon:special,mark:1:456,test:2,icon:normal,mark:2:453,test:3,icon:special,icon:normal,mark:3:453')

      local fields = {enabled = 0, special = 'featured', regular = 'normal', label = 'profile', default = 'empty'}
      local panel = setmetatable({}, {__index = function(_, key)
        record('field:' .. key)
        return fields[key]
      end})
      assert(FromField(panel) == 'featured')
      fields.special = nil
      assert(FromField(panel) == 'normal')
      assert(CompareProfile(panel) == 'empty')
      fields.profile = 2
      assert(CompareProfile(panel) == 'profile')
      StyleAvailable = false
      assert(FromGlobal(panel) == 'normal')
      StyleAvailable, fields.special = true, 'special'
      assert(FromGlobal(panel) == 'special')

      trace = {}
      local member, open
      OpenLevel = 80
      function GetActiveMember()
        record('member')
        return member
      end
      function IsOpen()
        record('open')
        return open
      end
      function SetVisible(show) record('visible:' .. tostring(show)) end
      MarkEligibility(6000)
      member = {currentLevel = 90}
      MarkEligibility(5999)
      MarkEligibility(6000)
      open = true
      MarkEligibility(6000)
      assert(table.concat(trace, ',') ==
        'member,visible:false,member,member,visible:false,member,member,open,visible:true,member,member,open,visible:false')
      return table.concat(trace, ',')
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_the_first_guard_local_when_the_next_test_loads_an_upvalue() -> Result<()> {
  let sample = r#"
    function InstallRates(factors)
      function ApplyRate(key, amount)
        local allowed = HasRate(key)
        if allowed and factors[key] then
          amount = amount * factors[key]
        end
        return amount
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      function HasRate(key)
        record('check:' .. key)
        if key == 'skip' then return false end
        return 0
      end
      InstallRates(setmetatable({}, {__index = function(_, key)
        record('lookup:' .. key)
        if key == 'rate' then return 3 end
      end}))
      assert(ApplyRate('skip', 8) == 8)
      assert(ApplyRate('missing', 8) == 8)
      assert(ApplyRate('rate', 8) == 24)
      local actual = table.concat(trace, ',')
      assert(actual == 'check:skip,check:missing,lookup:missing,check:rate,lookup:rate,lookup:rate')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_a_choice_assignment_that_updates_a_table_key_local() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Track(seen, rows)
        for i = 1, #rows do
          local row = rows[i]
          local key = row:Key()
          key = Normalize(key) or key
          seen[key] = true
        end
      end
    "#,
  )
}

#[test]
fn retains_a_literal_write_before_copying_an_earlier_assignment_value() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Format(text, suffix, needed)
        local result = text
        local status = 'pending'
        if needed then
          result, status = result .. suffix.value, 'done'
        end
        return result
      end

      function Fetch(widget, previous)
        local result = previous
        local ready = false
        if widget.ready then
          result, ready = widget:Fetch(previous), true
        end
        return result
      end
    "#,
  )
}

#[test]
fn preserves_the_last_copy_of_a_fully_staged_assignment() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Pack(a, b, c, d, e, f, g, h)
        if Kind(a) == 'scalar' then return Emit(a) end
        if Kind(a) == 'shift' then
          local p, q, r, s, t, u = nil, a, b, c, d, e
          f = u
          e = t
          d = s
          c = r
          b = q
          a = p
        end
        local row = {a = a, b = b, c = c, d = d, e = e, f = f, g = g, h = h}
        return Emit(row)
      end

      function DirectPair(a, b, c)
        b, c = a, b
        return b, c
      end
    "#,
  )
}

#[test]
fn keeps_an_explicit_return_at_the_join_of_returning_arms() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Choose(ready, first, second)
        if ready then
          if first > second then
            return first, second
          else
            return second, first
          end
        else
          if first < second then
            return first, second
          else
            return second, first
          end
        end
        return
      end

      function WithoutTail(ready, first, second)
        if ready then
          return first, second
        else
          return
        end
      end
    "#,
  )
}

#[test]
fn keeps_an_unused_table_before_captured_nil_locals() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Prepare(first, second)
        local results = {}
        local scratch = {}
        local item, alternate
        local enabled = true
        Announce(function() return enabled end)
        Announce(function() return item, alternate end)
        Update(results, first, second)
        return results
      end
    "#,
  )
}

#[test]
fn keeps_a_guard_local_below_the_next_arithmetic_comparison() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Fit(screen, shape)
        local x, y = shape.x, shape.y
        local dx, dy = shape.width, shape.height
        local width, height = screen:Size()
        local left, top
        local edge = x + dx + width
        if width < edge then
          left = x - width
        else
          left = x + dx
        end
        if height < y + dy + height then
          top = height - dy
        else
          top = y + dy
        end
        screen:Place(left, top)
      end
    "#,
  )
}

#[test]
fn retains_nil_locals_below_a_choice_assigned_to_an_older_binding() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Update(source, value)
        local main = source and source.main
        local leaves = source and source.leaves
        local target, alternate
        if not value then value = 'none' end
        if value == 'none' then
          value = main and main.name or 'none'
        end
        if not leaves or value == 'none' then return value end
        target = leaves:Lookup('primary')
        if not target then target = leaves:Lookup('fallback') end
        if not target then
          alternate = leaves:Lookup('alternate')
          target = alternate and alternate:Lookup('child')
        end
        if target then target:Use(value) end
        return value
      end
    "#,
  )
}

#[test]
fn keeps_a_stored_call_result_below_a_short_circuit_store() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Reader(settings, first, second)
        return function(item, override)
          local result = item:Read()
          first = result
          second = override or settings.default
          Notify()
        end, function() return first, second end
      end
    "#,
  )
}

#[test]
fn scopes_a_capture_after_reusing_temporary_slots_in_branch_arms() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local factory = Factory
      function LoadPanel(mode)
        if mode == 0 then
          local handle = CurrentPanel()
          Notice(handle)
          local value = handle.lookup()
          Save(value)
        else
          local title = factory.title
          if mode == 1 then
            title = CreateTitle('day')
          else
            title = CreateTitle('night')
          end
          local result = factory.prepare()
          title = title .. Smile(title, result)
          Stage({ title = title, paint = function() return result end })
        end
      end
    "#,
  )
}

#[test]
fn keeps_a_returning_guard_local_before_iterator_initializers() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function Choose(config)
        local mode = CurrentMode
        if mode ~= config.mode then
          return
        end
        local entries = AvailableEntries
        local present = false
        for _, value in ipairs(entries) do
          if value.id == config.id then
            present = true
            break
          end
        end
        Publish(present)
      end
    "#,
  )
}

#[test]
fn folds_method_name_loads_outside_the_rk_constant_range() -> Result<()> {
  let mut sample = String::from("function Complete(line)\n");
  for index in 0..256 {
    sample.push_str(&format!("  Remember('marker{index}')\n"));
  }
  sample.push_str("  line:Append('tail')\n  OpenLine():Send()\n  return line:Close()\nend\n");
  check_executable_roundtrip(&sample)
}

#[test]
fn keeps_unused_empty_tables_below_later_operand_frames() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function SendLine(entry)
        local enabled = entry.enabled
        local scratch = {}
        Write(entry.label)
        if enabled then
          Write(entry.title)
        end
      end

      function PrepareLine(config)
        local mode = 'normal'
        local scratch = {}
        if config.mode == Defaults.mode then
          local line = CreateLine()
          line:SetMode(mode)
        end
      end

      function SendMany(entry)
        local first = {}
        local second = {}
        local scratch = {}
        Write(entry.label)
        Save(first, second)
      end
    "#,
  )
}

#[test]
fn keeps_reassigned_locals_consumed_by_stores() -> Result<()> {
  check_executable_roundtrip(
    r#"
      function WriteMessage(output, key, label)
        local message = Format(label)
        message = message .. FormatSuffix()
        output[key] = message
      end

      function CreateWriter(last)
        return function(label)
          local message = Format(label)
          message = message .. FormatSuffix()
          last = message
        end, function() return last end
      end

      function WriteNext(output, key, label)
        local message = Format(label)
        output[key] = message
        local suffix = FormatSuffix()
        message = Format(suffix)
        output[key + 1] = message
      end
    "#,
  )
}

#[test]
fn keeps_comparison_local_before_a_branch_with_initialized_locals() -> Result<()> {
  check_executable_roundtrip(
    r#"
      local settings = Settings
      function Select(key)
        local current = Current
        if current == settings.mode then
          local index = 0
          local chosen = nil
          for i, entry in ipairs(settings.entries) do
            if entry.key == key then
              index = i
              chosen = entry
              break
            end
          end
          if not chosen then return end
          Publish(index, chosen)
        end
      end
    "#,
  )
}

#[test]
fn keeps_guard_locals_before_call_argument_defaults() -> Result<()> {
  let sample = r#"
    function Send(item, preset)
      local rule = preset.rule or 0
      if rule == item.requiredRule then
        Publish(item.slot, preset.left or 0, preset.right or 0, 0)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(entry) trace[#trace + 1] = entry end
      local function observe(label, fields)
        return setmetatable({}, {__index = function(_, key)
          record(label .. ':' .. key)
          return fields[key]
        end})
      end
      function Publish(...)
        assert(select('#', ...) == 4)
        record(table.concat({...}, '/'))
      end

      Send(observe('item', {requiredRule = 0, slot = 7}),
           observe('preset', {rule = false, left = 0, right = 3}))
      Send(observe('item', {requiredRule = 0, slot = 8}),
           observe('preset', {rule = 0, left = false}))
      Send(observe('item', {requiredRule = 1, slot = 9}),
           observe('preset', {rule = nil}))
      local actual = table.concat(trace, ',')
      assert(actual == 'preset:rule,item:requiredRule,item:slot,preset:left,preset:right,7/0/3/0,'
                     .. 'preset:rule,item:requiredRule,item:slot,preset:left,preset:right,8/0/0/0,'
                     .. 'preset:rule,item:requiredRule')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_guard_locals_below_the_next_call() -> Result<()> {
  let sample = r#"
    function Check(view)
      local name = view:GetName()
      if name == "" then end
      Preview.Refresh()
    end

    function CheckInline(view)
      if view:GetName() == "" then end
      Preview.Refresh()
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local view = {name = ""}
      function view:GetName()
        assert(self == view)
        trace[#trace + 1] = "name:" .. self.name
        return self.name
      end
      Preview = {Refresh = function()
        trace[#trace + 1] = "refresh"
      end}

      Check(view)
      CheckInline(view)
      view.name = "next"
      Check(view)
      CheckInline(view)
      local actual = table.concat(trace, ",")
      assert(actual == "name:,refresh,name:,refresh,name:next,refresh,name:next,refresh")
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_call_result_locals_before_direct_comparison_guards() -> Result<()> {
  let sample = r#"
    function Check(member, id)
      local info
      local allowed = member.IsAvailable(id)
      if allowed and id ~= 0 then
        info = member.GetInfo(id)
      end
      return info
    end

    function CheckInline(member, id)
      local info
      if member.IsAvailable(id) and id ~= 0 then
        info = member.GetInfo(id)
      end
      return info
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local member = {
        IsAvailable = function(id)
          trace[#trace + 1] = "available:" .. id
          if id == 2 then return false end
          return 0
        end,
        GetInfo = function(id)
          trace[#trace + 1] = "info:" .. id
          return id + 10
        end,
      }
      for _, check in ipairs({Check, CheckInline}) do
        assert(check(member, 0) == nil)
        assert(check(member, 1) == 11)
        assert(check(member, 2) == nil)
      end
      local actual = table.concat(trace, ",")
      local once = "available:0,available:1,info:1,available:2"
      assert(actual == once .. "," .. once)
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_stored_values_below_following_method_results() -> Result<()> {
  let sample = r#"
    function Draw(panel, info)
      local id = info.id
      panel.id = id
      local image = panel:Lookup("Image")
      local label = panel:Lookup("Text")
      image:Show()
      label:SetText(info.title)
    end

    function DrawInline(panel, info)
      panel.id = info.id
      local image = panel:Lookup("Image")
      local label = panel:Lookup("Text")
      image:Show()
      label:SetText(info.title)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(event) trace[#trace + 1] = event end
      local widgets = {
        Image = {Show = function() record("show") end},
        Text = {SetText = function(_, title) record("title:" .. title) end},
      }
      for _, draw in ipairs({Draw, DrawInline}) do
        local info = setmetatable({}, {__index = function(_, key)
          record("read:" .. key)
          if key == "id" then return 17 end
          return "effect"
        end})
        local panel = setmetatable({}, {__newindex = function(_, key, value)
          assert(key == "id" and value == 17)
          record("store:" .. key)
        end})
        rawset(panel, "Lookup", function(self, name)
          assert(self == panel)
          record("lookup:" .. name)
          return widgets[name]
        end)
        draw(panel, info)
      end
      local actual = table.concat(trace, ",")
      local once = "read:id,store:id,lookup:Image,lookup:Text,show,read:title,title:effect"
      assert(actual == once .. "," .. once)
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn retains_reserved_locals_across_an_entry_guard() -> Result<()> {
  let sample = r#"
    function PickTexture(frame, mode)
      local reserved, texture
      if mode == 1 then
        texture = frame.public.texture
      else
        texture = frame.private.texture
      end
      return Consume(texture)
    end
  "#;
  check(
    sample,
    r#"
      local reads = {}
      local frame = setmetatable({}, {__index = function(_, key)
        reads[#reads + 1] = key
        return {texture = key .. ".tex"}
      end})
      function Consume(texture)
        reads[#reads + 1] = texture
        return texture
      end
      assert(PickTexture(frame, 1) == "public.tex")
      assert(PickTexture(frame, 2) == "private.tex")
      local actual = table.concat(reads, ",")
      assert(actual == "public,public.tex,private,private.tex")
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn restores_entry_locals_after_in_place_parameter_setup() -> Result<()> {
  let exercise = r#"
    local trace = {}
    local function note(key, value) trace[#trace + 1] = key .. ':' .. value end
    function Mask(value, window)
      note('mask', value .. ':' .. window)
      return value % window
    end
    local proxy
    proxy = setmetatable({}, {
      __index = function(_, key)
        note('index', key)
        if key == 'value' then return 23 end
        if key == 'mask' then return Mask end
        assert(key == 'method')
        return function(self, value, window)
          assert(self == proxy)
          return Mask(value, window)
        end
      end,
      __newindex = function(_, key, value) note(key, value) end,
    })
    local low, high = Split(13, proxy)
    assert(low >= 0 and low < 8 and high >= 0 and high < 4)
    note('result', low .. ':' .. high)
    return table.concat(trace, ',')
  "#;
  for setup in [
    "value = value + 7",
    "target.before = value; value = -value; target.after = value",
    "value = target.value; target.saved = value",
  ] {
    for call in ["Mask", "target.mask", "target:method"] {
      let sample = format!(
        "function Split(value, target)
           local low, high
           {setup}
           low = {call}(value, 8)
           high = {call}(value, 16) / 4
           return low, high
         end"
      );
      check_executable_roundtrip(&sample)?;
      check(&sample, exercise, &[])?;
    }
  }
  Ok(())
}

#[test]
fn recovers_nil_entry_slots_after_parameter_copies() -> Result<()> {
  let sample = r#"
    function Configure(device, width, height)
      local w, h, reserved
      w = width
      h = height
      local level = 1
      if device.mode("panel") == 2 then
        level = 4
      end
      device.apply(w, h, level)
    end
  "#;
  let exercise = r#"
    local calls, mode = {}, 1
    local device = {
      mode = function(name) calls[#calls + 1] = name; return mode end,
      apply = function(w, h, level)
        calls[#calls + 1] = w .. ',' .. h .. ',' .. level
      end,
    }
    Configure(device, 64, 32)
    mode = 2
    Configure(device, 96, 48)
    return table.concat(calls, '/')
  "#;
  let no_gap = sample.replace("local w, h, reserved", "local w, h");
  for variant in [sample, &no_gap] {
    check_executable_roundtrip(variant)?;
    check(variant, exercise, &[])?;
  }
  Ok(())
}

#[test]
fn keeps_a_nil_entry_local_until_return_or_scope_exit() -> Result<()> {
  let sample = r#"
    function ReadImplicit(remember, value)
      local pending
      value = value + 1
      remember(value)
      return pending
    end
    function ReleaseImplicit(remember, value)
      do
        local pending
        value = value + 1
        remember(value)
      end
      return remember(value)
    end
    function ReadThenAssign(value)
      local previous
      value = value + 1
      previous = Begin(previous, value)
      return previous
    end
    function ReleaseAcrossBranches(remember, value, flag)
      local retained
      do
        local pending
        value = value + 1
        remember(value)
      end
      if flag then remember(value) end
      return retained
    end
    function ReleaseAcrossFrames(remember, value)
      do
        local first
        do
          local second
          value = value + 1
          remember(value)
        end
        remember(value + 1)
      end
      for index = 1, 2 do remember(index) end
    end
  "#;
  check_executable_roundtrip(sample)?;
  check(
    sample,
    r#"
      local trace = {}
      local function remember(value)
        trace[#trace + 1] = value
        return value, value + 100
      end
      function Begin(previous, value)
        assert(previous == nil)
        return remember(value)
      end
      local nil_result = {n = select('#', ReadImplicit(remember, 3))}
      assert(nil_result.n == 1 and ReadImplicit(remember, 5) == nil)
      local low, high = ReleaseImplicit(remember, 8)
      assert(low == 9 and high == 109)
      assert(ReadThenAssign(11) == 12 and select('#', ReadThenAssign(12)) == 1)
      assert(ReleaseAcrossBranches(remember, 29, true) == nil)
      assert(ReleaseAcrossBranches(remember, 39, false) == nil)
      ReleaseAcrossFrames(remember, 49)
      local result = table.concat(trace, ',')
      assert(result == '4,6,9,9,12,13,30,30,40,50,51,1,2')
      return result
    "#,
    &[],
  )
}

#[test]
fn retains_entry_declarations_before_concatenated_call_arguments() -> Result<()> {
  let sample = r#"
    function ShowLabel(panel, suffix, visible)
      local label
      label = panel:Lookup("Text_" .. suffix .. "_Press")
      label:Show(visible)
    end

    function ShowInline(panel, suffix, visible)
      local label = panel:Lookup("Text_" .. suffix .. "_Press")
      label:Show(visible)
    end
  "#;
  let exercise = r#"
    local calls = {}
    local function record(event) calls[#calls + 1] = event end
    local suffix = setmetatable({}, {
      __concat = function(_, tail)
        assert(tail == "_Press")
        record("concat")
        return "Apply" .. tail
      end,
    })
    local label = {}
    function label:Show(visible)
      assert(self == label)
      record("show:" .. tostring(visible))
    end
    local panel = {}
    setmetatable(panel, {__index = function(_, key)
      assert(key == "Lookup")
      record("lookup")
      return function(self, name)
        assert(self == panel)
        record(name)
        return label
      end
    end})
    ShowLabel(panel, suffix, true)
    ShowInline(panel, suffix, false)
    local actual = table.concat(calls, ",")
    assert(actual == "lookup,concat,Text_Apply_Press,show:true,lookup,concat,Text_Apply_Press,show:false")
    return actual
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_empty_table_writes_before_loop_reassignment() -> Result<()> {
  let sample = r#"
    function TryGroup(counts)
      local working = {}
      working = CopyCounts(counts)
      for key, count in pairs(counts) do
        if count > 1 then
          working[key] = working[key] - 2
          if AcceptGroup(working, key) then
            return true
          else
            working = {}
            working = CopyCounts(counts)
          end
        end
      end
      return false
    end
  "#;
  check(
    sample,
    r#"
      local input = {4}
      local previous
      local trace = {}
      function CopyCounts(counts)
        assert(counts == input and counts[1] == 4)
        local copy = {counts[1]}
        assert(copy ~= previous)
        previous = copy
        trace[#trace + 1] = "copy"
        return copy
      end
      local accept = false
      function AcceptGroup(counts, key)
        assert(counts == previous and counts[key] == 2)
        trace[#trace + 1] = "test"
        return accept
      end
      assert(TryGroup(input) == false)
      accept = true
      assert(TryGroup(input) == true)
      local actual = table.concat(trace, ",")
      assert(actual == "copy,test,copy,copy,test")
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_global_read_below_the_call_after_an_upvalue_store() -> Result<()> {
  let sample = r#"
    local pending
    function Notify(action)
      if action == "add" then
        local next_id = NewIdleAction
        pending = next_id
        DispatchEvent()
      end
    end

    function ReadPending()
      return pending
    end
  "#;
  let exercise = r#"
    local calls = {}
    local next_id
    setmetatable(_G, {__index = function(_, key)
      assert(key == "NewIdleAction")
      calls[#calls + 1] = "read"
      return next_id
    end})
    function DispatchEvent()
      calls[#calls + 1] = "dispatch:" .. tostring(ReadPending())
    end
    Notify("ignore")
    next_id = 0
    Notify("add")
    next_id = 731
    Notify("add")
    next_id = nil
    Notify("add")
    setmetatable(_G, nil)
    assert(ReadPending() == nil)
    local actual = table.concat(calls, ",")
    assert(actual == "read,dispatch:0,read,dispatch:731,read,dispatch:nil")
    return actual
  "#;
  check(sample, exercise, &[])?;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_a_stored_local_below_the_call_with_expanded_arguments() -> Result<()> {
  let sample = r#"
    local search
    function Refresh()
      local query = widget.search:GetText()
      search = query
      Render(widget.search:GetParent())
    end

    function SearchText()
      return search
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local parent = {}
      local text
      widget = {search = {}}
      function widget.search:GetText()
        trace[#trace + 1] = "text"
        return text
      end
      function widget.search:GetParent()
        assert(SearchText() == text)
        trace[#trace + 1] = "parent"
        return parent, nil, text
      end
      function Render(...)
        assert(select('#', ...) == 3)
        local container, missing, result = ...
        assert(container == parent and missing == nil and result == text)
        trace[#trace + 1] = result
      end
      text = "Ari"
      Refresh()
      text = "Bo"
      Refresh()
      local actual = table.concat(trace, ",")
      assert(actual == "text,parent,Ari,text,parent,Bo")
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_callback_receivers_below_the_next_lookup() -> Result<()> {
  let sample = r#"
    function Attach(panel)
      local button = panel:Lookup("button")
      button.OnClick = function() Dispatch("done") end
      local list = panel:Lookup("list")
      list.OnSelect = function() Dispatch("list") end
      list:Show()
    end

    function AttachInline(panel)
      panel:Lookup("button").OnClick = function() Dispatch("done") end
      local list = panel:Lookup("list")
      list.OnSelect = function() Dispatch("list") end
      list:Show()
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      function Dispatch(action) record(action) end

      for _, attach in ipairs({Attach, AttachInline}) do
        local panel = {}
        local function control()
          return setmetatable({}, {__newindex = function(widget, name, callback)
            record(name)
            rawset(widget, name, callback)
          end})
        end
        local widgets = {button = control(), list = control()}
        rawset(widgets.list, 'Show', function(self)
          assert(self == widgets.list)
          record('show')
        end)
        function panel:Lookup(name)
          assert(self == panel)
          record('lookup:' .. name)
          return widgets[name]
        end
        attach(panel)
        widgets.button.OnClick()
        widgets.list.OnSelect()
      end
      local actual = table.concat(trace, ',')
      local one = 'lookup:button,OnClick,lookup:list,OnSelect,show,done,list'
      assert(actual == one .. ',' .. one)
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_initialized_locals_when_assigning_call_choices() -> Result<()> {
  let sample = r#"
    function Refresh(item)
      local state = 0
      state = tonumber(Read(item)) or 0
      Clear(item)
      Save(state)
    end

    function Offer(item)
      if HasCard(item) then
        Notify(item)
        return
      end
      local state = 0
      state = tonumber(Read(item)) or 0
      Clear(item)
      if not Add(item) then return end
      Save(state)
    end

    function RefreshLive(item)
      local state = 17
      state = tonumber(Read(item)) or state
      Clear(item)
      Save(state)
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      function Read(item) record('read:' .. item); return ({ari = '0', bo = '9'})[item] end
      function HasCard(item) record('card:' .. item); return item == 'ari' end
      function Notify(item) record('notify:' .. item) end
      function Clear(item) record('clear:' .. item) end
      function Add(item) record('add:' .. item); return item == 'bo' end
      function Save(state) record('save:' .. state) end

      Refresh('ari')
      RefreshLive('missing')
      RefreshLive('ari')
      Offer('ari')
      Offer('bo')
      Offer('missing')
      local actual = table.concat(trace, ',')
      assert(actual == 'read:ari,clear:ari,save:0,read:missing,clear:missing,save:17,'
                     .. 'read:ari,clear:ari,save:0,card:ari,notify:ari,'
                     .. 'card:bo,read:bo,clear:bo,add:bo,save:9,'
                     .. 'card:missing,read:missing,clear:missing,add:missing')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_an_initialized_key_across_concatenating_branches() -> Result<()> {
  let sample = r#"
    function Execute(map, key, pressed)
      local name = ""
      if pressed and IsDouble() then
        name = key .. ";2"
        if map[name] then
          Emit(map[name], true)
          return
        end
      end
      if pressed then
        name = key .. ";0"
      else
        name = key .. ";1"
      end
      if map[name] then Emit(map[name], false) end
    end
  "#;
  check(
    sample,
    r#"
      local trace, double = {}, true
      local function record(value) trace[#trace + 1] = value end
      local bindings = {['W;2'] = 'dash', ['W;0'] = 'run', ['W;1'] = 'stop', ['S;0'] = 'step'}
      local map = setmetatable({}, {__index = function(_, key)
        record('lookup:' .. key)
        return bindings[key]
      end})
      function IsDouble() record('double'); return double end
      function Emit(action, alternate) record(action .. ':' .. tostring(alternate)) end

      Execute(map, 'W', true)
      Execute(map, 'W', false)
      Execute(map, 'S', true)
      double = false
      Execute(map, 'W', true)
      local actual = table.concat(trace, ',')
      assert(actual == 'double,lookup:W;2,lookup:W;2,dash:true,lookup:W;1,lookup:W;1,stop:false,'
                     .. 'double,lookup:S;2,lookup:S;0,lookup:S;0,step:false,'
                     .. 'double,lookup:W;0,lookup:W;0,run:false')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn branch_locals_can_reuse_nil_slots_before_a_boolean_argument() -> Result<()> {
  let sample = r#"
    function Confirm(view, click)
      if click == "close" then
        Close(view)
      elseif click == "save" then
        local price = Quote(nil, nil, true)
        if price > 0 then
          local source, scope = Context()
          Book(source, scope, price)
        end
      end
    end
  "#;
  check(
    sample,
    r#"
      local price, trace = 125, {}
      function Quote(...)
        local first, second, enabled = ...
        assert(select('#', ...) == 3 and first == nil and second == nil and enabled == true)
        trace[#trace + 1] = 'quote'
        return price
      end
      function Context() return 'market', 17 end
      function Book(source, scope, cost)
        trace[#trace + 1] = table.concat({source, scope, cost}, '/')
      end
      function Close(view) trace[#trace + 1] = view end
      Confirm('panel', 'save')
      price = 0
      Confirm('panel', 'save')
      Confirm('panel', 'close')
      local actual = table.concat(trace, ',')
      assert(actual == 'quote,market/17/125,quote,panel')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn branch_locals_can_reuse_nil_argument_slots() -> Result<()> {
  let sample = r#"
    function Refresh(model)
      local id, position = next(model.objects)
      local selection = model.GetSelection()
      if id and selection and selection.single and selection[1] == id then
        local modelId = model.GetModelId(id)
        local info = model.DescribeObject(id)
        Update(info, position, modelId, id)
      else
        Update(nil, nil, nil, nil)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local selection
      local model = {objects = {[41] = 'position'}}
      function model.GetSelection() return selection end
      function model.GetModelId(id)
        assert(id == 41)
        trace[#trace + 1] = 'model'
        return 27
      end
      function model.DescribeObject(id)
        assert(id == 41)
        trace[#trace + 1] = 'info'
        return 'sample'
      end
      function Update(...)
        assert(select('#', ...) == 4)
        local info, position, kind, id = ...
        if info == nil then
          assert(position == nil and kind == nil and id == nil)
          trace[#trace + 1] = 'clear'
        else
          assert(info == 'sample' and position == 'position' and kind == 27 and id == 41)
          trace[#trace + 1] = 'update'
        end
      end
      Refresh(model)
      selection = {single = true, 41}
      Refresh(model)
      selection[1] = 49
      Refresh(model)
      local actual = table.concat(trace, ',')
      assert(actual == 'clear,model,info,update,clear')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn sibling_arms_reuse_slots_after_local_copies() -> Result<()> {
  let sample = r#"
    function ShowDetails(mode, view)
      if mode == 'icon' then
        local x, y = view:GetAbsolutePosition()
        local width, height = view:GetSize()
        Show(x, y, width, height)
      elseif mode == 'description' then
        local x, y = view:GetAbsolutePosition()
        local label
        if view.short then
          label = Format(view.short)
        else
          label = view.long
        end
        local skin = {image = view.image}
        Show(x, y, label, skin)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local view = {short = 'Title', long = 'Full description', image = 'paper'}
      function view:GetAbsolutePosition() return 9, 21, -1 end
      function view:GetSize() return 36, 48 end
      function Format(text)
        trace[#trace + 1] = 'format:' .. text
        return '[' .. text .. ']'
      end
      function Show(x, y, content, detail)
        if type(detail) == 'table' then detail = detail.image end
        trace[#trace + 1] = table.concat({x, y, content, detail}, '/')
      end
      ShowDetails('icon', view)
      ShowDetails('description', view)
      view.short = false
      ShowDetails('description', view)
      ShowDetails('collapsed', view)
      local actual = table.concat(trace, ',')
      assert(actual == '9/21/36/48,format:Title,9/21/[Title]/paper,9/21/Full description/paper')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_branch_local_nil_slots_before_register_copies() -> Result<()> {
  let sample = r#"
    function SetOffset(id)
      local panel = Panel(id)
      if panel then
        local adjustment = panel.offset
        local x, y
        local dx = adjustment
        local dy = adjustment
        if adjustment > 64 and adjustment < 128 then
          dx = 128 - adjustment
          dy = adjustment
        end
        x = ProjectX(dx) + adjustment
        y = ProjectY(dy) + adjustment
        MovePanel(panel, x, y)
      end
    end
  "#;
  check(
    sample,
    r#"
      local trace = {}
      local function record(value) trace[#trace + 1] = value end
      function Panel(id)
        record('panel:' .. id)
        if id == 1 then return {offset = 45} end
        if id == 2 then return {offset = 96} end
      end
      function ProjectX(x) record('x:' .. x); return x * 2 end
      function ProjectY(y) record('y:' .. y); return y * 3 end
      function MovePanel(_, x, y) record('move:' .. x .. '/' .. y) end
      SetOffset(0)
      SetOffset(1)
      SetOffset(2)
      local actual = table.concat(trace, ',')
      assert(actual == 'panel:0,panel:1,x:45,y:45,move:135/180,panel:2,x:32,y:96,move:160/384')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_branch_guard_when_a_call_updates_an_outer_local() -> Result<()> {
  let sample = r#"
    function DisplayPrice(picker, info, free)
      local price = info.price
      local eligible = picker:IsDiscounted(info)
      if eligible and not free then
        price = math.floor(price * info.discount / 100)
        local from, to = picker:GetDiscountDates(info)
        ShowDiscount(price, from, to)
      end
      return price
    end
  "#;
  check(
    sample,
    r#"
      local trace, picker = {}, {}
      function picker:IsDiscounted(info)
        trace[#trace + 1] = 'eligible'
        return info.eligible
      end
      function picker:GetDiscountDates(info)
        assert(info.discount == 80)
        trace[#trace + 1] = 'dates'
        return 'start', 'end', 'extra'
      end
      function ShowDiscount(price, from, to)
        trace[#trace + 1] = table.concat({price, from, to}, '/')
      end
      local info = {price = 179, discount = 80}
      assert(DisplayPrice(picker, info, false) == 179)
      info.eligible = true
      assert(DisplayPrice(picker, info, true) == 179)
      assert(DisplayPrice(picker, info, false) == 143)
      local actual = table.concat(trace, ',')
      assert(actual == 'eligible,eligible,eligible,dates,143/start/end')
      return actual
    "#,
    &[],
  )?;
  check_executable_roundtrip(sample)
}

#[test]
fn value_choices_keep_lazy_lookups_and_return_one_value() -> Result<()> {
  check(
    include_str!("corpus/fixtures/value_choices.lua"),
    r#"
    local log = {}
    local function get(name, value)
      return function() log[#log + 1] = name; return value, "extra" end
    end
    for i = 1, 4 do
      local value = ({false, 0, ""})[i]
      local function send(a, b)
        log[#log + 1] = type(a)..tostring(a)..type(b)..tostring(b)
        return a, nil, b
      end
      assert(select('#', SendDefaults(send, value, value)) == 3)
      local read = get("fallback", value)
      assert(select('#', PickOptional(value, read)) == 1)
      log[#log + 1] = tostring(PickOptional(value, read))
      local reads = 0
      local row = setmetatable({}, {__index=function()
        reads = reads + 1
        if reads == 1 then return value end
        return 27
      end})
      log[#log + 1] = tostring(ReadAgain(row)).."/"..reads
      local task = setmetatable({}, {__index = function(_, key)
        log[#log + 1] = key
        if key == "startTime" then return value end
        return 42
      end})
      for _, flag in ipairs({true, false}) do
        log[#log + 1] = tostring(PickTask(flag, task))
        local chosen = PickOption(get("primary", flag), get("enabled", i%2==0),
          get("candidate", value), get("backup", 42))
        log[#log + 1] = tostring(chosen)
        local result = PickFallback(flag, value, get("factory", 42))
        log[#log + 1] = tostring(type(result) == "table" and result.entry or result)
        local out = {}
        StoreValue(out, flag, value, 42)
        log[#log + 1] = tostring(out.selected)
        assert(select('#', PickVararg(flag, value, 99, nil)) == 1)
        log[#log + 1] = tostring(PickVararg(flag, value, 99, nil))
      end
    end
    return table.concat(log, "/")
  "#,
    &[
      "function PickTask(",
      ".startTime or ",
      " or { entry = ",
      " and ... or 17",
      "arg2 or 0, arg3 or \"label\"",
    ],
  )
}

#[test]
fn a_default_can_read_the_previous_candidate_register() -> Result<()> {
  let vm = Lua::new();
  let bytes = vm
    .load("function pick(g, obj, alt) return g and obj.x or alt end")
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&bytes)?;
  let code = &mut chunk.main.children[0].code;
  let load = code.iter_mut().find(|w| **w & 63 == 0).unwrap();
  let dst = (*load >> 6) & 255;
  // The default now keeps the register's existing value. Skipping
  // the candidate leaves nil there, even when the guard itself is false.
  *load = (*load & !(511 << 23)) | (dst << 23);
  let exercise = "return tostring(pick(false,{},9))..'/'..tostring(pick(true,{x=false},9))..'/'..pick(true,{x=0},9)";
  let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
  assert_eq!(expected, "nil/false/0");
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert_eq!(run(&source, exercise)?, expected);
  Ok(())
}

#[test]
fn later_loop_captures_can_observe_operand_preparation() -> Result<()> {
  let vm = Lua::new();
  let bytes = vm
    .load(
      r#"
    function probe(g)
      local out = {}
      for i = 1, 2 do
        local x = g and candidate(i) or default(i)
        out[i] = x
        remember(function() return g end)
      end
      return table.concat(out, ',')
    end
  "#,
    )
    .into_function()?
    .dump(false);
  let mut chunk = Chunk::decode(&bytes)?;
  let code = &mut chunk.main.children[0].code;
  let dst = (code
    .iter()
    .find(|w| **w & 63 == 26 && (**w >> 14) & 511 == 1)
    .unwrap()
    >> 6)
    & 255;
  let binding = code.iter().position(|w| w & 63 == 36).unwrap() + 1;
  assert_eq!(code[binding] & 63, 0);
  // Capture the choice's temporary without a CLOSE at the loop latch.
  code[binding] = (code[binding] & !(511 << 23)) | (dst << 23);
  let exercise = r#"
    local get
    function remember(f) get = f end
    function candidate(i) if i == 1 then return "first" end end
    function default() return get() == default and "open" or "lost" end
    return probe(true)
  "#;
  let expected = run(&chunk.encode(chunk.layout)?, exercise)?;
  assert_eq!(expected, "first,open");
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert_eq!(run(&source, exercise)?, expected);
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
    include_str!("corpus/fixtures/labels.lua"),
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

#[test]
fn string_literals_preserve_whitespace_binary_data_and_comment_delimiters() -> Result<()> {
  let exercise = r#"
    local values = {labels()}
    for i, text in ipairs(values) do
      values[i] = text:gsub(".", function(c) return string.format("%02x", c:byte()) end)
    end
    return table.concat(values, "|")
  "#;
  check(
    include_str!("corpus/fixtures/string_literals.lua"),
    exercise,
    &[
      r"中文\t一\r\n十",
      "中文]=",
      "中文]=] and ]==] and ]===",
      r#"\a\b\t\n\v\f\r\0009\\\""#,
      r"\255\000\n7\000",
    ],
  )?;
  check(
    r#"function labels() return "页", "UTF-8\t中文\n\"字\"\\路径\r\n" end"#,
    exercise,
    &[r#"UTF-8\t中文\n\"字\"\\路径\r\n"#],
  )
}

#[test]
fn local_names_follow_getters_and_lexically_visible_globals() -> Result<()> {
  check(
    include_str!("corpus/fixtures/local_names.lua"),
    r#"
      arg1, rowCount, zoom = "event", 19, 99
      Panel = { GetZoom = function() return 2 end }
      function GetID() return 7 end
      local object = { count = 13, GetRowCount = function(self) return self.count end,
                       GetCapacity = function() return 81 end }
      assert(InspectPanel(object) == 22)
      local listen = ListenForItem(object)
      object.count, rowCount = 1, 23
      assert(ChangingSlot(object, false) == 1 and ChangingSlot(object, true) == 81)
      local captured, current, event = listen()
      assert(captured == 13 and current == 23 and event == "event")
      function IsServiceReady() return 1 end
      function UI_IsDrawerOpen() return false end
      function object:HasFocus() return self.count end
      function Panel.CanOpen() return nil end
      local a,b,c,d,e,f,g,h = ReadActivity(object)
      assert(a==1 and b==false and c==1 and d==nil and a==e and b==f and c==g and d==h)
      object.count = 0
      assert(ChangeActivity(object, false)==1 and ChangeActivity(object, true)==0)
      return table.concat({EventArguments()}, "/")
    "#,
    &[
      "function InspectPanel(arg1)",
      "local rowCount = arg1:GetRowCount()",
      "local zoom = Panel.GetZoom()",
      "local id = GetID()",
      "function ListenForItem(arg1_2)",
      "local isServiceReady = IsServiceReady()",
      "local uiIsDrawerOpen = UI_IsDrawerOpen()",
      "local hasFocus = ",
      "local canOpen = Panel.CanOpen()",
    ],
  )
}

#[test]
fn stripped_parameter_names_follow_consistent_field_stores() -> Result<()> {
  let sample = include_str!("corpus/fixtures/parameter_names.lua");
  check(
    sample,
    r#"
      function Submit(request, header)
        assert(request.header.areaId == header.areaId)
        return request.header.areaId, request.rowIndex, request.enabledFlag
      end
      local map, slot, enabled = SubmitSelection(23, nil, false)
      assert(map == 23 and slot == nil and enabled == false)
      assert(Ambiguous(3, true).width == 3 and Ambiguous(4, false).height == 4)
      assert(Replace(7, function() return false end).before == false)
      local row, change = Capture(11)
      assert(change(6) == 6 and row.current == 11)
      local t = Unnamed(false, "key")
      assert(t[1] == false and t.key == false and t["end"] == false)
      width = 31
      local first, second, read = ConflictingBindings(5, 13)
      return table.concat({first.width, second.width, read()}, "/")
    "#,
    &[],
  )?;
  let lua = Lua::new();
  let mut chunk = Chunk::decode(&lua.load(sample).into_function()?.dump(false))?;
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  assert!(String::from_utf8(source)?.contains("function SubmitSelection(map, slot, enabled)"));
  strip_debug(&mut chunk.main);
  let mut source = Vec::new();
  reconstruct(&chunk, &mut source)?;
  let source = String::from_utf8(source)?;
  for signature in [
    "SubmitSelection(areaId, rowIndex, enabledFlag)",
    "Ambiguous(arg1, arg2)",
    "Replace(arg1, arg2)",
    "Capture(arg1)",
    "Unnamed(arg1, arg2)",
    "ConflictingBindings(width_2, width_3)",
  ] {
    assert!(
      source.contains(signature),
      "missing {signature} in {source}"
    );
  }
  Ok(())
}

#[test]
fn keeps_nil_locals_below_closures_and_separate_call_frames() -> Result<()> {
  let mut sample = String::from(
    r#"
    function PrepareClosures(note)
      note()
      local first, unused, last
      local function Read() return first, last end
      local function Set(a, b) first, last = a, b end
      return Read, Set
    end

    function PrepareFields(note)
      note()
      local active, unused_a, unused_b
      Registry.draw = function(item) active = item; return active end
      Registry.read = function() return active end
    end

    function Visit(control)
      control:Begin()
      local current, unused_a, unused_b
      local opened = control:Lookup("opened")
      local closed = control:Lookup("closed")
      opened:Hide()
      closed:Hide()
      return current
    end

    function SendArguments(record)
      record(nil, nil, function() return 1 end, function() return 2 end)
    end
  "#,
  );
  sample.push_str("function PrepareManyClosures(note)\n  note()\n  local first, unused, last\n");
  for index in 0..100 {
    sample.push_str(&format!(
      "  local function Reserved{index}() return {index} end\n"
    ));
  }
  sample.push_str(
    r#"
      local function Read() return first, last end
      local function Set(a, b) first, last = a, b end
      return Read, Set
    end
  "#,
  );
  let exercise = r#"
    local trace = {}
    local function note(value) trace[#trace + 1] = value or "begin" end
    local first, last = {}, {}
    for _, prepare in ipairs({PrepareClosures, PrepareManyClosures}) do
      local read, set = prepare(note)
      local a, b = read()
      assert(a == nil and b == nil)
      set(first, last)
      a, b = read()
      assert(a == first and b == last)
    end
    Registry = {}
    PrepareFields(note)
    assert(Registry.read() == nil and Registry.draw(first) == first)
    assert(Registry.read() == first)
    local control = {}
    function control:Begin() note() end
    function control:Lookup(key)
      note("lookup:" .. key)
      return { Hide = function() note("hide:" .. key) end }
    end
    assert(Visit(control) == nil)
    SendArguments(function(a, b, first, second)
      assert(a == nil and b == nil and first() == 1 and second() == 2)
    end)
    return table.concat(trace, ",")
  "#;
  check(&sample, exercise, &[])?;
  check_executable_roundtrip(&sample)
}

#[test]
fn reuses_operand_slots_after_terminal_branch_captures() -> Result<()> {
  let sample = r#"
    local choices = Choices
    local current = Current
    local offset = Offset
    local notify = Notify

    function Update(command, input)
      local enabled = false
      for _, value in Enumerate(choices) do
        if command == value then
          enabled = true
          break
        end
      end
      if not enabled then return end
      Progress('received', command, input)
      if command == choices.Inspect then
        if current.Mode == Modes.Inactive then return end
        local when = current.Time
        if when and offset < Now() - when then return end
        if current.Ready then
          current.Done()
          Ack()
        else
          current.Reset()
          Progress('skipped')
        end
        return
      elseif command == choices.Update then
        local node = current.Shared
        if not node then
          Progress('missing')
          return
        end
        local path = Path() .. choices.Extension
        local title = Title()
        path = path .. title
        local request = Prepare()
        local details = { Title = title }
        Publish(function() return path, details end)
        Finish(path, request)
        return
      end
      local result, state = Lookup(input)
      if not result then return end
      local kind = result.Kind
      if not kind then return end
      if kind == choices.Basic then
        Progress(command, kind)
        return
      elseif command == choices.Confirm then
        if kind == choices.Required then
          local item = result.Item
          Progress(item)
        else
          current.Mode = Modes.Ready
          notify()
        end
      end
      Save(result, state)
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_adjacent_closures_with_their_captured_fields() -> Result<()> {
  let sample = r#"
    function Connect(flag, panel)
      if flag then
        local root = panel:Open('settings')
        local model = root.Info.State
        local active = model.Enabled
        local title = model.Title
        local count = model.Count
        local caption = model.Caption
        local first = function() Publish(model, count) end
        local second = function() Publish(model, title, caption, count) end
        local third = function() Publish(active, count, caption) end
        Registry({ First = first, Second = second, Third = third, Update = function() first() end })
        Send(function() second() end, function() third() end)
      end
      Finalize(flag)
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_nested_iterator_locals_below_later_capture_scopes() -> Result<()> {
  let sample = r#"
    function Render(groups)
      for _, group in pairs(groups) do
        for key, entry in pairs(group.Items) do
          local left = entry.Left - group.Source.Ref.Left
          local right = entry.Right - group.Source.Ref.Right
          if not group.Slots[key] then group.Slots[key] = {} end
          group.Slots[key].Left = Transform(left, right)
          group.Slots[key].Right = Transform(right, left)
        end
      end
      local state1 = { Name = 1 }
      local state2 = { Name = 2 }
      local state3 = { Name = 3 }
      local state4 = { Name = 4 }
      local state5 = { Name = 5 }
      local state6 = { Name = 6 }
      local state7 = { Name = 7 }
      local state8 = { Name = 8 }
      local state9 = { Name = 9 }
      local state10 = { Name = 10 }
      local state11 = { Name = 11 }
      local state12 = { Name = 12 }
      Store(function() return state11, state12 end)
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn reserves_nil_slots_before_guarded_indexed_updates() -> Result<()> {
  let sample = r#"
    local settings = Preferences
    local entries = Registry
    function Resolve(response, index, key1, key2)
      local position = Current()
      local title, field1, field2
      title = settings[index].Title
      if key1 ~= -1 then field1 = entries.Items[key1].Label end
      if key2 ~= -1 then field2 = entries.Items[key2].Label end
      return title, field1, field2
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn closes_captured_iterator_locals_after_an_early_break() -> Result<()> {
  let sample = r#"
    local states = States
    function Process(groups, limit)
      for _, group in pairs(groups) do
        for key, value in pairs(group.Members) do
          if key > limit then break end
          local info = states[value]
          local _name = info.Name
          value.Resume = function() Play(info.Name) end
        end
        Report(group)
      end
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_branch_concatenation_results_local_before_slot_reuse() -> Result<()> {
  let sample = r#"
    function Edit(mode, data, result)
      if mode == "append" then
        if result then
          local prefix = Header() .. data.Banner .. data.Label
          result = prefix .. " / " .. result
        end
      end
      if mode == "reset" then
        local value = Get()
        if data.Mark then value = nil end
        Send(value)
      end
      return result
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn preserves_nil_declaration_width_before_a_field_pair() -> Result<()> {
  let sample = r#"
    function Score(value, records)
      Trace()
      if value then
        local left, right, leftInfo, result, unused
        left, right = value.Left, value.Right
        if left then leftInfo = Info(left) end
        if left and right then result = Pair(left, right) end
        Publish(left, right, leftInfo, result)
      end
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn releases_while_setup_results_before_reusing_their_slots() -> Result<()> {
  let sample = r#"
    function Read(ready, _events)
      if ready then
        local chosen, fallback
        local round, offset = 0, 1
        while true do
          local match, index = Scan(round, offset)
          if not match then break end
          round = round + 1
          if round == 10 then
            local value = Refine(match, index + 1)
            if value then chosen, fallback = match, value end
            break
          end
          offset = index + 1
        end
        local checked = false
        if chosen and fallback then
          local where = chosen + Offset()
          Send(where, fallback, checked)
        end
      end
      Finalize(ready)
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn keeps_uncaptured_call_results_in_the_returning_capture_scope() -> Result<()> {
  let sample = r#"
    function Prompt(current, mode)
      if Available(current) == 0 then
        Dismiss()
        return
      end
      if current:Lookup("default") == nil then
        Open(current)
      elseif mode.Enabled then
        local panel = current:Find("panel")
        local callback = function() return mode.Id end
        local details = { Callback = function() return callback() end }
        return Publish(panel, details)
      elseif mode.Pending then
        local panel = current:Find("panel")
        local callback = function() return mode.Id end
        local details = { Callback = function() return callback() end }
        return Publish(panel, details)
      end
    end
  "#;
  check_executable_roundtrip(sample)
}

#[test]
fn releases_a_field_guard_before_both_arms_declare_captured_locals() -> Result<()> {
  let sample = r#"
    function Branch(kind, mode)
      if kind == "change" then
        if Status.Active then
          local current = Current
          local token = Current.Token
          local details = { Title = Current.Title, Token = token }
          Attach(details)
          Store(function() return current.Left end)
          return true
        else
          local current = Current
          local token = Current.Token
          local details = { Title = Current.Title, Token = token }
          Attach(details)
          Store(function() return current.Right end)
          return true
        end
      elseif kind == "reset" then
        Clear(mode)
      end
    end
  "#;
  check_executable_roundtrip(sample)
}

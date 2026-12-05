-- Lua 5.1 calling convention used by the reconstructed functions.
local unpack, select, rawset, setfenv, getfenv = unpack, select, rawset, setfenv, getfenv
local pairs, max, type = pairs, math.max, type
local function pack(...) return { n = select("#", ...), ... } end

function H.capture(s, index)
  local cell = s.open[index]
  if not cell then
    cell = { s.r, index }
    s.open[index] = cell
  end
  return cell
end
function H.close(s, first)
  for index, cell in pairs(s.open) do
    if index >= first then
      cell[1], cell[2] = { s.r[index] }, 1
      s.open[index] = nil
    end
  end
end
function H.get(cell) return cell[1][cell[2]] end
function H.set(cell, value) cell[1][cell[2]] = value end
function H.results(s, first, count, ...)
  if count < 0 then
    count = select("#", ...)
    s.top = first + count
  end
  for i = 1, count do s.r[first+i-1] = select(i, ...) end
end
function H.list(s, first, count, block)
  if count == 0 then count = s.top - first - 1 end
  for i = 1, count do rawset(s.r[first], (block-1)*50+i, s.r[first+i]) end
end
function H.closure(id, up, env)
  local prototype = functions[id](up)
  if type(prototype) == "function" then return setfenv(prototype, env) end
  local function call(...)
    local args = pack(...)
    local r = {}
    local params = prototype.params
    for i = 1, params do r[i-1] = args[i] end
    local extra = { n = max(0, args.n - params) }
    for i = 1, extra.n do extra[i] = args[params+i] end
    if prototype.legacy_arg then r[params] = extra end
    local s = { r=r, up=up, open={}, top=0, varargs=extra }
    local pc = 0
    while pc do
      local tail, values, tailcall
      local block = prototype[pc]
      local current = getfenv(call)
      setfenv(block, current)
      pc, tail, values, tailcall = block(s)
      local updated = getfenv(block)
      if updated ~= current then setfenv(call, updated) end
      if not pc then
        H.close(s, 0)
        if tailcall then return tail(unpack(values, 1, values.n)) end
        return unpack(values, 1, values.n)
      end
    end
  end
  return setfenv(call, env)
end
H.pack, H.unpack, H.tonumber, H.assert, H.env = pack, unpack, tonumber, assert, getfenv
local setmetatable = setmetatable
function H.reference(get, put)
  return { setmetatable({}, { __index = get, __newindex = function(_, _, value) put(value) end }), 1 }
end

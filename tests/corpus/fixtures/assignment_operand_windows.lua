local trace = {}
local records = {}

local function show(value)
  return records[value] or tostring(value)
end

local function record(...)
  local pieces = {}
  for i = 1, select('#', ...) do
    pieces[i] = show(select(i, ...))
  end
  trace[#trace + 1] = table.concat(pieces, ':')
end

local function observe(...)
  record('returns', select('#', ...))
  if select('#', ...) == 1 and type(...) == 'function' then
    local callback = ...
    observe(callback())
  else
    record(...)
  end
end

for _, active in ipairs({false, true}) do
  for _, preferred in ipairs({false, 8}) do
    for arity = 0, 3 do
      local function make()
        local out = setmetatable({}, {
          __newindex = function(_, key, value) record('store', key, value) end,
        })
        records[out] = 'out'
        record('make')
        return out
      end
      local values = {first = 17, preferred = preferred, fallback = 9, replacement = 6}
      local input = setmetatable({}, {
        __index = function(_, key)
          record('lookup', key)
          return values[key]
        end,
      })
      local function read(value)
        assert(value == input)
        record('read', arity)
        if arity == 0 then return end
        if arity == 1 then return false end
        if arity == 2 then return 17, nil end
        return 17, 2, 'extra'
      end
      local function notify(...)
        record('notify', select('#', ...), ...)
        return ...
      end
      record('case', active, preferred, arity)
      local arguments = {false, nil, 'extra arg'}
      observe(Probe(make, read, input, notify, active, unpack(arguments, 1, arity)))
    end
  end
end

return table.concat(trace, '|')

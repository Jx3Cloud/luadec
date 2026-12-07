local trace = {}
local function record(...)
  local pieces = {}
  for i = 1, select('#', ...) do
    pieces[i] = tostring(select(i, ...))
  end
  trace[#trace + 1] = table.concat(pieces, ':')
end

local function emit(...)
  record('emit', select('#', ...), ...)
  return ...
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
  for _, time in ipairs({false, 4}) do
    for _, start in ipairs({-8, 3}) do
      for _, ready in ipairs({false, true}) do
        local values = {start = start, seed = 10, value = 7, ready = ready}
        local state = setmetatable({}, {
          __index = function(_, key)
            record('read', key)
            return values[key]
          end,
          __newindex = function(_, key, value)
            record('write', key, value)
            values[key] = value
          end,
        })
        record('case', active, time, start, ready)
        observe(Probe(state, 2, time, active, emit))
      end
    end
  end
end

return table.concat(trace, '|')

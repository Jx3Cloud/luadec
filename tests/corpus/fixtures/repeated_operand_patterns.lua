local trace = {}
local remembered = {}

local function show(value)
  if type(value) ~= 'table' then return tostring(value) end
  local fields = {}
  for key, item in pairs(value) do
    fields[#fields + 1] = tostring(key) .. '=' .. show(item)
  end
  table.sort(fields)
  return '{' .. table.concat(fields, ',') .. '}'
end

local function record(...)
  local pieces = {}
  for index = 1, select('#', ...) do
    pieces[index] = show(select(index, ...))
  end
  trace[#trace + 1] = table.concat(pieces, ':')
end

function Mark(label, value)
  record('mark', label, value)
  return value
end

function Produce(label)
  record('produce', label)
  return 5, nil, 9
end

function Collect(...)
  record('collect', select('#', ...), ...)
  return ...
end

function Remember(label, callback)
  record('remember', label)
  remembered[#remembered + 1] = {label, callback}
end

for _, active in ipairs({false, true}) do
  for scenario = 1, 3 do
    local choice
    if scenario == 2 then choice = false end
    if scenario == 3 then choice = 17 end
    remembered = {}
    PublishedPatternResult = nil

    local function receiver(label, fields)
      local object
      fields.method = function(self, ...)
        assert(self == object)
        record('method', label, select('#', ...), ...)
        return ...
      end
      object = setmetatable({}, {
        __index = function(_, key)
          record('lookup', label, key)
          return fields[key]
        end,
        __newindex = function(_, key, value)
          record('store', label, key, value)
          fields[key] = value
        end,
      })
      return object
    end

    local input = {value = 10, result = false, receiver = receiver('nested', {})}
    local state = receiver('state', input)
    local function returned(...)
      record('returns', select('#', ...), ...)
    end

    record('case', active, scenario)
    local args = {2, nil, 4}
    returned(Probe(state, active, choice, unpack(args, 1, scenario)))
    for _, entry in ipairs(remembered) do
      record('invoke', entry[1], entry[2]())
    end
    record('state', input.result, PublishedPatternResult)
  end
end

return table.concat(trace, '|')

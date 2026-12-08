local observations = {}
for _, layout in ipairs({1, 2, 3, 4}) do
  for _, active in ipairs({false, true}) do
    local trace, fields = {}, {}
    local out
    local function log(message)
      trace[#trace + 1] = message
    end
    local function display(value)
      if value == out then return "record" end
      return tostring(value)
    end
    local function values(...)
      local pieces = {}
      for i = 1, select("#", ...) do
        pieces[i] = display(select(i, ...))
      end
      return table.concat(pieces, ",")
    end
    local function make()
      assert(out == nil)
      out = setmetatable({}, {
        __index = function(_, key)
          log("record-read " .. display(key))
          return fields[key]
        end,
        __newindex = function(_, key, value)
          log("record-write " .. display(key) .. " " .. display(value))
          fields[key] = value
        end,
      })
      return out
    end
    local function read(_)
      log("read")
      if layout == 1 then return 3, 9, 12 end
      if layout == 2 then return false, nil, 13 end
      if layout == 3 then return 6 end
      return nil, false, 15
    end
    local function notify(...)
      log("notify " .. values(...))
      return ...
    end
    local function follow(_, ...)
      log("follow " .. values(...))
      return ...
    end
    local data = {first = 5, fallback = 9, follow = follow, replacement = 4}
    if layout == 1 then data.preferred = 8 end
    if layout == 2 then data.preferred = false end
    if layout == 4 then data.first = false end
    local input = setmetatable({}, {
      __index = function(_, key)
        log("input-read " .. display(key))
        return data[key]
      end,
    })
    local result = values(Probe(make, read, input, notify, active, 7, nil, 11))
    local state = values(fields.first, fields.second, fields.third, fields[1])
    observations[#observations + 1] = table.concat(trace, "|") .. "\t" .. result .. "\t" .. state
  end
end

return table.concat(observations, "\n")

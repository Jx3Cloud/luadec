function Install(api, chooseKey)
  local function sum(n)
    if n == 0 then return 0 end
    return n + sum(n - 1)
  end

  function api.callbacks.total(n) return sum(n) end
  api[chooseKey()] = function(value) return value, nil, false end
  api["end"] = function() return api.callbacks.total end
  return sum
end

function Replace()
  local old = "first"
  local function read() return old end
  old = function() return "second" end
  return read
end

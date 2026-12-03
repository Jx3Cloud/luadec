function Straight(seed)
  local get, put
  do
    local value = seed
    get = function() return function() return value end end
    put = function(x) value = x end
  end
  local nextValue = seed + 1
  return get(), put, function() return nextValue end
end

function Branch(choose, seed)
  local get, put
  if choose then
    local value = seed
    get = function() return value end
    put = function(x) value = x end
  else
    local value = seed + 1
    get = function() return value end
    put = function(x) value = x end
  end
  local result = seed * 2
  local last = function() return result end
  return get, put, last
end

function Numeric()
  local callbacks = {}
  for i = 1, 3 do
    callbacks[i] = function() return i end
  end
  return callbacks
end

function Generic(keys)
  local callbacks = {}
  for i, item in ipairs(keys) do
    callbacks[i] = function() return item end
  end
  return callbacks
end

function Counters()
  local callbacks = {}
  for i = 1, 3 do
    local n = i * 10
    callbacks[i] = {
      function(x) n = n + x end,
      function() return n, i end
    }
  end
  return callbacks
end

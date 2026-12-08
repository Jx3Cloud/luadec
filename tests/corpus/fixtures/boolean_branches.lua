function Uncollected(entry)
  return not entry.collected and not entry.owned
end

function Choose(gate, get)
  local a, b, c, d
  if gate then a = true else a = get() end
  if gate then b = false else b = get() end
  if gate then c = get() else c = true end
  if gate then d = get() else d = false end
  return a, b, c, d
end

function Visit(enabled, nextObject, arguments, visit)
  if enabled() then
    while nextObject():ready(arguments()) do
      visit()
    end
  end
end

function LegacyArgs(label, ...)
  local function update(value)
    arg[2] = value
    return arg
  end
  return label, arg, update
end

function SubmitSelection(map, slot, enabled)
  local request = { header = { areaId = map }, rowIndex = slot }
  request.enabledFlag = enabled
  return Submit(request, { areaId = map })
end

function Ambiguous(value, branch)
  if branch then return { width = value } end
  return { height = value }
end

function Replace(value, nextValue)
  local row = { before = value }
  value = nextValue()
  row.before = value
  return row
end

function Capture(value)
  local row = { current = value }
  return row, function(replacement)
    value = replacement
    return value
  end
end

function Unnamed(value, key)
  return { [1] = value, [key] = value, ["end"] = value }
end

function ConflictingBindings(first, second)
  return { width = first }, { width = second }, function() return width end
end

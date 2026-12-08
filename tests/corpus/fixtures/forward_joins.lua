function Eligible(entry)
  return entry.group == 99 and entry.score and entry.score > 100
end

function Configure(frame, slot, file, index)
  if file ~= nil and file ~= "" then
    frame:GetBindings()[slot] = index and { file = file, frame = index } or file
  end
end

function RemoveLevel(rows, tick)
  local index = 1
  while true do
    local row = rows[index]
    if not row then break end
    tick(row.level)
    if row.level == 275 then
      table.remove(rows, index)
    else
      index = index + 1
    end
  end
  return index
end

function Wrap(index, step, settings)
  local value = index + step
  while value <= 0 or value > settings.count do
    if value <= 0 then
      value = value + settings.count
    elseif value > settings.count then
      value = value - settings.count
    end
  end
  return value
end

function Selected(source, dispatch)
  if not source or (source.total or 0) <= 0 then return nil end
  if not source.ready then dispatch(source) end
  return source.ready
end

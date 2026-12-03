function EventArguments()
  return arg1, rowCount, zoom
end

function InspectPanel(arg1)
  local rowCount = arg1:GetRowCount()
  local zoom = Panel.GetZoom()
  local id = GetID()
  return rowCount + zoom + id, rowCount, zoom, id
end

function ListenForItem(arg1_2)
  local rowCount_2 = arg1_2:GetRowCount()
  return function() return rowCount_2, rowCount, arg1 end
end

function ChangingSlot(arg1, change)
  local count = arg1:GetRowCount()
  if change then count = arg1:GetCapacity() end
  return count, count
end

function AllItemsReady(bag, slots)
  for key in pairs(slots) do
    local item = bag.GetItem(key)
    if item and not item.ready then
      return false
    end
  end
  return true
end

function LastSample(samples, read)
  local sum = 0
  for i = 1, samples do
    local value = read(i)
    if value then
      sum = sum + value
    end
  end
  return sum
end

function CarryAcrossIterations(samples, read, keep)
  local value = 0
  for i = 1, samples do
    value = read(i, value)
    keep(function() return value end)
  end
  return value
end

function ReadFirstMatch(samples, read)
  local value
  for i = 1, samples do
    value = read(i)
    if value then
      return value
    end
  end
end

function ReadBeforeAndAfter(samples, read, log)
  for i = 1, samples do
    local value = read(i)
    if value then log(value, value) end
  end
  local a, b, c, d, value = read()
  if value then log(value, value) end
  return a, b, c, d, value
end

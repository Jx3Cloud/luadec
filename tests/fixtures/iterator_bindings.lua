function Items(rows, collect)
  for position, entry in ipairs(rows) do
    collect(entry)
  end
end

function Keys(rows, collect)
  for name, amount in pairs(rows) do
    collect(name, amount)
  end
end

function Callbacks(rows, collect)
  for number, list in ipairs(rows) do
    for offset, element in ipairs(list) do
      collect(function() return number, element end)
    end
  end
end

function Three(iter, collect)
  for first, second, third in iter do
    collect(third)
  end
end

function Globals(rows, collect)
  for position, entry in ipairs(rows) do
    collect(function() return _, item, entry end)
  end
end

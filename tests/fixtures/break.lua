function scan(rows, stop)
  local total = 0
  for i, row in ipairs(rows) do
    for j = 1, #row do
      if row[j] == stop then break end
      total = total + row[j]
    end
    if i == stop then break end
    total = total + 10
  end
  local i = 0
  while i < #rows do
    i = i + 1
    if rows[i][1] == stop then break end
    total = total + 100
  end
  return total, i
end

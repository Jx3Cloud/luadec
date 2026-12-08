function Pick(mode, rows, record)
  local result = "missing"
  if mode == "keys" then
    for key, row in ipairs(rows) do
      record(key)
      if row.take then
        result = row.value
        break
      end
    end
  elseif mode == "reverse" then
    for key = #rows, 1, -1 do
      record(key)
      if rows[key].take then
        result = rows[key].value
        break
      end
    end
  else
    record(0)
  end
  record("done")
  return result
end

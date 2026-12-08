local saved = 47

function ClearSaved()
  saved = nil
  StoredGlobal = nil
  return saved, nil
end

function SaveArgument(value)
  saved = value
  return saved
end

function BranchValue(choose)
  local result
  if choose then result = 23 end
  return result, nil
end

function CapturedValue(write)
  local result
  write(function(value) result = value end)
  return result
end

function LegacyValue(...)
  return arg[1], arg.n, nil
end

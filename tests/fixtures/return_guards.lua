function HasFlag(row)
  if row.flag then return true end
  return false
end

function NotBefore(a, b)
  if a < b then return false else return true end
end

function Default(arg1, arg2)
  if arg1 then return arg1 end
  return arg2
end

function First(enabled, get)
  if not enabled then return false end
  return (get())
end

function All(enabled, get)
  if not enabled then return false end
  return get()
end

function Maybe(enabled, ...)
  if enabled then return ... end
end

function Route(n, log)
  if n == 1 then log("first")
  elseif n == 2 then return false
  elseif n == 3 then return true
  else return false end
  log("after")
  return "done"
end

function Fallback(n, log)
  if n == 1 then log("first")
  elseif n == 2 then return true
  elseif n == 3 then return false end
  return true
end

function Between(arg1, arg2, arg3)
  return not not (arg1 < arg2 and arg2 < arg3)
end

function LookupOrCompare(arg1, arg2, arg3)
  return not not (arg1.entry or arg2 < arg3)
end

function Guarded(arg1, arg2)
  if not not arg1() and arg2(not not arg1()) then return "match" end
  return "miss"
end

function TestEquality(get)
  if (not not get()) == get() then return "equal" end
  return "different"
end

function FrameVisible(lookup)
  local frame = lookup()
  if frame and frame:IsVisible() then
    return true
  end
  return false
end

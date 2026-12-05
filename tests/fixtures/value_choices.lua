function PickTask(showStart, task)
  return showStart and task.startTime or task.endTime
end

function PickOption(primary, enabled, candidate, backup)
  return (primary() or enabled()) and candidate() or backup()
end

function PickFallback(enabled, value, factory)
  return enabled and value or { entry = factory() }
end

function StoreValue(out, a, b, c)
  out.selected = (a or b) and c
end

function PickVararg(enabled, ...)
  return enabled and ... or 17
end

function SendDefaults(send, arg2, arg3)
  return send(arg2 or 0, arg3 or "label")
end

function PickOptional(arg1, read)
  local value
  if arg1 then value = arg1 else value = read() end
  return value
end

function ReadAgain(row)
  if row.value then return row.value end
  return 0
end

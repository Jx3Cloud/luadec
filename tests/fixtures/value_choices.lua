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

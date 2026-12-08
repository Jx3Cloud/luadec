function apply(member, record)
  if member then
    if member.active then
      if not member.has_effect() then record("add") end
    else
      record("remove")
    end
  end
  record("done")
end

function rule(option, restricted, record)
  if restricted then
    if option.id == 2 or option.id == 3 then record("match") end
  else
    record("default")
  end
  return true
end

function on_use(record)
  do return false, true end
  record("unreachable")
  return false, false
end

function on_remove(member)
  if not member then return end
  if (member.GetMode() == 1 and member.GetOptionLevel(10) == 1)
      or (member.GetMode() == 2 and member.GetOptionLevel(20) == 1) then
    member.activate()
  end
end

function select_group(probe)
  if (probe(1) or probe(2)) and (probe(3) or (probe(4) and probe(5))) then
    return "first"
  elseif (probe(6) and probe(7)) or probe(8) then
    return "second"
  end
  return "neither"
end

function eligible(member)
  if member.active and member.used > 0 and member.used >= 0.5 * member.capacity then
    if not member.hasFlag() then member.add() end
  else
    member.remove()
  end
end

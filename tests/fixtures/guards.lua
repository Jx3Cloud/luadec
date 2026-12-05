function classify(a, b, c, probe)
  if a == "skip" or probe("b", b) or probe("c", c) then
    return "hit"
  elseif a and probe("again", c) then
    return "late"
  else
    return "miss"
  end
end

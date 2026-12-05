function PowerPair(arg1)
  return (-2) ^ arg1, arg1 ^ -3
end

function NegativeFields(arg1)
  local t = { [-4] = -7, -12, 0.00000001 }
  for n = -2, -6, -2 do t[n] = (t[n] or 0) - arg1 end
  return t[-4], t[1], t[2], -9
end

function SignedOperands(arg1)
  return -arg1 ^ -2, (-arg1) ^ -2, arg1 - -2, arg1 .. -2
end

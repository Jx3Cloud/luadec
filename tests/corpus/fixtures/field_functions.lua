function InstallBoard(owner)
  local change = function(replacement)
    local old = owner
    owner = replacement
    return old
  end
  owner.OnScore = change
  local current = function() return owner end
  owner.OnReset = current
end

function InstallAliases(owner)
  local notify = function() return owner end
  owner.OnJoin = notify
  owner.OnLeave = notify
  return notify
end

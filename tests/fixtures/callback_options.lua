function BuildActions(labels, accept, cancel)
  return {
    title = labels.title,
    { text = labels.yes, action = function(value) return accept(value, labels.token) end },
    { text = labels.no, action = function(value) return cancel(value, labels.token) end }
  }
end

function Bind(head, ...)
  return {head, nil, nil, ...}
end

function Reset(a, b, c, observe)
  local function snapshot() return a, c end
  a, b, c = nil, nil, nil
  return observe(b, snapshot)
end

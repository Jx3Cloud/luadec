export type GeneratedSample = { path: string; source: string };

function* matrix<A, B, C>(
  family: string,
  first: Record<string, A>,
  second: Record<string, B>,
  third: Record<string, C>,
  render: (a: A, b: B, c: C) => string,
): Generator<GeneratedSample> {
  for (const [aName, a] of Object.entries(first)) {
    for (const [bName, b] of Object.entries(second)) {
      for (const [cName, c] of Object.entries(third)) {
        yield {
          path: `generated/${family}/${aName}-${bName}-${cName}.lua`,
          source: `${render(a, b, c).trim()}\n`,
        };
      }
    }
  }
}

export function* generatedSamples(): Generator<GeneratedSample> {
  yield {
    path: "generated/guards/skipped-returns.lua",
    source: `
function Audit(item, active)
  if item.mode ~= 0 and false then
    Notify(item)
    return
  elseif item.weight > Limit and active and false then
    Notify(item.weight)
    return
  elseif item.priority > Limit and active then
    Notify(item.priority)
  else
    Finish()
  end
  Reset()
end
`.trimStart(),
  };

  yield* matrix("guards", {
    truth: "value",
    inverted: "not value",
    equal: "value == row.key",
    ordered: "value < row.limit",
    field: "value and row.ready",
    fallback: "value or row.ready",
    grouped: "(value or row.ready) and probe(row)",
    alternate: "value and probe(row) or active",
    double: "value and (row.ready or probe(row))",
    compound: "row.ready and value ~= 0 and probe(row)",
    literal: "value and true or false",
    joined: "probe(row) == active or value == nil",
  }, {
    adjust: "value = value or row.default",
    store: "row.last = value",
    multi: "row.first, row.last = probe(row)",
    scoped: "local prior = row.last\n    row.last = value\n    emit(prior)",
    capture: "row.read = function() return value end",
    method: "row:observe(value)",
    forward: "return emit(value, row)",
    thunk: "return function() return emit(value) end",
  }, {
    result: "return value",
    pair: "return value, row.last",
    test: "return not not value",
    notify: "emit(value)\n  return row",
    fallback: "return value or row.default",
    table: "return { value, row.last }",
  }, (guard, action, tail) => `
function Run(row, active, probe, emit)
  local value = row.initial
  if ${guard} then
    ${action}
  end
  ${tail}
end`);

  yield* matrix("assignments", {
    indexFirst: "out[key], key",
    receiver: "out.first, out",
    fieldFirst: "out.first, slot",
    localFirst: "slot, out.first",
    repeated: "out[key], out[key]",
    fields: "out[key], out.last",
    indexLast: "key, out[key]",
    locals: "saved, slot",
    nested: "out.inner[key], out.first",
    wideIndex: "out[key], slot, saved",
    wideFields: "out.first, out.last, key",
    receiverFirst: "out, slot, out[key]",
  }, {
    call: "read(input)",
    single: "input.first",
    vararg: "input.first, ...",
    fallback: "input.first, input.preferred or input.fallback",
    guarded: "input.first, input.preferred and input.fallback",
    fixed: "read(input), input.fallback",
    swap: "key, slot, saved",
    clear: "nil, input.first, nil",
  }, {
    returnValues: "return out, slot, key, saved",
    notify: "return emit(out, slot, key)",
    early: "if not input.ready then return out, slot end\n  return emit(out, key)",
    localWrite: "slot = input.replacement\n  return emit(out, slot, key)",
    branchWrite: "if input.ready then slot = input.replacement end\n  return out, slot, key",
    capture: "return function() return emit(out, slot, key) end",
  }, (destinations, values, tail) => `
function Run(make, input, read, emit, ...)
  local out = make(input)
  local key, slot, saved = input.key, 4, input.seed
  ${destinations} = ${values}
  ${tail}
end`);

  yield* matrix("calls", {
    direct: "call(ARGS)",
    field: "row.emit(ARGS)",
    method: "row:emit(ARGS)",
    factory: "build(row)(ARGS)",
    indexed: "row[choose(row)](ARGS)",
    global: "Emit(ARGS)",
    nested: "row.owner:emit(ARGS)",
    staged: "handler(ARGS)",
  }, {
    empty: "",
    single: "value",
    fixed: "row.key, nil, row.value",
    guarded: "row.ready and value, lookup(row)",
    expand: "first(), ...",
    forwarded: "lookup(row), produce()",
    constructed: "row.left + row.right, { name = row.name }",
    truncated: "nil, read(...), false",
  }, {
    statement: "CALL\n  return value",
    tail: "return CALL",
    one: "return (CALL)",
    staged: "local result = CALL\n  return result, value",
    pair: "local result, extra = CALL\n  return consume(result, extra)",
    stored: "row.current, row.extra = CALL\n  return row",
    predicate: "if CALL then return value end\n  return row.key",
    nested: "return consume(CALL)",
  }, (call, args, use) => `
function Run(row, call, value, ...)
  local handler = row.emit
  ${use.replace("CALL", call.replace("ARGS", args))}
end`);

  yield* matrix("captures", {
    scalar: "local reserved = row.base",
    nil: "local reserved",
    parallel: "local reserved, extra = pair(row)",
    boolean: "local reserved = row.ready and row.base",
    constructor: "local reserved = { row.base, row.key }",
    method: "local reserved = row:observe()",
    arithmetic: "local reserved = row.base + row.delta",
    reassigned: "local reserved = row.base\n  reserved = update(reserved)",
  }, {
    single: "read = function() return reserved end",
    scoped: "do local value = row.base\n    read = function() return value end\n  end",
    nested: "read = function() return function() return row.base, reserved end end",
    shared: "read = function() return reserved end\n  write = function(value) reserved = value end",
    siblings: "read = function() return reserved end\n  write = function() return row.base end",
    branch: "if row.ready then\n    local value = row.base\n    read = function() return value end\n  else\n    read = function() return reserved end\n  end",
    numeric: "for index = 1, row.count do\n    read = function() return index, reserved end\n  end",
    iterator: "for key, value in pairs(row.values) do\n    read = function() return key, value, reserved end\n  end",
  }, {
    single: "return read",
    pair: "return read, write",
    value: "return read()",
    register: "register(read)\n  return reserved",
    forwarded: "return emit(read, write)",
    wrapper: "return function() return read() end",
    invoked: "emit(read())\n  return read",
    updated: "if write then write(row.base) end\n  return read, reserved",
  }, (setup, capture, tail) => `
function Run(row, register, emit)
  local read, write
  ${setup}
  ${capture}
  ${tail}
end`);

  yield* matrix("loops", {
    ascending: "for key = 1, #rows do\n    local value = rows[key]\n    BODY\n  end",
    descending: "for key = #rows, 1, -1 do\n    local value = rows[key]\n    BODY\n  end",
    step: "for key = 1, #rows, step do\n    local value = rows[key]\n    BODY\n  end",
    pairs: "for key, value in pairs(rows) do\n    BODY\n  end",
    ipairs: "for key, value in ipairs(rows) do\n    BODY\n  end",
    iterator: "for key, value in iterate(rows) do\n    BODY\n  end",
    while: "local key = 1\n  while key <= #rows and rows[key] do\n    local value = rows[key]\n    BODY\n    key = key + 1\n  end",
    repeat: "local key = 1\n  repeat\n    local value = rows[key]\n    BODY\n    key = key + 1\n  until key > #rows or not rows[key]",
  }, {
    collect: "total = total + measure(value)",
    skip: "if value then total = total + measure(value) end",
    stop: "if not value or value.stop then break end\n    total = total + measure(value)",
    returned: "if value and value.stop then return total, value end\n    emit(key)",
    captured: "local current = value\n    saved = function() return current end",
    branched: "if value and value.ready then\n      total = total + measure(value)\n    else\n      emit(key, value)\n    end",
    nested: "for _, part in pairs(value.parts) do\n      if part.stop then break end\n      total = total + measure(part)\n    end",
    stored: "rows[key], total = update(value), total + 1",
  }, {
    scalar: "return total",
    two: "return total, saved",
    invoke: "if saved then return saved() end\n  return total",
    forward: "return emit(rows, total)",
    notify: "emit(total)\n  return rows",
    fields: "rows.total = total\n  return rows",
    thunk: "return function() return saved, total end",
    guard: "return total > 0 and total or false",
  }, (loop, body, tail) => `
function Run(rows, step, iterate, emit)
  local total, saved = 0, nil
  ${loop.replace("BODY", body)}
  ${tail}
end`);

  yield* matrix("constructors", {
    pair: 2,
    seven: 7,
    fifteen: 15,
    thirtyOne: 31,
    beforeFlush: 49,
    atFlush: 50,
    afterFlush: 51,
    twoFlushes: 101,
  }, {
    values: (n: number) => Array.from({ length: n }, (_, i) => String(i + 1)).join(", "),
    computed: (n: number) => Array.from({ length: n }, (_, i) => `row.base + ${i + 1}`).join(", "),
    calls: (n: number) => Array.from({ length: n }, (_, i) => `read(row, ${i + 1})`).join(", "),
    fields: (n: number) => Array.from({ length: n }, (_, i) => `field${i + 1} = read(row, ${i + 1})`).join(", "),
    sparse: (n: number) => Array.from({ length: n }, (_, i) => `[${(i + 1) * 3}] = row.base`).join(", "),
    mixed: (n: number) => Array.from({ length: n }, (_, i) => i % 2 ? `field${i} = row.key` : "row.base").join(", "),
    open: (n: number) => `${Array.from({ length: n }, (_, i) => i + 1).join(", ")}, read(row)`,
    nested: (n: number) => Array.from({ length: n }, (_, i) => `{ row.key, index = ${i + 1} }`).join(", "),
  }, {
    plain: "return result",
    assigned: "row.output = result\n  return row",
    captured: "return function() return result[row.key] end",
    method: "return row:consume(result)",
    indexed: "return result[row.key], result",
    guarded: "if row.ready then return result end\n  return row.fallback",
    followup: "result[row.key] = read(row)\n  return result",
    nested: "return { contents = result, row.key }",
  }, (n, fields, tail) => `
function Run(row, read)
  local result = { ${fields(n)} }
  ${tail}
end`);

  yield* matrix("expressions", {
    direct: "left",
    added: "(left + right)",
    product: "(left * right)",
    negated: "(-left)",
    length: "#row.items",
    field: "row.value",
    lookup: "row[row.key]",
    call: "read(row)",
  }, {
    add: "+",
    subtract: "-",
    multiply: "*",
    divide: "/",
    modulo: "%",
    power: "^",
    concat: "..",
    compare: "<",
  }, {
    return: "return VALUE",
    index: "return row[VALUE]",
    field: "row.result = VALUE\n  return row",
    temporary: "local value = VALUE\n  return value, row.key",
    guarded: "if VALUE then return row.key end\n  return row.fallback",
    open: "return emit(VALUE, read(row))",
    keyed: "return { [VALUE] = row.key }",
    calculated: "return change(VALUE) and row.key",
  }, (lhs, operator, use) => `
function Run(row, left, right, read, emit)
  ${use.replace("VALUE", `${lhs} ${operator} measure(row)`)}
end`);

  yield* matrix("scopes", {
    guard: "if ready then\n    BODY\n  end",
    else: "if ready then\n    BODY\n  else\n    observe(row.key)\n  end",
    chained: "if ready then\n    BODY\n  elseif row.ready then\n    observe(row.value)\n  else\n    observe(row.key)\n  end",
    alternate: "if ready then\n    observe(row.key)\n  else\n    BODY\n  end",
    explicit: "do\n    BODY\n  end",
    loop: "while ready do\n    BODY\n    if row.stop then break end\n    ready = row.ready\n  end",
    repeat: "repeat\n    BODY\n  until ready or row.stop",
    closure: "local function update()\n    if ready then\n      BODY\n    end\n  end\n  update()",
  }, {
    slot: "local value = row.value\n    row.result = value",
    empty: "local value\n    value = look(row)\n    row.result = value",
    pair: "local first, second = look(row)\n    row.first, row.second = first, second",
    forceCapture: "local value = row.value\n    row.result = function() return value end",
    joined: "local value = row.preferred or row.value\n    row.result = value",
    tested: "local value = look(row)\n    if value then row.result = value end",
    reassigned: "local value = row.value\n    value = look(value)\n    row.result = value",
    reused: "local first, second = look(row)\n    first = emit(first, second)\n    row.result = first",
  }, {
    direct: "return row.result",
    second: "return row.result, row.second",
    field: "row.result = look(row.result)\n  return row",
    later: "local value = row.value\n  return emit(row.result, value)",
    scope: "do local value = look(row.result)\n    emit(value)\n  end\n  return row",
    capture: "return function() return row.result end",
    guarded: "if row.result then return row.result end\n  return row.fallback",
    notify: "emit(row.result)\n  return row.key",
  }, (block, body, tail) => `
function Run(row, ready, look, emit)
  ${block.replace("BODY", body)}
  ${tail}
end`);

  yield* matrix("open-results", {
    argument: "...",
    direct: "read(...)",
    method: "row:read(...)",
    member: "row.read(...)",
    factory: "resolve(row)(...)",
    truncated: "(read(...))",
    selected: "select(2, ...)",
    prefix: "row.left, ...",
  }, {
    reserved: "local first, second, extra",
    scalar: "local first, second, extra = row.base",
    trio: "local first, second, extra = row.left, row.right, row.base",
    call: "local first, second, extra = resolve(row)",
    index: "local first, second, extra = row[row.key]",
    pending: "local first, second, extra = read(row), row.right",
    check: "local first, second, extra = row.ready and row.left",
    swapped: "local first, second, extra = row.right, row.left",
  }, {
    assign: "first, second, extra = VALUES\n  return first, second, extra",
    forward: "return emit(first, VALUES)",
    return: "return first, VALUES",
    capture: "local left, right = VALUES\n  return function() return left, right, extra end",
    store: "row.first, row.second = VALUES\n  return row, first",
    table: "return { first, second, VALUES }",
    iterator: "for key, value in VALUES do\n    emit(first, key, value)\n  end\n  return extra",
    branch: "if row.ready then\n    first, second = VALUES\n    emit(first, second)\n  end\n  return second, extra",
  }, (producer, setup, tail) => `
function Run(row, read, emit, ...)
  ${setup}
  ${tail.replace("VALUES", producer)}
end`);
}

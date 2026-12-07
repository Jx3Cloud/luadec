// Known differences with Lua 5.1.5 at -O0, with or without debug information.
export const knownDifferences = new Map([
  ["basexx/basexx.lua", {
    prototypes: ["main.20"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["date/date.lua", {
    prototypes: ["main"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["dkjson/dkjson.lua", {
    prototypes: [
      "main", "main.0", "main.1", "main.2", "main.3", "main.4",
      "main.5", "main.6", "main.7", "main.8", "main.9", "main.10",
    ],
    counts: { signature: 12, instructions: 12, constants: 12, child_count: 5 },
  }],
  ["etlua/etlua.lua", {
    prototypes: ["main.14", "main.18"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["fun/fun.lua", {
    prototypes: ["main", "main.49"],
    counts: { signature: 1, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["inspect/inspect.lua", {
    prototypes: ["main"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["luacheck/lexer.lua", {
    prototypes: [
      "main", "main.0", "main.1", "main.2", "main.3", "main.4",
      "main.5", "main.6", "main.7", "main.8", "main.9", "main.10",
    ],
    counts: { signature: 12, instructions: 12, constants: 12, child_count: 5 },
  }],
  ["luacheck/parser.lua", {
    prototypes: ["main.36", "main.37"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["luaunit/luaunit.lua", {
    prototypes: ["main", "main.10", "main.62", "main.165"],
    counts: { signature: 1, instructions: 4, constants: 0, child_count: 0 },
  }],
  ["moses/moses.lua", {
    prototypes: ["main", "main.91"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/lapp.lua", {
    prototypes: ["main", "main.13", "main.14", "main.14.2", "main.14.3"],
    counts: { signature: 3, instructions: 5, constants: 2, child_count: 2 },
  }],
  ["serpent/serpent.lua", {
    prototypes: ["main.1.2", "main.1.6"],
    counts: { signature: 1, instructions: 2, constants: 0, child_count: 0 },
  }],
]);

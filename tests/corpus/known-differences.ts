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
  ["luacheck/config.lua", {
    prototypes: ["main.15"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["luacheck/filter.lua", {
    prototypes: ["main.0", "main.7"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["luacheck/format.lua", {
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
  ["luacheck/stages/parse_inline_options.lua", {
    prototypes: ["main.4"],
    counts: { signature: 1, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["luassert/formatters/init.lua", {
    prototypes: ["main", "main.9"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["luassert/matchers/core.lua", {
    prototypes: ["main.3.0"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["luassert/util.lua", {
    prototypes: ["main.14"],
    counts: { signature: 1, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["luaunit/luaunit.lua", {
    prototypes: ["main", "main.10", "main.62", "main.165"],
    counts: { signature: 1, instructions: 4, constants: 0, child_count: 0 },
  }],
  ["moses/moses.lua", {
    prototypes: ["main", "main.91"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["moses/moses_min.lua", {
    prototypes: ["main", "main.91"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/Date.lua", {
    prototypes: ["main", "main.28"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/Set.lua", {
    prototypes: ["main"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/array2d.lua", {
    prototypes: ["main.27"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/compat.lua", {
    prototypes: ["main.5"],
    counts: { signature: 1, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/comprehension.lua", {
    prototypes: ["main.0"],
    counts: { signature: 1, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/data.lua", {
    prototypes: ["main.11", "main.26"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/lapp.lua", {
    prototypes: ["main", "main.13", "main.14", "main.14.2", "main.14.3"],
    counts: { signature: 3, instructions: 5, constants: 2, child_count: 2 },
  }],
  ["penlight/lexer.lua", {
    prototypes: ["main.21"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/luabalanced.lua", {
    prototypes: [
      "main", "main.0", "main.1", "main.2", "main.3", "main.4",
      "main.5", "main.6",
    ],
    counts: { signature: 8, instructions: 8, constants: 8, child_count: 3 },
  }],
  ["penlight/pretty.lua", {
    prototypes: ["main.11", "main.11.4", "main.11.5"],
    counts: { signature: 0, instructions: 3, constants: 0, child_count: 0 },
  }],
  ["penlight/seq.lua", {
    prototypes: ["main.14", "main.22.0"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/sip.lua", {
    prototypes: ["main.5", "main.11.0"],
    counts: { signature: 0, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/strict.lua", {
    prototypes: ["main.1"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/stringio.lua", {
    prototypes: ["main.9"],
    counts: { signature: 0, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/stringx.lua", {
    prototypes: ["main.51"],
    counts: { signature: 1, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["penlight/utils.lua", {
    prototypes: ["main", "main.10.0"],
    counts: { signature: 1, instructions: 2, constants: 0, child_count: 0 },
  }],
  ["penlight/xml.lua", {
    prototypes: ["main"],
    counts: { signature: 1, instructions: 1, constants: 0, child_count: 0 },
  }],
  ["serpent/serpent.lua", {
    prototypes: ["main.1.2", "main.1.6"],
    counts: { signature: 1, instructions: 2, constants: 0, child_count: 0 },
  }],
]);

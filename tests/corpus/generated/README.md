# Generated Lua regression corpus

```sh
bun tests/corpus/run.ts generated
```

The generator produces 4,736 cases that vary short-circuit guards, assignments, call frames, captures, loop exits, table constructor boundaries, expressions, lexical scopes, and open results. The runner compiles them with and without debug information for 9,472 chunks. It compares against the [generated baseline](known-differences.json) and writes `target/corpus/generated.jsonl`.

Both Lua 5.1.5 and Lua 5.1.2 have 8,370 exact recompilations and 1,102 chunks with differences.
All original chunks decode and serialize byte for byte.

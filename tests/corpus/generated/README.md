# Generated Lua regression corpus

```sh
bun tests/corpus/run.ts generated
```

The generator produces 4,736 cases that vary short-circuit guards, assignments, call frames, captures, loop exits, table constructor boundaries, expressions, lexical scopes, and open results. The runner compiles them with and without debug information for 9,472 chunks. It compares against the [generated baseline](known-differences.json) and writes `target/corpus/generated.jsonl`.

The default Lua 5.1.5 baseline has 8,370 exact recompilations and 1,102 chunks with differences.
Lua 5.1.2 has 8,274 exact recompilations and 1,198 chunks with differences. All original chunks
decode and serialize byte for byte with both compilers. [Lua 5.1.2 overrides](known-differences-5.1.2.json)

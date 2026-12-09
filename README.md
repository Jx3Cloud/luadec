# deluac

`deluac` disassembles Lua 5.1 bytecode and reconstructs Lua source. Install the CLI from crates.io with Cargo. Building the bundled Lua compiler requires a C toolchain.

```sh
cargo install deluac --locked
deluac --source script.luac > recovered.lua
```

From a source checkout, use `cargo install --path . --locked` to install or `cargo run -- --source script.luac` to run directly.

Omit `--source` for the instruction listing. The reader takes endianness, integer widths, instruction width and number format from each chunk header. The decompiler lifts functions into an intermediate representation, follows register uses and renders structured Lua. A function with unrecognized control flow uses explicit basic blocks. Its neighbors can still use ordinary Lua syntax.

The [analysis and transform inventory](PASSES.md) describes the rules used during lifting, simplification and source layout, with their code entry points. The decompiler code uses the [MIT license](LICENSE). The third-party corpus sources have their own [licenses and attributions](tests/corpus/samples/README.md).

The default, `-O0`, favors bytecode roundtrips. It preserves explicit return branches, recoverable unreachable regions after an early return, and some unused initial values whose declarations affect Lua 5.1 register allocation. Add `-O3` to fold equivalent return branches and remove dead scalar initializers for readability. The cleanup checks liveness and captures before removing an assignment. Both levels apply to single files, directory reconstruction and `--roundtrip`.

Generated local names get an underscore prefix where the renderer can verify that the binding has no reads in its scope. The prefix retains the binding and all of its writes.

Each reconstructed chunk starts with a Lua comment that records the original binary layout, the optimization level and the verification compiler. The compiler checks the emitted source and the comment reports executable bytecode equality and both indexed and resolved IR equality. Differences name the first affected prototype. Source verification uses bundled Lua 5.1.5 by default. Pass `--source --luac PROGRAM` to choose another compiler, or add `--solve` to try alternate layouts before reporting the emitted result.

Use `--string-encoding ENCODING` to choose how to interpret the string bytes stored in the chunk. The default, `auto`, uses unambiguous strings in the chunk to decide how to display strings that are valid in both UTF-8 and GB18030. Explicit names and aliases come from `encoding_rs`, including `big5`, `shift_jis`, and `windows-1252`. The alias `iso-8859-1` selects Windows-1252. [Encoding names and aliases](https://encoding.spec.whatwg.org/#names-and-labels)

Use `--output-encoding ENCODING` to choose the reconstructed file's encoding. It accepts ASCII-compatible `encoding_rs` codecs and defaults to UTF-8. UTF-16 and ISO-2022-JP are available for interpreting strings. The renderer writes readable text directly in a literal when Lua 5.1 reads it back as the original bytes. Otherwise it uses byte escapes and includes a readable comment when possible. Both options work with `--source` and `--roundtrip`, including `--solve`.

```sh
cargo run -- --source --string-encoding shift_jis --output-encoding shift_jis script.luac > recovered.lua
```

To reconstruct a directory of scripts, run the same tool on the local files.

```sh
cargo run --release -- --source scripts --output-dir recovered
```

The command identifies compiled chunks by their Lua signature, including chunks with unusual extensions. It preserves relative paths and copies text scripts and supporting assets byte for byte. Choose a new output directory outside the input tree, with an existing parent. An unreadable chunk or a symbolic link inside the tree reports the input path and discards the partial output.

## Round-trip samples

```sh
cargo run --release -- --roundtrip scripts > roundtrip.jsonl
```

The command reconstructs and recompiles each local Lua 5.1 chunk. Each report row records whether decoding and re-encoding reproduced the input bytes and whether the recompiled executable structure matches. The source comparison uses the layouts declared by the two chunks, ignores debug metadata, and compares function signatures, instructions, constants, and child prototypes. `unreachable_suffix_only` identifies differences confined to code that control flow cannot reach. Add `--require-identical` to make any executable difference fail the command. A chunk using a different Lua number model receives its own status.

Use `--luac PROGRAM` to verify with a specific Lua 5.1 compiler. By default the roundtrip uses bundled Lua 5.1.5. Lua 5.1.2 through 5.1.4 emit the same instructions for `value and true or false`, and Lua 5.1.5 changes that sequence. The chunk header records the binary layout and the version marker shared by these Lua 5.1 releases.

Use the Lua 5.1 compiler release that produced the input when checking for bytecode equality. For chunks produced by Lua 5.1.2, select that release explicitly.

```sh
target/release/deluac -O0 --roundtrip --roundtrip-details \
  --luac /path/to/lua-5.1.2/src/luac /path/to/compiled-scripts > roundtrip-5.1.2.jsonl
```

The `boolean_coercion_only` field identifies chunks whose differing instructions normalize to the same boolean conversion and matching branch destinations. This comparison covers the literal truthiness sequences emitted by both compiler releases and the corresponding `NOT` sequences. With `--roundtrip-details`, the same field identifies individual prototypes. These results still have status `different` and fail `--require-identical`.

The `reference_layout_only` field identifies chunks whose instructions agree after resolving constant operands by value and matching upvalue slots through their closure bindings. Register operands, instruction boundaries, jump targets, prototype order, and the number model must agree. Debug metadata and unreferenced constants are outside this comparison. These chunks retain status `different` for `--require-identical`.

Use `--roundtrip-details` to locate differences by prototype path. Paths such as `main.0.2` use zero-based child indices, as in the disassembly. Each entry gives the first differing instruction word or constant index, both sizes, and both signatures in the order upvalues, parameters, vararg flags, and stack slots. A change in the number of child functions appears on their parent.

Add `--compare-ir` to include an `ir` field with indexed and resolved comparisons of the renderer input. The resolved comparison looks up constants by value and skips stack ceilings and `CLOSE` instruction addresses. Both comparisons preserve register numbers, scopes and captures. `first_difference` gives the first prototype that differs in the resolved comparison.

Add `--solve` at `-O0` to search layout choices with the selected compiler. The renderer can keep a computed field receiver in a local, combine staged stores into a parallel assignment, or return a short-circuit expression that shares a fallback. It can also move a terminal return inside a loop or scope temporary locals so a later declaration can reuse their registers. It tries combinations of layout choices within each function, starting with the fewest changes. The search uses up to 32 additional compilations per chunk. Each accepted candidate fixes at least one differing prototype and preserves the earlier exact matches. The command emits the latest accepted source. Roundtrip reports include the number of attempts and whether the search found a new form that matches every prototype.

```sh
target/release/deluac -O0 --source --solve \
  --luac /path/to/lua-5.1.2/src/luac script.luac > recovered.lua
```

To run the bytecode produced from the recovered source, write it to a new tree.

```sh
cargo run --release -- --roundtrip --roundtrip-details \
  --recompiled-dir recompiled scripts > roundtrip.jsonl
```

The export preserves each original chunk's serialized layout and copies accompanying files byte for byte. If the compiler uses a different Lua number model or a chunk cannot fit its original layout, the export reports the error and removes the partial tree.

## Regression corpus

Select a corpus by name.

```sh
bun tests/corpus/run.ts luarocks
bun tests/corpus/run.ts generated
bun tests/corpus/run.ts fixtures
bun tests/corpus/run.ts all
```

- `luarocks` compiles 5,189 checked-in Lua sources from 109 releases with and without debug information for 10,378 chunks. [Sample sources and baseline](tests/corpus/samples/README.md)
- `generated` compiles 4,736 generated Lua sources with and without debug information for 9,472 chunks. [Generated corpus](tests/corpus/generated/README.md)
- `fixtures` runs the Rust round-trip integration tests with the bundled compiler, including runtime and solver checks for the 1,139 operand and replay cases. [Fixture sources](tests/corpus/fixtures)
- `all` runs the three checked-in suites and checks each suite against its own expectations.

The LuaRocks and generated suites default to Lua 5.1.5 and write `target/corpus/luarocks.jsonl` and `target/corpus/generated.jsonl`. Each chunk is checked for bytecode decoding, serialization, and source recompilation. A newly differing prototype or an increase in any difference count fails the check.

Use `--lua-version 5.1.2` for the same source corpora with the matching compiler and its own baseline. Reports have a `-5.1.2.jsonl` suffix. The runner looks for `luac5.1.2` on `PATH`, or accepts a path with `--luac`. The Rust fixtures use the bundled Lua 5.1.5 compiler. [Official Lua source releases](https://www.lua.org/ftp/)

```sh
bun tests/corpus/run.ts luarocks --lua-version 5.1.2 --luac /path/to/lua-5.1.2/src/luac
```

Store Lua source when it reproduces the case with the corpus compiler. This keeps samples readable and lets the runner build both debug and stripped variants. Store original bytecode when a regression depends on a specific compiler output or serialized layout. LuaRocks samples use Lua source.

The `bytecode` corpus takes an existing compiled chunk or directory of chunks. Use the Lua 5.1 compiler release that produced the inputs. The default report is `target/corpus/external.jsonl`.

```sh
bun tests/corpus/run.ts bytecode /path/to/compiled-scripts --luac /path/to/luac
bun tests/corpus/run.ts bytecode /path/to/compiled-scripts --luac /path/to/luac \
  --baseline target/corpus/external.jsonl
```

Compare reports for the same inputs and compiler. A comparison checks that the chunk paths match and writes `target/corpus/external-current.jsonl`. Store local fixture copies and baselines under the Git-ignored `tests/corpus/private/` directory. The runner also accepts an extraction directory directly.

## Helper tools

Summarize a round-trip report or compare two reports that cover the same chunk paths. The comparison shows exact-bytecode gains and losses, new differing prototypes when both reports use `--roundtrip-details`, and IR changes when both include `--compare-ir`. Use the same compiler and options when checking a decompiler change.

```sh
bun tools/roundtrip-report.ts roundtrip.jsonl
bun tools/roundtrip-report.ts before.jsonl after.jsonl
```

Compare runtime traces with a Lua exercise that loads the input path from `arg[1]` and prints the observed results. The helper runs each input in a separate Lua process and compares stdout byte for byte. Pass `--lua PROGRAM` to choose the interpreter. For a batch, pass both input directories and `--paths FILE` with one shared relative path per line.

```sh
bun tools/compare-runtime.ts exercise.lua original.luac recovered.lua
```

## Runtime fixtures

The iteration-local sample checks that a temporary introduced inside a loop stays in the loop even when a later assignment reuses its register. It compares the original register assignments and verifies that callbacks retain the shared value of a local captured across iterations. [Sample source](tests/corpus/fixtures/iteration_locals.lua)

```sh
cargo test
```

The tests compile small Lua programs with the bundled Lua 5.1 compiler and execute the original bytecode and recovered source in separate VMs. The [sample programs](tests/corpus/fixtures) cover short-circuit guards, branches that share an exit, unreachable statements and exits from nested loops. The [test harness](tests/roundtrip.rs) checks call order, return values and the expected source constructs. It also reconstructs each sample with debug names stripped and with an alternate serialized layout.

The grouped guard sample uses callbacks that read the same state more than once. Its tests vary the values returned by successive getter calls. The harness also compares the call trace for every way to group five predicates with `and` and `or`, and checks the operand order seen by Lua comparison metamethods. [Sample source](tests/corpus/fixtures/grouped_guards.lua)

When a stripped local holds a predicate result, the renderer can name it from the call. For example, `IsServiceReady()` yields `isServiceReady` and `UI_IsDrawerOpen()` yields `uiIsDrawerOpen`. The original value and its Lua type are preserved. A register reused for different predicates keeps a neutral name. [Local name sample](tests/corpus/fixtures/local_names.lua)

The return guard sample distinguishes truth tests from expressions whose callers observe the result type. For example, `a < b and b < c` already returns a boolean. A field lookup can return a string or nil, so a function returning its truth value can still need `not not row.flag`. [Sample source](tests/corpus/fixtures/return_guards.lua)

The numeric sample checks signed constants in table keys, loops and powers, including the different results of `(-x) ^ -2` and `-x ^ -2`. The harness also reconstructs four-byte and eight-byte floating-point constants in both byte orders and checks their values in Lua. [Sample source](tests/corpus/fixtures/numeric_literals.lua)

The closure sample exercises callbacks after their creating function or loop has finished. It checks that sibling callbacks see each other's writes, including `false` and `nil`, and that separate iterations retain independent values. The decompiler uses lexical locals for proven branch and loop lifetimes. Where a close can change the binding on just one control-flow path, a one-element Lua table tracks the shared value. [Sample source](tests/corpus/fixtures/captured_locals.lua)

The value-choice sample covers expressions such as `enabled and task.startTime or task.endTime`. The tests check which fields and functions Lua evaluates, which operand it returns, and how many values reach the caller. They also exercise all 224 ways to group five operands with `and` and `or` in both branch and return expressions. [Sample source](tests/corpus/fixtures/value_choices.lua)

The boolean branch sample checks which paths return a strict boolean and which preserve a selected value, including nil. A guarded loop checks method lookup order, how often the receiver is evaluated, and how many arguments reach the method. The vararg case captures the Lua 5.1 implicit argument table and checks its identity, length and nil entries. [Sample source](tests/corpus/fixtures/boolean_branches.lua)

To cover another reconstruction pattern, add a Lua sample, exercise both sides of its branches, and assert the source construct a reader should see.

The forward-join sample follows guards whose paths return different Lua values, build a table, or return early. Its loops remove adjacent rows and wrap indices across multiple iterations. The harness checks which field reads and callbacks occur on each path. [Sample source](tests/corpus/fixtures/forward_joins.lua)

The harness also generates functions that capture locals on both sides of register 128 and a table initializer with over 12,000 instructions. These exercise the register tracking and branch analysis on the same alternate serialized layouts as the smaller samples.

The callback options sample creates two entries with callbacks and passes positional arguments that include nil. The table tests also compare Lua 5.1 iteration order for keyed records and check when a positional value is read relative to a later named field. [Callback options sample](tests/corpus/fixtures/callback_options.lua)

The loop-exit sample checks which rows an iterator visits before a forwarded `break` and which code runs after the loop. A generated 300-event dispatcher checks the first, middle, last and unmatched cases, including callbacks that return `nil` or `false`. [Loop-exit sample](tests/corpus/fixtures/loop_exits.lua)

For stripped generic loops, the renderer uses `index, item` for `ipairs` and `key, value` for `pairs` when those names are available. An unused result can appear as `_` in its original position. The iterator sample covers nested callbacks, a three-result custom iterator, globals named `_` and `item`, and the names recorded in a chunk with debug information. [Iterator sample](tests/corpus/fixtures/iterator_bindings.lua)

Lua 5.1 can clear an upvalue by copying a fresh stack slot into it. The decompiler renders that assignment as `saved = nil`. The sample also checks conditional writes, captured locals, the implicit vararg table and trailing nil return values. [Initial nil sample](tests/corpus/fixtures/initial_nil.lua)

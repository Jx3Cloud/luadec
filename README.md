# Lua 5.1 decompiler

To read one local compiled script, run the decompiler from the repository root.

```sh
cargo run -p luadec -- --source script.luac > recovered.lua
```

Omit `--source` for the instruction listing. The reader takes endianness, integer widths, instruction width and number format from each chunk header. The decompiler lifts functions into an intermediate representation, follows register uses and renders structured Lua. A function with unrecognized control flow uses explicit basic blocks. Its neighbors can still use ordinary Lua syntax.

Printable UTF-8 appears directly in string literals. For GB18030, the renderer keeps the original byte escapes and adds a readable comment. When a byte sequence is valid in both encodings, the renderer uses the other strings in the chunk as evidence.

## Round-trip samples

```sh
cargo test -p luadec
```

The tests compile small Lua programs with the bundled Lua 5.1 compiler and execute the original bytecode and recovered source in separate VMs. The [sample programs](tests/fixtures) cover short-circuit guards, branch chains and exits from nested loops. The [test harness](tests/roundtrip.rs) checks call order, return values and the expected source constructs. It also reconstructs each sample with debug names stripped and with an alternate serialized layout.

To cover another reconstruction pattern, add a Lua sample, exercise both sides of its branches, and assert the source construct a reader should see.

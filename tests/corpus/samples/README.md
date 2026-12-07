# LuaRocks regression samples

These 21 Lua files come from 20 releases published on LuaRocks. The runner discovers `.lua` files in this directory and compiles them with Lua 5.1.5, with and without debug information. It reads the checked-in sources and needs no LuaRocks installation or downloads for the corpus.

Each package directory retains its upstream notice in the source or an accompanying license file. Binaryheap and etlua publish their copyright and license notices in their release READMEs. Their accompanying files include those notices with the MIT license text.

| LuaRocks release | Included upstream source |
| --- | --- |
| ansicolors 1.0.2-3 | `ansicolors.lua` from [v1.0.2](https://github.com/kikito/ansicolors.lua/tree/v1.0.2) |
| argparse 0.7.2-1 | `src/argparse.lua` from [0.7.2](https://github.com/luarocks/argparse/tree/0.7.2) |
| basexx 0.4.1-1 | `lib/basexx.lua` from [v0.4.1](https://github.com/aiq/basexx/tree/v0.4.1) |
| binaryheap 0.4-1 | `src/binaryheap.lua` from [version_0v4](https://github.com/Tieske/binaryheap.lua/tree/version_0v4) |
| date 2.2.1-1 | `src/date.lua` from [version_2.2.1](https://github.com/Tieske/date/tree/version_2.2.1) |
| dkjson 2.11-1 | [dkjson-2.11.lua](https://dkolf.de/dkjson-lua/dkjson-2.11.lua) |
| etlua 1.3.0-1 | `etlua.lua` from [v1.3.0](https://github.com/leafo/etlua/tree/v1.3.0) |
| ftcsv 1.5.0-1 | `ftcsv.lua` from [1.5.0](https://github.com/FourierTransformer/ftcsv/tree/1.5.0) |
| fun 0.1.3-1 | `fun.lua` from [0.1.3](https://github.com/luafun/luafun/tree/0.1.3) |
| inifile 1.1-1 | `inifile.lua` from [v1.1](https://github.com/bartbes/inifile/tree/v1.1) |
| inspect 3.1.3-0 | `inspect.lua` from [v3.1.3](https://github.com/kikito/inspect.lua/tree/v3.1.3) |
| luacheck 1.2.0-1 | `src/luacheck/lexer.lua` and `src/luacheck/parser.lua` from [v1.2.0](https://github.com/lunarmodules/luacheck/tree/v1.2.0) |
| luassert 1.9.0-1 | `src/assertions.lua` from [v1.9.0](https://github.com/lunarmodules/luassert/tree/v1.9.0) |
| LuaUnit 3.4-1 | `luaunit.lua` from [LUAUNIT_V3_4](https://github.com/bluebird75/luaunit/tree/LUAUNIT_V3_4) |
| middleclass 4.1.1-0 | `middleclass.lua` from [v4.1.1](https://github.com/kikito/middleclass/tree/v4.1.1) |
| moses 2.1.0-1 | `moses.lua` from [Moses-2.1.0-1](https://github.com/Yonaba/Moses/tree/Moses-2.1.0-1) |
| penlight 1.14.0-3 | `lua/pl/lapp.lua` from [1.14.0](https://github.com/lunarmodules/Penlight/tree/1.14.0) |
| say 1.4.1-3 | `src/say/init.lua` from [v1.4.1](https://github.com/lunarmodules/say/tree/v1.4.1) |
| serpent 0.30-2 | `src/serpent.lua` from [0.30](https://github.com/pkulchenko/serpent/tree/0.30) |
| xml2lua 1.6-2 | `XmlParser.lua` from [v1.6-2](https://github.com/manoelcampos/xml2lua/tree/v1.6-2) |

Add a Lua 5.1 sample and its license notice to extend the corpus. New samples must round-trip exactly unless a measured difference is recorded in [known-differences.ts](../known-differences.ts).

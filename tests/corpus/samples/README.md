# LuaRocks regression samples

The corpus contains 5,189 checked-in Lua files from 109 LuaRocks releases.
The runner compiles them with and without debug information for 10,378 chunks per compiler version.
It reads the local sample files without installing the rocks or their dependencies.

The sample folders retain the upstream copyright and license notices.
The expanded collection covers Lua modules and runtime files from the releases below, skipping
byte-identical duplicates and files that require syntax beyond Lua 5.1.

The default Lua 5.1.5 baseline has 8,998 exact recompilations and 1,380 chunks with differences.
Lua 5.1.2 has 8,996 exact recompilations and 1,382 chunks with differences. All original chunks
decode and serialize byte for byte with both compilers. The expected differing prototypes and counts
are shared by each sample's debug and stripped variants. [Lua 5.1.5 baseline](known-differences.json) · [Lua 5.1.2 overrides](known-differences-5.1.2.json)

## Initial releases

Binaryheap and etlua publish their copyright and license notices in their release READMEs.
Their accompanying files include those notices with the MIT license text.

Luacheck's bundled SHA-1 code retains its own license. Its `lua53_ops.lua` backend requires Lua 5.3
bitwise syntax. The corpus covers its other backends with Lua 5.1.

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
| luacheck 1.2.0-1 | 54 Lua 5.1 modules under `src/luacheck/` and `bin/luacheck.lua` from [v1.2.0](https://github.com/lunarmodules/luacheck/tree/v1.2.0) |
| luassert 1.9.0-1 | 28 published modules under `src/` from [v1.9.0](https://github.com/lunarmodules/luassert/tree/v1.9.0) |
| LuaUnit 3.4-1 | `luaunit.lua` from [LUAUNIT_V3_4](https://github.com/bluebird75/luaunit/tree/LUAUNIT_V3_4) |
| middleclass 4.1.1-0 | `middleclass.lua` from [v4.1.1](https://github.com/kikito/middleclass/tree/v4.1.1) |
| moses 2.1.0-1 | `moses.lua` and `moses_min.lua` from [Moses-2.1.0-1](https://github.com/Yonaba/Moses/tree/Moses-2.1.0-1) |
| penlight 1.14.0-3 | 39 published modules under `lua/pl/` from [1.14.0](https://github.com/lunarmodules/Penlight/tree/1.14.0) |
| say 1.4.1-3 | `src/say/init.lua` from [v1.4.1](https://github.com/lunarmodules/say/tree/v1.4.1) |
| serpent 0.30-2 | `src/serpent.lua` from [0.30](https://github.com/pkulchenko/serpent/tree/0.30) |
| xml2lua 1.6-2 | `xml2lua.lua`, `XmlParser.lua`, and three `xmlhandler/` modules from [v1.6-2](https://github.com/manoelcampos/xml2lua/tree/v1.6-2) |

## Additional releases

| LuaRocks release | Upstream source | Lua files |
| --- | --- | ---: |
| aerial.nvim 4.0.0-1 | [v4.0.0](https://github.com/stevearc/aerial.nvim/tree/v4.0.0) | 33 |
| apioak 0.6.1-1 | [v0.6.1](https://github.com/apioak/apioak/tree/v0.6.1) | 78 |
| apisix 2.4-0 | [2.4](https://github.com/apache/apisix/tree/2.4) | 129 |
| auto-session 2.5.1-1 | [v2.5.1](https://github.com/rmagatti/auto-session/tree/v2.5.1) | 9 |
| avante.nvim 0.5.0-1 | [v0.5.0](https://github.com/avante-corp/avante.nvim/tree/v0.5.0) | 101 |
| blink.cmp 1.10.2-1 | [v1.10.2](https://github.com/Saghen/blink.cmp/tree/v1.10.2) | 125 |
| busted 2.3.0-1 | [v2.3.0](https://github.com/lunarmodules/busted/tree/v2.3.0) | 50 |
| catppuccin 0.1.0-1 | [v0.1.0-1](https://github.com/UrNightmaree/catppuccin-lua/tree/v0.1.0-1) | 5 |
| conform.nvim 9.1.0-1 | [v9.1.0](https://github.com/stevearc/conform.nvim/tree/v9.1.0) | 256 |
| copilot.lua 3.1.9-1 | [v3.1.9](https://github.com/zbirenbaum/copilot.lua/tree/v3.1.9) | 40 |
| distant.nvim 0.1.2-1 | [v0.1.2](https://github.com/chipsenkbeil/distant.nvim/tree/v0.1.2) | 24 |
| dressing.nvim 3.1.1-1 | [v3.1.1](https://github.com/stevearc/dressing.nvim/tree/v3.1.1) | 14 |
| fidget.nvim 1.6.0-1 | [v1.6.0](https://github.com/j-hui/fidget.nvim/tree/v1.6.0) | 20 |
| flash.nvim 2.1.0-1 | [v2.1.0](https://github.com/folke/flash.nvim/tree/v2.1.0) | 22 |
| gitsigns.nvim 2.1.0-1 | [a462f416e2ce4744531c6256252dee99a7d34a83](https://github.com/lewis6991/gitsigns.nvim/tree/a462f416e2ce4744531c6256252dee99a7d34a83) | 44 |
| grug-far.nvim 1.6.78-1 | [11595bf747edc270bce2069d1020502ad4ae56cf](https://github.com/MagicDuck/grug-far.nvim/tree/11595bf747edc270bce2069d1020502ad4ae56cf) | 78 |
| gruvbox.nvim 2.0.0-1 | [2.0.0](https://github.com/ellisonleao/gruvbox.nvim/tree/2.0.0) | 2 |
| heirline.nvim 1.0.8-1 | [v1.0.8](https://github.com/rebelot/heirline.nvim/tree/v1.0.8) | 8 |
| img-clip.nvim 0.6.0-1 | [v0.6.0](https://github.com/hakonharnes/img-clip.nvim/tree/v0.6.0) | 10 |
| indent-blankline.nvim 3.10.1-1 | [v3.10.1](https://github.com/lukas-reineke/indent-blankline.nvim/tree/v3.10.1) | 14 |
| kong 3.9.5-0 | [3.9.5](https://github.com/Kong/kong/tree/3.9.5) | 563 |
| kulala.nvim 6.31.1-1 | [v6.31.1](https://github.com/dont-be-evil-company/kulala.nvim/tree/v6.31.1) | 79 |
| lapis 1.20.0-1 | [v1.20.0](https://github.com/leafo/lapis/tree/v1.20.0) | 85 |
| lazy.nvim 11.17.5-1 | [v11.17.5](https://github.com/folke/lazy.nvim/tree/v11.17.5) | 54 |
| lazydev.nvim 1.10.0-1 | [v1.10.0](https://github.com/folke/lazydev.nvim/tree/v1.10.0) | 13 |
| ldoc 1.5.0-1 | [v1.5.0](https://github.com/lunarmodules/ldoc/tree/v1.5.0) | 31 |
| lpeg_patterns 0.5-0 | [v0.5](https://github.com/daurnimator/lpeg_patterns/tree/v0.5) | 9 |
| lua_cliargs 3.0.2-1 | [v3.0.2](https://github.com/lunarmodules/lua_cliargs/tree/v3.0.2) | 14 |
| lua-cjson 2.1.0.10-1 | [2.1.0.10](https://github.com/openresty/lua-cjson/tree/2.1.0.10) | 3 |
| lua-resty-aws 1.7.3-1 | [1.7.3](https://github.com/Kong/lua-resty-aws/tree/1.7.3) | 21 |
| lua-resty-dns-client 6.0.2-1 | [6.0.2](https://github.com/Kong/lua-resty-dns-client/tree/6.0.2) | 6 |
| lua-resty-healthcheck 3.1.2-1 | [3.1.2](https://github.com/Kong/lua-resty-healthcheck/tree/3.1.2) | 1 |
| lua-resty-http 0.18.0-0 | [v0.18.0](https://github.com/ledgetech/lua-resty-http/tree/v0.18.0) | 2 |
| lua-resty-jwt 0.4.0-1 | [v0.4.0](https://github.com/cdbattags/lua-resty-jwt/tree/v0.4.0) | 6 |
| lua-resty-kafka 0.23-0 | [v0.23](https://github.com/doujiang24/lua-resty-kafka/tree/v0.23) | 12 |
| lua-resty-ljsonschema 1.2.0-2 | [1.2.0](https://github.com/Tieske/lua-resty-ljsonschema/tree/1.2.0) | 4 |
| lua-resty-mlcache 2.8.0-1 | [2.8.0](https://github.com/thibaultcha/lua-resty-mlcache/tree/2.8.0) | 2 |
| lua-resty-openssl 1.10.0-1 | [1.10.0](https://github.com/fffonion/lua-resty-openssl/tree/1.10.0) | 80 |
| lua-resty-radixtree 2.9.2-0 | [v2.9.2](https://github.com/api7/lua-resty-radixtree/tree/v2.9.2) | 1 |
| lua-resty-requests 0.7.3-1 | [v0.7.3](https://github.com/tokers/lua-resty-requests/tree/v0.7.3) | 6 |
| lua-resty-session 4.5.0-1 | [v4.5.0](https://github.com/bungle/lua-resty-session/tree/v4.5.0) | 13 |
| lua-resty-template 2.0-1 | [v2.0](https://github.com/bungle/lua-resty-template/tree/v2.0) | 4 |
| luacov 0.17.0-1 | [v0.17.0](https://github.com/lunarmodules/luacov/tree/v0.17.0) | 12 |
| luaposix 37.0-1 | [v37.0](https://github.com/luaposix/luaposix/tree/v37.0) | 7 |
| luarocks 3.13.0-1 | [v3.13.0](https://github.com/luarocks/luarocks/tree/v3.13.0) | 100 |
| luasec 1.3.2-1 | [v1.3.2](https://github.com/brunoos/luasec/tree/v1.3.2) | 1 |
| luasnip 2.5.0-1 | [v2.5.0](https://github.com/L3MON4D3/LuaSnip/tree/v2.5.0) | 82 |
| luatest 0.4-1 | [v0.4](https://github.com/mblayman/luatest/tree/v0.4) | 6 |
| luatz 0.4-1 | [v0.4](https://github.com/daurnimator/luatz/tree/v0.4) | 8 |
| lustache 1.3.1-0 | [v1.3.1-0](https://github.com/Olivine-Labs/lustache/tree/v1.3.1-0) | 4 |
| mason-lspconfig.nvim 2.3.0-1 | [v2.3.0](https://github.com/williamboman/mason-lspconfig.nvim/tree/v2.3.0) | 34 |
| mason.nvim 2.3.1-1 | [v2.3.1](https://github.com/williamboman/mason.nvim/tree/v2.3.1) | 122 |
| mini.nvim 0.18.0-1 | [v0.18.0](https://github.com/nvim-mini/mini.nvim/tree/v0.18.0) | 53 |
| neo-tree.nvim 3.42.0-1 | [3.42.0](https://github.com/nvim-neo-tree/neo-tree.nvim/tree/3.42.0) | 84 |
| neogit 3.0.0-1 | [v3.0.0](https://github.com/NeogitOrg/neogit/tree/v3.0.0) | 136 |
| neotest 5.20.0-1 | [1c529a1ef9c82e8131e872368415cecc2bb86ea2](https://github.com/nvim-neotest/neotest/tree/1c529a1ef9c82e8131e872368415cecc2bb86ea2) | 54 |
| nightfox.nvim 3.10.0-1 | [v3.10.0](https://github.com/EdenEast/nightfox.nvim/tree/v3.10.0) | 96 |
| noice.nvim 4.10.0-1 | [v4.10.0](https://github.com/folke/noice.nvim/tree/v4.10.0) | 63 |
| nui.nvim 0.4.0-1 | [0.4.0](https://github.com/MunifTanjim/nui.nvim/tree/0.4.0) | 20 |
| nvim-autopairs 0.10.0-1 | [0.10.0](https://github.com/windwp/nvim-autopairs/tree/0.10.0) | 17 |
| nvim-cmp 0.0.2-1 | [v0.0.2](https://github.com/hrsh7th/nvim-cmp/tree/v0.0.2) | 57 |
| nvim-dap-ui 4.0.0-1 | [v4.0.0](https://github.com/rcarriga/nvim-dap-ui/tree/v4.0.0) | 33 |
| nvim-lightbulb 1.0.0-1 | [v1.0.0](https://github.com/kosayoda/nvim-lightbulb/tree/v1.0.0) | 2 |
| nvim-lspconfig 2.12.0-1 | [v2.12.0](https://github.com/neovim/nvim-lspconfig/tree/v2.12.0) | 858 |
| nvim-nio 1.10.1-1 | [21f5324bfac14e22ba26553caf69ec76ae8a7662](https://github.com/nvim-neotest/nvim-nio/tree/21f5324bfac14e22ba26553caf69ec76ae8a7662) | 13 |
| nvim-notify 3.15.0-1 | [v3.15.0](https://github.com/rcarriga/nvim-notify/tree/v3.15.0) | 32 |
| nvim-surround 4.0.5-1 | [v4.0.5](https://github.com/kylechui/nvim-surround/tree/v4.0.5) | 13 |
| nvim-treesitter-context 1.0.0-1 | [v1.0.0](https://github.com/nvim-treesitter/nvim-treesitter-context/tree/v1.0.0) | 8 |
| nvim-ufo 1.5.0-1 | [v1.5.0](https://github.com/kevinhwang91/nvim-ufo/tree/v1.5.0) | 39 |
| nvim-web-devicons 0.100-1 | [v0.100](https://github.com/nvim-tree/nvim-web-devicons/tree/v0.100) | 4 |
| nvim-window-picker 2.4.0-1 | [v2.4.0](https://github.com/s1n7ax/nvim-window-picker/tree/v2.4.0) | 13 |
| obsidian.nvim 3.16.7-1 | [v3.16.7](https://github.com/obsidian-nvim/obsidian.nvim/tree/v3.16.7) | 149 |
| oil.nvim 2.16.0-1 | [v2.16.0](https://github.com/stevearc/oil.nvim/tree/v2.16.0) | 40 |
| onedark.nvim 1.0.3-1 | [v1.0.3](https://github.com/navarasu/onedark.nvim/tree/v1.0.3) | 9 |
| orgmode 0.7.5-1 | [0.7.5](https://github.com/nvim-orgmode/orgmode/tree/0.7.5) | 127 |
| overseer.nvim 2.1.0-1 | [v2.1.0](https://github.com/stevearc/overseer.nvim/tree/v2.1.0) | 90 |
| persistence.nvim 3.1.0-1 | [v3.1.0](https://github.com/folke/persistence.nvim/tree/v3.1.0) | 2 |
| pgmoon 1.18.0-1 | [v1.18.0](https://github.com/leafo/pgmoon/tree/v1.18.0) | 10 |
| plenary.nvim 0.1.4-1 | [v0.1.4](https://github.com/nvim-lua/plenary.nvim/tree/v0.1.4) | 58 |
| render-markdown.nvim 8.15.0-1 | [d0eec75532054052517b493f70d9e804fb40a35c](https://github.com/MeanderingProgrammer/render-markdown.nvim/tree/d0eec75532054052517b493f70d9e804fb40a35c) | 78 |
| rose-pine 3.0.2-1 | [v3.0.2](https://github.com/rose-pine/neovim/tree/v3.0.2) | 15 |
| snacks.nvim 2.31.0-1 | [v2.31.0](https://github.com/folke/snacks.nvim/tree/v2.31.0) | 127 |
| telescope.nvim 0.2.2-1 | [v0.2.2](https://github.com/nvim-telescope/telescope.nvim/tree/v0.2.2) | 74 |
| todo-comments.nvim 1.5.0-1 | [v1.5.0](https://github.com/folke/todo-comments.nvim/tree/v1.5.0) | 11 |
| tokyonight.nvim 4.14.1-1 | [v4.14.1](https://github.com/folke/tokyonight.nvim/tree/v4.14.1) | 142 |
| trouble.nvim 3.7.1-1 | [v3.7.1](https://github.com/folke/trouble.nvim/tree/v3.7.1) | 35 |
| vusted 2.5.3-1 | [v2.5.3](https://github.com/notomo/vusted/tree/v2.5.3) | 4 |
| which-key.nvim 3.17.0-1 | [v3.17.0](https://github.com/folke/which-key.nvim/tree/v3.17.0) | 27 |
| zen-mode.nvim 1.4.1-1 | [v1.4.1](https://github.com/folke/zen-mode.nvim/tree/v1.4.1) | 5 |

To extend the corpus, add the Lua 5.1 source with its upstream notice and record the release here.
Run `bun tests/corpus/run.ts luarocks` to check the bytecode and record any measured differences in the baseline.

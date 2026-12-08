module("page_options", package.seeall)
local existing = {}
for key in pairs(page_options) do existing[key] = true end

local pages = { PAGE = { HOME = 1, SETTINGS = 9 }, DISABLED = false }
local private = { MEMBER = 14 }
for key, value in pairs(pages.PAGE) do pages["PAGE_" .. key] = value end
for key, value in pairs(pages) do _G[key] = value end

function OpenPage(name)
  OnlyInCallback = private.MEMBER
  return PAGE[name], DISABLED
end
for key, value in pairs(page_options) do
  if not existing[key] then _G[key] = value end
end

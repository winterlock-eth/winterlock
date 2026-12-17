// The account menu over the screen (Max, 17 Dec: the dropdown "currently sits under the 'back icon -
// current page' bar. It should cover it", and "it doesn't look like it is 'over' something";
// design/components.css, 9 and 27): it hangs from the bar's row, over the head; Tab past the
// switcher closes it; the screen under the row dimmed while it is open (Q239: B of three looks).

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { openDb } from '../src/lib/db'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'

const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const css = read('../../design/components.css')
const tokens = read('../../design/tokens.css')
const src = read('../src/screens/switcher.tsx')

/** A rule of the design system's copy, its declarations. */
const rule = (selector: string) => {
  const at = css.indexOf(`\n${selector} {`)
  expect(at, selector).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}

describe('the menu covers the head', () => {
  it('hangs from the bar’s row, not from the bar: the row is its containing block, the menu right under it; the head never positioned over it', () => {
    expect(rule('.screen-bar__row')).toContain('position: relative;')
    expect(rule('.switcher__menu')).toMatch(/position: absolute;\s+inset-inline: 0;\s+top: 100%;\s+z-index: 3;/)
    expect(rule('.screen-head')).not.toMatch(/position|z-index/)
  })

  it('Tab past the switcher closes it, so focus never lands on what it covers; Escape closes it and puts focus back on the toggle', () => {
    expect(src).toMatch(/onFocusOut=\{\(e\) => \{[^}]*if \(open && to && !root\.current\?\.contains\(to\)\) setOpen\(false\)/)
    expect(src).toMatch(/if \(e\.key === 'Escape' && open\) \{\s+e\.preventDefault\(\)\s+setOpen\(false\)\s+toggle\.current\?\.focus\(\)/)
  })
})

describe('the screen dimmed under the open menu (Q239)', () => {
  it('B alone: no class for a look on the switcher and no setting; A’s and C’s rules and tokens gone, the scrim’s kept', () => {
    expect(src).toContain('class="switcher"')
    expect(src).not.toMatch(/menu:look|MENU_LOOK|switcher--/)
    expect(css).not.toMatch(/switcher--(raised|dim|sheet)|switcher-unfold/)
    for (const token of ['--stratum-night-raised', '--ink-muted-raised', '--rule-raised', '--shade-night']) {
      expect(tokens, token).not.toContain(token)
      expect(css, token).not.toContain(token)
    }
    expect(tokens).toContain('\n  --scrim-night: ')
    expect(rule('.switcher__scrim')).toContain('background: var(--scrim-night);')
  })

  it('the scrim from the row’s foot to the panel’s whenever the menu is open, before the menu so the menu stands over it; a tap on it closes the menu and puts focus on the toggle', () => {
    expect(rule('.switcher__scrim')).toMatch(/position: absolute;\s+inset-inline: 0;\s+top: 100%;\s+z-index: 3;\s+height: calc\(100dvh - 100%\);/)
    const scrim = src.indexOf('class="switcher__scrim"')
    expect(scrim).toBeGreaterThan(-1)
    expect(src.slice(src.lastIndexOf('{open && (', scrim), scrim)).toMatch(/^\{open && \(\s+<div\s+$/)
    expect(scrim).toBeLessThan(src.indexOf('data-testid="safe-menu"'))
    expect(src.slice(scrim, src.indexOf('/>', scrim))).toMatch(/onClick=\{\(\) => \{\s+setOpen\(false\)\s+toggle\.current\?\.focus\(\)/)
  })

  it('the play states: the menu open on the team Safe’s Activity and on its Home; the looks’ states gone', async () => {
    const want: [string, string][] = [
      ['menu-open', `/safe/${CHAIN}/${SAFE}/activity`],
      ['menu-open-home', '/'],
    ]
    for (const [id, route] of want) {
      const state = STATES.find((s) => s.id === id)!
      expect(state, id).toBeDefined()
      expect(state.route, id).toBe(route)
      expect(state.then, id).toBeTypeOf('function')
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await state.seed!(db, w)
    }
    for (const id of ['menu-open-now', 'menu-open-a', 'menu-open-b', 'menu-open-c', 'menu-open-home-a', 'menu-open-home-b', 'menu-open-home-c']) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
  })
})

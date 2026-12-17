// The account menu over the screen (Max, 17 Dec: the dropdown "currently sits under the 'back icon -
// current page' bar. It should cover it", and "it doesn't look like it is 'over' something";
// design/components.css, 9 and 27): it hangs from the bar's row, over the head; Tab past the
// switcher closes it; three looks for Max to choose, behind the play page's setting menu:look.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { openDb, setting } from '../src/lib/db'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'
import { MENU_LOOKS, MENU_LOOK_KEY } from '../src/screens/switcher'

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

describe('three looks over the screen, set by the play page alone (menu:look)', () => {
  it('A raised, B the screen dimmed, C one sheet with the row: each a class on the switcher, its rules in the design copy and its tokens in tokens.css', () => {
    expect(MENU_LOOKS).toEqual(['a', 'b', 'c'])
    expect(src).toContain("{ a: 'switcher--raised', b: 'switcher--dim', c: 'switcher--sheet' }")
    const raised = rule('.switcher--raised > .switcher__menu')
    expect(raised).toContain('--surface: var(--stratum-night-raised);')
    expect(raised).toContain('--text-muted: var(--ink-muted-raised);')
    expect(raised).toContain('box-shadow: 0 var(--space-2) 0 var(--shade-night);')
    expect(rule('.switcher__scrim')).toContain('background: var(--scrim-night);')
    const sheet = rule('.switcher--sheet > .switcher__menu')
    expect(sheet).toContain('--surface: var(--stratum-night-raised);')
    expect(sheet).toContain('animation: switcher-unfold var(--duration) var(--ease);')
    expect(css).toMatch(/@media \(prefers-reduced-motion: reduce\) \{\s+\.switcher--sheet > \.switcher__menu \{\s+animation: none;/)
    for (const token of ['--stratum-night-raised', '--ink-muted-raised', '--rule-raised', '--shade-night', '--scrim-night']) expect(tokens, token).toContain(`\n  ${token}: `)
  })

  it('B’s scrim from the row’s foot to the panel’s, before the menu so the menu stands over it; a tap on it closes the menu and puts focus on the toggle', () => {
    expect(rule('.switcher__scrim')).toMatch(/position: absolute;\s+inset-inline: 0;\s+top: 100%;\s+z-index: 3;\s+height: calc\(100dvh - 100%\);/)
    const scrim = src.indexOf('class="switcher__scrim"')
    expect(scrim).toBeGreaterThan(-1)
    expect(scrim).toBeLessThan(src.indexOf('data-testid="safe-menu"'))
    expect(src.slice(scrim, src.indexOf('/>', scrim))).toMatch(/onClick=\{\(\) => \{\s+setOpen\(false\)\s+toggle\.current\?\.focus\(\)/)
  })

  it('the play states: the menu open on Activity as it is, then A, B and C; A, B and C on Home; each seeds its look, today’s none', async () => {
    const want: [string, string, string | undefined][] = [
      ['menu-open-now', `/safe/${CHAIN}/${SAFE}/activity`, undefined],
      ['menu-open-a', `/safe/${CHAIN}/${SAFE}/activity`, 'a'],
      ['menu-open-b', `/safe/${CHAIN}/${SAFE}/activity`, 'b'],
      ['menu-open-c', `/safe/${CHAIN}/${SAFE}/activity`, 'c'],
      ['menu-open-home-a', '/', 'a'],
      ['menu-open-home-b', '/', 'b'],
      ['menu-open-home-c', '/', 'c'],
    ]
    for (const [id, route, look] of want) {
      const state = STATES.find((s) => s.id === id)!
      expect(state, id).toBeDefined()
      expect(state.route, id).toBe(route)
      expect(state.then, id).toBeTypeOf('function')
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await state.seed!(db, w)
      expect(await setting(db, MENU_LOOK_KEY), id).toBe(look)
    }
  })
})

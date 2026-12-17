// The account menu over the screen (Max, 17 Dec: the dropdown "currently sits under the 'back icon -
// current page' bar. It should cover it", and "it doesn't look like it is 'over' something";
// design/components.css, 9 and 27): it hangs from the bar's row, over the head; Tab past the
// switcher closes it; the screen under the row dimmed while it is open (Q239: B of three looks).
// Then the switcher on a screen in a page (test/mini-dom.ts): the menu opens from its toggle, which
// names it; what it covers is inert while it is open; Escape, Tab past it and a tap on the dimmed
// screen each close it, and Escape and the tap put focus back on the toggle.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { chooseSafe } from '../src/lib/current'
import { addSafe } from '../src/lib/safe-list'
import { STATES } from '../src/play/states'
import { CHAIN, OWNER, SAFE, network, standIns } from '../src/play/world'
import { SafeSwitch } from '../src/screens/switcher'
import { HeaderExtra, Screen } from '../src/ui'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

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

describe('the open menu on a screen, in a page', () => {
  let doc: MiniDocument
  let root: MiniElement
  beforeEach(async () => {
    doc = new MiniDocument()
    const page = new MiniNode(null)
    vi.stubGlobal('document', doc)
    vi.stubGlobal('location', { hash: `#/safe/${CHAIN}/${SAFE}/activity` })
    vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
    vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
    // no network: whether the wallet is created stays unread
    vi.stubGlobal('fetch', async () => {
      throw new Error('offline')
    })
    const db = await openDb(new IDBFactory())
    await addSafe(db, CHAIN, SAFE)
    await chooseSafe(db, CHAIN, SAFE)
    const app: AppState = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} }
    root = doc.body.appendChild(doc.createElement('div'))
    // the team Safe's Activity: the switcher in the bar's row, the back control and the title in the
    // head under it, a button in the body
    const screen = h(Screen, { title: 'Activity', back: `/safe/${CHAIN}/${SAFE}`, children: h('button', { type: 'button', 'data-testid': 'under' }, 'Under') })
    await act(() => render(h(AppContext.Provider, { value: app }, h(HeaderExtra.Provider, { value: h(SafeSwitch, null) }, screen)), root as never))
    // the switcher once it has read the Safes
    for (let i = 0; i < 100 && !q('safe-switch'); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    vi.unstubAllGlobals()
  })

  const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
  const toggle = () => q('safe-switch')!
  const menu = () => q('safe-menu')
  const head = () => q('screen-head')!
  const body = () => doc.querySelector('main')!.children.find((c) => c.classList.contains('body'))!
  const barMenu = () => q('bar-menu-button')!
  /** Opens the menu from its toggle, focused as a click focuses it, and puts focus on its last row. */
  async function open() {
    toggle().focus()
    await act(() => toggle().click())
    expect(menu(), 'open').not.toBeNull()
    q('menu-add-safe')!.focus()
    expect(doc.activeElement).toBe(q('menu-add-safe'))
  }
  const closed = () => {
    expect(menu()).toBeNull()
    expect(toggle().getAttribute('aria-expanded')).toBe('false')
    expect([head().inert, body().inert]).toEqual([false, false])
  }

  it('opens from the toggle, which names the menu; what it covers, the head and the body, is inert while it is open', async () => {
    expect(toggle().getAttribute('aria-expanded')).toBe('false')
    await open()
    expect(toggle().getAttribute('aria-expanded')).toBe('true')
    expect(toggle().getAttribute('aria-controls')).toBe(menu()!.getAttribute('id'))
    expect(menu()!.getAttribute('id')).toBeTruthy()
    expect([head().inert, body().inert]).toEqual([true, true])
    // the bar's row isn't covered: the bar's menu stays
    expect(barMenu().inert).toBe(false)
    expect(barMenu().closest('.screen-bar__row')!.inert).toBe(false)
    // nothing under it takes focus
    head().querySelector('a')!.focus()
    q('under')!.focus()
    expect(doc.activeElement).toBe(q('menu-add-safe'))
  })

  it('Escape closes it and puts focus back on the toggle', async () => {
    await open()
    await act(() => {
      doc.activeElement!.dispatchEvent(new DomEvent('keydown', { bubbles: true, key: 'Escape' }))
    })
    closed()
    expect(doc.activeElement).toBe(toggle())
  })

  it('Tab past the switcher closes it, focus on the next control the menu doesn’t cover, the bar’s menu', async () => {
    await open()
    // the address's copy, after the menu in the switcher: still open
    await act(() => {
      doc.tab()
    })
    expect(doc.activeElement).toBe(q('switcher-copy'))
    expect(menu()).not.toBeNull()
    // past the switcher
    await act(() => {
      doc.tab()
    })
    closed()
    expect(doc.activeElement).toBe(barMenu())
  })

  it('a tap on the dimmed screen closes it and puts focus back on the toggle', async () => {
    await open()
    await act(() => q('safe-menu-scrim')!.click())
    closed()
    expect(doc.activeElement).toBe(toggle())
  })
})

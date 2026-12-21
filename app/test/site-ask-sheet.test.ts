// A site's request in the flat wallet over the screen, as the account menu opens (Max, 19 Dec: "It
// should have the same dark background behaviour like the address picker from top"; Q330;
// design/components.css, 27 and 57): the menu's own rules draw the sheet and its scrim, from the
// screen bar's row; the request never stands in the bar's flow, so the bar keeps its height and
// sticks. Then a sheet on a screen in a page (test/mini-dom.ts): everything but it is inert, the
// row's own parts too; focus moves into it and back once it closes; Escape calls its Cancel, a tap
// on the scrim nothing. Then the request as each screen gets it (screens/flat-sites.tsx,
// useFlatSiteAsk): named by its title, Escape its Cancel, and an approval's error outlasting it
// under the bar's row.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { type VNode, h, render } from 'preact'
import { useEffect } from 'preact/hooks'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { GUARD_MS } from '../src/lib/click-guard'
import { chooseSafe } from '../src/lib/current'
import { openDb } from '../src/lib/db'
import type { FlatAsk } from '../src/lib/flat-dapps'
import { STILL_PENDING } from '../src/lib/flat-relay'
import { addSafe } from '../src/lib/safe-list'
import { soloSafe } from '../src/lib/solo'
import { CHAIN, OWNER, SAFE, WALLET as PLAY_WALLET } from '../src/play/world'
import { STATES } from '../src/play/states'
import { type FlatSiteState, useFlatSiteAsk } from '../src/screens/flat-sites'
import { SafeSwitch } from '../src/screens/switcher'
import { BarSheet, HeaderExtra, HeaderSheet, Screen } from '../src/ui'
import { WalletContext } from '../src/wallet-context'
import { DomEvent, MiniDocument, MiniElement, MiniNode } from './mini-dom'

const read = (path: string) => readFileSync(new URL(path, import.meta.url), 'utf8')
const css = read('../../design/components.css')

/** The design copy's rule for `selectors`, one a line, its declarations. */
const rule = (...selectors: string[]) => {
  const head = `\n${selectors.join(',\n')} {`
  const at = css.indexOf(head)
  expect(at, head).toBeGreaterThan(-1)
  return css.slice(at, css.indexOf('}', at))
}

describe('the menu’s sheet and scrim, a site’s request’s too (components.css, 27 and 57)', () => {
  it('one rule for the menu’s layer and the request’s sheet: from the row’s foot, as wide as the bar, over the screen, the room the menu has; its body scrolls as the menu’s rows do', () => {
    expect(rule('.bar-sheet', '.switcher__menu')).toMatch(/position: absolute;\s+inset-inline: 0;\s+top: 100%;\s+z-index: 3;[\s\S]*max-height: calc\(100dvh - var\(--screen-bar-h\) \* 2\);/)
    expect(rule('.bar-sheet__body', '.switcher__menu > :is(.list, .switcher__rows)')).toContain('overflow-y: auto;')
    expect(rule('.stratum--night .bar-sheet', '.stratum--night .switcher__menu')).toContain('border: var(--rule-w) solid var(--field-edge);')
    expect(rule('.stratum--night .bar-sheet::before', '.stratum--night .switcher__menu::before')).toContain('background-image: var(--grain);')
  })

  it('one scrim: the deeper night from the row’s foot to the panel’s; no motion, as the menu has none', () => {
    const scrim = rule('.bar-sheet__scrim', '.switcher__scrim')
    expect(scrim).toMatch(/top: 100%;\s+z-index: 3;\s+height: calc\(100dvh - 100%\);\s+background: var\(--scrim-night\);/)
    const sheet = css.slice(css.indexOf('\n   57. '), css.indexOf('\n   58. '))
    expect(sheet).not.toMatch(/animation|transition/)
    expect(rule('.bar-sheet', '.switcher__menu')).not.toMatch(/animation|transition/)
  })

  it('its body the screen’s side space in and --space-4 above and below; its first panel draws no rule, the sheet’s edge right above it (styles.css)', () => {
    expect(rule('.bar-sheet__body')).toContain('padding: var(--space-4) var(--screen-side);')
    expect(css).toMatch(/\n {2}\.bar-sheet__body \{\s+padding-inline: var\(--screen-side-wide\);/)
    const styles = read('../src/styles.css')
    expect(styles).toMatch(/\.bar-sheet__body > \.panel:first-child,[\s\S]*?\{\s+padding-top: 0;\s+border-top: 0;/)
  })

  it('a note in the sheet never unsticks the bar (9), as one in a dialog doesn’t', () => {
    expect(rule('.screen-bar--sticky:has(.note:not(dialog .note, .bar-sheet .note))')).toContain('position: relative;')
  })

  it('the play states: each flat request over the screen, one over Send', () => {
    for (const id of ['flat-site-connect', 'flat-site-connect-gets', 'flat-site-tx', 'flat-site-message', 'site-low-eth']) expect(STATES.find((s) => s.id === id)?.route, id).toBe('/')
    expect(STATES.find((s) => s.id === 'flat-site-connect-send')?.route).toBe(`/safe/${CHAIN}/${PLAY_WALLET}/send`)
  })
})

describe('a sheet over a screen, in a page', () => {
  let doc: MiniDocument
  let page: MiniNode
  let root: MiniElement
  let app: AppState
  beforeEach(async () => {
    doc = new MiniDocument()
    page = new MiniNode(null)
    vi.stubGlobal('document', doc)
    vi.stubGlobal('location', { hash: `#/safe/${CHAIN}/${SAFE}/activity` })
    vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
    vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
    vi.stubGlobal('fetch', async () => {
      throw new Error('offline')
    })
    const db = await openDb(new IDBFactory())
    await addSafe(db, CHAIN, SAFE)
    await chooseSafe(db, CHAIN, SAFE)
    app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} }
    root = doc.body.appendChild(doc.createElement('div'))
    await show(null)
    for (let i = 0; i < 100 && !q('safe-switch'); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    vi.unstubAllGlobals()
  })

  /** The team Safe's Activity, the switcher in the bar's row, the head under it, a button in the
   * body; `sheet` over it from the row. */
  const show = (sheet: VNode<any> | null) =>
    act(() => {
      const screen = h(Screen, { title: 'Activity', back: `/safe/${CHAIN}/${SAFE}`, children: h('button', { type: 'button', 'data-testid': 'under' }, 'Under') })
      render(h(AppContext.Provider, { value: app }, h(HeaderExtra.Provider, { value: h(SafeSwitch, null) }, h(HeaderSheet.Provider, { value: sheet }, screen))), root as never)
    })
  const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
  const row = () => doc.querySelector('.screen-bar__row')!
  const body = () => doc.querySelector('main')!.children.find((c) => c.classList.contains('body'))!
  const sheetOf = (onEscape: () => void, inside?: VNode<any>) => h(BarSheet, { label: 'A site asks to connect', onEscape, testid: 'sheet', children: inside ?? h('button', { type: 'button', 'data-testid': 'cancel', onClick: onEscape }, 'Cancel') })
  const escape = () => act(() => void page.dispatchEvent(new DomEvent('keydown', { key: 'Escape' })))

  it('hangs from the row after the bar’s menu, the scrim first; a dialog named by its title; the bar’s own parts as they were', async () => {
    await show(sheetOf(() => {}))
    const kids = row().children
    expect(kids.map((k) => k.getAttribute('data-testid') ?? k.getAttribute('class'))).toEqual(['switcher', 'menu-anchor', 'bar-sheet-scrim', 'sheet'])
    const sheet = q('sheet')!
    expect([sheet.getAttribute('class'), sheet.getAttribute('role'), sheet.getAttribute('aria-modal'), sheet.getAttribute('aria-label')]).toEqual(['bar-sheet', 'dialog', 'true', 'A site asks to connect'])
    expect(q('bar-sheet-scrim')!.getAttribute('aria-hidden')).toBe('true')
    expect(sheet.querySelector('.bar-sheet__body')!.querySelector('[data-testid="cancel"]')).not.toBeNull()
    // the bar: its row, then the head, the request in none of its flow
    expect(doc.querySelector('.screen-bar')!.children.map((k) => k.getAttribute('class'))).toEqual(['screen-bar__row', 'screen-head'])
  })

  it('everything but the sheet is inert while it is open, the switcher and the bar’s menu too; focus moves into it, and back where it was once it closes', async () => {
    q('under')!.focus()
    expect(doc.activeElement).toBe(q('under'))
    await show(sheetOf(() => {}))
    expect(doc.activeElement).toBe(q('sheet'))
    const covered = [doc.querySelector('.switcher')!, doc.querySelector('.menu-anchor')!, q('screen-head')!, body()]
    expect(covered.map((el) => el.inert)).toEqual([true, true, true, true])
    expect([q('sheet')!.inert, q('bar-sheet-scrim')!.inert, row().inert]).toEqual([false, false, false])
    // nothing under it takes focus
    q('under')!.focus()
    q('safe-switch')!.focus()
    expect(doc.activeElement).toBe(q('sheet'))
    await show(null)
    expect(covered.map((el) => el.inert)).toEqual([false, false, false, false])
    expect(doc.activeElement).toBe(q('under'))
  })

  it('focus stays where a part of the sheet put it as it opened (the connect steps’ title)', async () => {
    function Title() {
      useEffect(() => (doc.querySelector('[data-testid="title"]') as MiniElement).focus(), [])
      return h('p', { tabIndex: -1, 'data-testid': 'title' }, 'Choose a wallet')
    }
    await show(sheetOf(() => {}, h(Title, {})))
    expect(doc.activeElement).toBe(q('title'))
  })

  it('Escape is its Cancel; a tap on the scrim reaches nothing and closes nothing', async () => {
    let cancelled = 0
    await show(sheetOf(() => void cancelled++))
    await act(() => q('bar-sheet-scrim')!.click())
    expect(cancelled).toBe(0)
    expect(q('sheet')).not.toBeNull()
    await escape()
    expect(cancelled).toBe(1)
    // once it is gone, Escape is nobody's
    await show(null)
    await escape()
    expect(cancelled).toBe(1)
  })
})

describe('a site’s request as each screen of the flat wallet gets it (useFlatSiteAsk)', () => {
  const OWN = '0x1000000000000000000000000000000000000001' as const
  const WALLET = { owner: OWN, safe: soloSafe(OWN), nonce: 0n, balance: 10n ** 17n, registration: '0x' as const }
  let doc: MiniDocument
  let page: MiniNode
  let root: MiniElement
  let db: IDBDatabase
  beforeEach(async () => {
    doc = new MiniDocument()
    page = new MiniNode(null)
    vi.stubGlobal('document', doc)
    vi.stubGlobal('location', { hash: '#/' })
    vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
    vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
    vi.stubGlobal('getComputedStyle', () => ({ columnGap: '0', lineHeight: '20', position: 'static' }))
    vi.stubGlobal('fetch', async () => {
      throw new Error('offline')
    })
    Object.assign(doc, { getElementById: () => null })
    Object.assign(MiniElement.prototype, { scrollIntoView() {}, getBoundingClientRect: () => ({ width: 0, height: 0 }) })
    Object.defineProperty(MiniElement.prototype, 'dataset', {
      configurable: true,
      get(this: MiniElement) {
        return { testid: this.getAttribute('data-testid') ?? undefined }
      },
    })
    db = await openDb(new IDBFactory())
    root = doc.body.appendChild(doc.createElement('div'))
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    vi.unstubAllGlobals()
  })

  /** What a screen gets: under its bar's row, then over it. */
  function Shown(props: { sites: Pick<FlatSiteState, 'ask' | 'offline'>; wallet?: typeof WALLET }) {
    const { sheet, alerts } = useFlatSiteAsk(props.sites, props.wallet)
    return h('div', null, h('div', { 'data-testid': 'alerts' }, alerts), h('div', { 'data-testid': 'over' }, sheet))
  }
  const show = (sites: Pick<FlatSiteState, 'ask' | 'offline'>, wallet: typeof WALLET | null = WALLET) =>
    act(() => render(h(WalletContext.Provider, { value: { env: { db, core: {} as never } } }, h(Shown, { sites, wallet: wallet ?? undefined })), root as never))
  const q = (id: string) => root.querySelector(`[data-testid="${id}"]`)
  const ask = (o: Partial<FlatAsk>) => {
    const a = { id: 1, origin: 'https://app.example.org', chain: 31337, rejected: 0, approve: async () => {}, reject: () => void a.rejected++, ...o }
    return a
  }

  it('over the screen, named by its title; Escape its Cancel, Reject or Dismiss', async () => {
    const connect = ask({})
    await show({ ask: connect, offline: false })
    expect(q('flat-site-sheet')?.getAttribute('aria-label')).toBe('A site asks to connect')
    expect(q('flat-site')?.getAttribute('class')).toBe('panel')
    await act(() => void page.dispatchEvent(new DomEvent('keydown', { key: 'Escape' })))
    expect(connect.rejected).toBe(1)
    const refused = ask({ id: 2, refused: 'Your wallet needs more ETH to pay the fee for this transaction.' })
    await show({ ask: refused, offline: false })
    expect(q('flat-site-sheet')?.getAttribute('aria-label')).toBe('Winterlock refused a site’s request without asking you')
    await act(() => void page.dispatchEvent(new DomEvent('keydown', { key: 'Escape' })))
    expect(refused.rejected).toBe(1)
    expect(q('alerts')!.childNodes).toHaveLength(0)
  })

  it('an approval’s error outlasts its request, under the bar’s row; the panel that can’t reach the wallet says so there; nothing before the wallet is shown', async () => {
    const message = ask({ message: { method: 'personal_sign', hash: `0x${'11'.repeat(32)}`, body: 'Hello', permit: false }, approve: async () => { throw new Error('This wallet is locked.') } })
    await show({ ask: message, offline: false })
    await act(() => new Promise((r) => setTimeout(r, GUARD_MS + 50)))
    await act(() => (q('dapp-sign') as MiniElement).click())
    await act(() => new Promise((r) => setTimeout(r, 0)))
    await show({ ask: undefined, offline: false })
    expect(q('flat-site-sheet')).toBeNull()
    expect(q('alerts')!.querySelector('[data-testid="error"]')!.textContent).toBe('This wallet is locked.')
    await show({ ask: undefined, offline: true })
    expect(q('alerts')!.textContent).toBe('Could not connect the local wallet to this panel. Reopen it to try again.')
    await show({ ask: ask({}), offline: false }, null)
    expect([q('alerts')!.childNodes.length, q('over')!.childNodes.length]).toEqual([0, 0])
  })

  it('a failed request’s error never bleeds into the next request’s sheet or outlasts it', async () => {
    const failed = ask({
      id: 1,
      message: { method: 'personal_sign', hash: `0x${'11'.repeat(32)}`, body: 'First', permit: false },
      approve: async () => {
        throw new Error('The Safe nonce changed. Review the transaction again.')
      },
    })
    await show({ ask: failed, offline: false })
    await act(() => new Promise((r) => setTimeout(r, GUARD_MS + 50)))
    await act(() => (q('dapp-sign') as MiniElement).click())
    await act(() => new Promise((r) => setTimeout(r, 0)))
    // Request 1 closes: its error outlasts it under the bar's row.
    await show({ ask: undefined, offline: false })
    expect(q('alerts')!.textContent).toContain('The Safe nonce changed.')
    // Request 2 arrives: Request 1's error must not appear in Request 2's sheet or alerts.
    const next = ask({
      id: 2,
      message: { method: 'personal_sign', hash: `0x${'22'.repeat(32)}`, body: 'Second', permit: false },
    })
    await show({ ask: next, offline: false })
    expect(q('flat-site-sheet')?.querySelector('[data-testid="error"]')).toBeNull()
    expect(q('flat-site-sheet')?.textContent).not.toContain('The Safe nonce changed.')
    expect(q('alerts')!.textContent).not.toContain('The Safe nonce changed.')
    // Once Request 2 closes without its own error, Request 1's stale error does not return.
    await show({ ask: undefined, offline: false })
    expect(q('alerts')!.childNodes).toHaveLength(0)
  })

  const approveAndClose = async (error: string) => {
    const message = ask({ message: { method: 'personal_sign', hash: `0x${'11'.repeat(32)}`, body: 'Hello', permit: false }, approve: async () => { throw new Error(error) } })
    await show({ ask: message, offline: false })
    await act(() => new Promise((r) => setTimeout(r, GUARD_MS + 50)))
    await act(() => (q('dapp-sign') as MiniElement).click())
    await act(() => new Promise((r) => setTimeout(r, 0)))
    await show({ ask: undefined, offline: false })
  }

  it('a payment still pending after the wait pins nothing on the screens', async () => {
    await approveAndClose(STILL_PENDING)
    expect(q('alerts')!.childNodes).toHaveLength(0)
  })

  it('another pinned note can be dismissed', async () => {
    await approveAndClose('This wallet is locked.')
    expect(q('alerts')!.textContent).toContain('This wallet is locked.')
    await act(() => (q('alert-dismiss') as MiniElement).click())
    expect(q('alerts')!.childNodes).toHaveLength(0)
  })
})

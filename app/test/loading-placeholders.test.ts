// Loading placeholders (design/components.css, 59; Max's pick of 21 Dec, Option A and the zero-jump
// construct): while Home's or Activity's values are read, each slot holds its place with a
// placeholder inside the real component's element, the region busy and "Reading…" said once; once
// read, the content in the same elements and no placeholder left. The screens are rendered into a
// page (test/mini-dom.ts) over the play page's stand-ins (src/play/world.ts), their chain held back
// to keep them reading.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { type Address, parseEther, toFunctionSelector } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext } from '../src/app'
import { NETWORKS_STAND_IN } from '../src/lib/chain'
import { chainById } from '../src/lib/chains'
import { openDb } from '../src/lib/db'
import { ENS_RESOLVER, forgetNames } from '../src/lib/ens'
import { forgetKnown, knownKey, lastKnown } from '../src/lib/last-known'
import { STATES } from '../src/play/states'
import { ALL_SIGN_SAFE, CHAIN, DAVE, OWNER, SAFE, USDC, WAITING, WALLET, type World, network, standIns } from '../src/play/world'
import { ActivityScreen } from '../src/screens/activity'
import { type OwnWaiting, OwnWaitingContext, SafeScreen } from '../src/screens/safe-home'
import { SwitcherReading } from '../src/screens/switcher'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/', href: 'http://localhost/', origin: 'http://localhost' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.body.appendChild(doc.createElement('div'))
  forgetKnown()
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

/** Lets the screen's reads come back, and renders what they set. */
const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
const $ = (selector: string) => doc.querySelector(selector)
const $$ = (selector: string) => doc.querySelectorAll(selector)

/** The play page's Home state (the team Safe, its two transfers waiting), its stand-ins reached. */
async function seeded(): Promise<{ w: World; db: IDBDatabase }> {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === 'home')!.seed!(db, w)
  return { w, db }
}

/** The chain's answers held back until `open` is called. */
function holdChain(w: World) {
  let open!: () => void
  const gate = new Promise<void>((r) => (open = r))
  const undo = w.chain.intercept(() => gate.then(() => undefined))
  return () => {
    undo()
    open()
  }
}

/** Home of `safe` on the play page's chain, what waits outside its queue `own`. */
async function home(db: IDBDatabase, w: World, safe = SAFE, own: OwnWaiting[] = []) {
  const app = { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} }
  await act(() => render(h(AppContext.Provider, { value: app as never }, h(OwnWaitingContext.Provider, { value: async () => own }, h(SafeScreen, { key: safe, chain: CHAIN, safe }))), root as never))
}

/** Settles until `selector` shows, as the screen's reads come back. */
async function until(selector: string) {
  for (const end = Date.now() + 10_000; !$(selector) && Date.now() < end; ) await settle()
  expect($(selector), selector).not.toBeNull()
}

describe('Home while it is read', () => {
  it('every slot holds a placeholder inside its own element: the figure, its line, the band, the actions, the tokens', async () => {
    const { w, db } = await seeded()
    const open = holdChain(w)
    try {
      await home(db, w)
      for (let i = 0; i < 5; i++) await settle()
      const poster = $('section.poster')!
      expect(poster.getAttribute('aria-busy')).toBe('true')
      // a test network: the amount and its unit, no "$"; its line's words known from the first frame
      const figure = $('[data-testid="figure-reading"]')!
      expect(figure.getAttribute('class')).toBe('poster__figure poster__figure--loading')
      expect(figure.getAttribute('aria-hidden')).toBe('true')
      expect(figure.querySelectorAll('.placeholder').map((p) => p.getAttribute('class'))).toEqual(['placeholder', 'placeholder placeholder--muted poster__unit'])
      expect($('[data-testid="no-price"]')!.textContent).toBe('Test tokens have no price.')
      expect($('[data-testid="poster-status"]')!.getAttribute('role')).toBe('status')
      expect($('[data-testid="poster-status"]')!.textContent).toBe('Reading…')
      expect($('[data-testid="poster-status"]')!.getAttribute('class')).toBe('sr-only')
      // the band flat at its height, crossed by the light
      const band = $('[data-testid="horizon"]')!
      expect(band.getAttribute('class')).toBe('horizon stratum--bleed horizon--loading')
      expect(band.getAttribute('aria-hidden')).toBe('true')
      // the actions work while it is read
      for (const id of ['new-transfer', 'go-receive']) expect($(`[data-testid="${id}"]`)!.getAttribute('aria-disabled'), id).toBeNull()
      // three token rows, a token row's own markup, a placeholder in each slot, no link
      const rows = $$('[data-testid="tokens-reading"] li')
      expect(rows).toHaveLength(3)
      expect($('[data-testid="tokens-reading"]')!.getAttribute('aria-hidden')).toBe('true')
      const slot = (c: string) => rows[0].querySelector(`.${c} .placeholder`)?.getAttribute('class')
      expect(['token-row__art', 'list-row__title', 'list-row__meta', 'token-row__amount', 'token-row__value'].map(slot)).toEqual([
        'placeholder placeholder--disc',
        'placeholder',
        'placeholder placeholder--muted',
        'placeholder',
        'placeholder placeholder--muted',
      ])
      expect($('[data-testid="tokens-reading"] a')).toBeNull()
      expect($('[data-testid="token-row"]')).toBeNull()
      // nothing known to wait: no block until the queue says so
      expect($('[data-testid="pending-block"]')).toBeNull()
    } finally {
      open()
    }
  })

  it('what waits, where the screen knows it: the heading and Review in words, the count a placeholder chip', async () => {
    const { w, db } = await seeded()
    const open = holdChain(w)
    try {
      const own: OwnWaiting = { chain: CHAIN, safe: SAFE, nonce: 3n, d: { kind: 'eth', to: WAITING.to, value: parseEther('0.25') }, href: '#' }
      await home(db, w, SAFE, [own])
      for (let i = 0; i < 5; i++) await settle()
      const block = $('[data-testid="pending-block"]')!
      expect(block.querySelector('.pending-block__head')!.textContent).toBe('Pending transactions')
      expect(block.querySelector('.pending-block__review')!.textContent).toBe('Review')
      const chip = block.querySelector('[data-testid="pending-reading"]')!
      expect(chip.getAttribute('class')).toBe('state-mark state-mark--chip state-mark--placeholder')
      expect(chip.getAttribute('aria-hidden')).toBe('true')
      expect(chip.querySelectorAll('.placeholder').map((p) => p.getAttribute('class'))).toEqual(['placeholder placeholder--glyph state-mark__glyph', 'placeholder'])
      expect(block.querySelector('[data-testid="pending-count"]')).toBeNull()
    } finally {
      open()
    }
  })

  it('once read: the content in the same elements, no placeholder, nothing busy or disabled', async () => {
    const { w, db } = await seeded()
    await home(db, w)
    await until('[data-testid="balance-figure"]')
    await until('[data-testid="pending-count"]')
    await until('[data-testid="held-usdc"]')
    expect($$('.placeholder').map((p) => `${p.parentElement?.getAttribute('class')} ${p.parentElement?.getAttribute('data-testid')}`)).toEqual([])
    expect($('section.poster')!.getAttribute('aria-busy')).toBeNull()
    expect($('[data-testid="poster-status"]')).toBeNull()
    expect($('[data-testid="figure-reading"]')).toBeNull()
    expect($('[data-testid="horizon"]')!.getAttribute('class')).toBe('horizon stratum--bleed')
    for (const id of ['new-transfer', 'go-receive']) expect($(`[data-testid="${id}"]`)!.getAttribute('aria-disabled'), id).toBeNull()
    expect($('[data-testid="tokens-reading"]')).toBeNull()
    expect($$('[data-testid="token-row"]').length).toBeGreaterThan(0)
    expect($('[data-testid="pending-reading"]')).toBeNull()
  })
})

describe('Home on the way back (stale-while-revalidate)', () => {
  it('shows the last-known values at once, reads them again behind the refresh line, and marks only the figures that changed', async () => {
    const { w, db } = await seeded()
    await home(db, w)
    await until('[data-testid="pending-count"]')
    await until('[data-testid="held-usdc"]')
    const figure = () => $('[data-testid="balance-figure"]')!.textContent
    const before = figure()
    const usdc = $('[data-testid="held-usdc"]')!.textContent
    expect($$('[data-testid="mark-updated"]')).toEqual([])
    // away from Home (Send, Activity, a token, Settings), the Safe's ETH changing meanwhile
    await act(() => render(null, root as never))
    w.chain.setBalance(SAFE, parseEther('2'))
    const open = holdChain(w)
    try {
      await home(db, w)
      // its first frame: the values as last read, as content, never a placeholder or "Reading…"
      expect(figure()).toBe(before)
      expect($('[data-testid="held-usdc"]')!.textContent).toBe(usdc)
      expect($$('.placeholder')).toEqual([])
      expect($('[data-testid="poster-status"]')).toBeNull()
      expect($('section.poster')!.getAttribute('aria-busy')).toBeNull()
      expect($('[data-testid="pending-count"]')).not.toBeNull()
      for (const id of ['new-transfer', 'go-receive']) expect($(`[data-testid="${id}"]`)!.getAttribute('aria-disabled'), id).toBeNull()
      // the refresh line along the horizon's top edge, its first child
      const band = $('[data-testid="horizon"]')!
      const first = band.childNodes[0] as MiniElement
      expect(first.getAttribute('class')).toBe('refresh-line')
      expect(first.getAttribute('aria-hidden')).toBe('true')
      expect($$('[data-testid="mark-updated"]')).toEqual([])
    } finally {
      open()
    }
    for (const end = Date.now() + 10_000; $('[data-testid="refresh-line"]') && Date.now() < end; ) await settle()
    expect($('[data-testid="refresh-line"]')).toBeNull()
    expect(figure()).not.toBe(before)
    expect(figure()).toContain('2')
    // the balance and the ETH row's amount changed and are marked; USDC's didn't and isn't
    expect($('[data-testid="balance-figure"] [data-testid="mark-updated"]')).not.toBeNull()
    expect($('[data-testid="mark-updated"] [data-testid="held-eth"]')).not.toBeNull()
    expect($('[data-testid="mark-updated"] [data-testid="held-usdc"]')).toBeNull()
    expect($('[data-testid="held-usdc"]')!.textContent).toBe(usdc)
  })

  it('never shows another Safe’s, network’s or signer’s values: each its own entry, and a Safe not read yet starts with placeholders', async () => {
    const { w, db } = await seeded()
    await home(db, w)
    await until('[data-testid="held-usdc"]')
    await act(() => render(null, root as never))
    expect(lastKnown(knownKey('home', CHAIN, SAFE, OWNER))).toBeDefined()
    expect(lastKnown(knownKey('home', CHAIN, SAFE.toLowerCase(), OWNER.toLowerCase()))).toBeDefined()
    expect(lastKnown(knownKey('home', CHAIN, ALL_SIGN_SAFE, OWNER))).toBeUndefined()
    expect(lastKnown(knownKey('home', 42161, SAFE, OWNER))).toBeUndefined()
    expect(lastKnown(knownKey('home', CHAIN, SAFE, ALL_SIGN_SAFE))).toBeUndefined()
    const open = holdChain(w)
    try {
      await home(db, w, ALL_SIGN_SAFE)
      expect($('[data-testid="figure-reading"]')).not.toBeNull()
      expect($('[data-testid="balance-figure"]')).toBeNull()
      expect($('[data-testid="tokens-reading"]')).not.toBeNull()
      expect($('[data-testid="refresh-line"]')).toBeNull()
    } finally {
      open()
    }
  })
})

describe('Activity while it is read', () => {
  /** Every request to the stand-ins held back until `open` is called. */
  function holdAll() {
    let open!: () => void
    const gate = new Promise<void>((r) => (open = r))
    const fetch = globalThis.fetch
    vi.stubGlobal('fetch', (url: string, init?: RequestInit) => gate.then(() => fetch(url, init)))
    return open
  }
  /** Every request to `host` held back until `open` is called. */
  function holdHost(host: string) {
    let open!: () => void
    const gate = new Promise<void>((r) => (open = r))
    const fetch = globalThis.fetch
    vi.stubGlobal('fetch', (url: string, init?: RequestInit) => (String(url).startsWith(host) ? gate.then(() => fetch(url, init)) : fetch(url, init)))
    return open
  }
  /** The ENS names' reverse lookups held back until `open` is called; `of`, that address's alone. */
  function holdNames(w: World, of = '') {
    let open!: () => void
    const gate = new Promise<void>((r) => (open = r))
    const reverse = toFunctionSelector('reverse(bytes,uint256)')
    const undo = w.chain.intercept((method, p) => (method === 'eth_call' && String(p[0]?.to).toLowerCase() === ENS_RESOLVER[CHAIN].toLowerCase() && String(p[0]?.data).startsWith(reverse) && String(p[0]?.data).toLowerCase().includes(of.slice(2).toLowerCase()) ? gate.then(() => undefined) : undefined))
    return () => {
      undo()
      open()
    }
  }
  async function activity(db: IDBDatabase, w: World, safe: Address = SAFE, back = false) {
    const app = { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} }
    await act(() => render(h(AppContext.Provider, { value: app as never }, h(ActivityScreen, { key: String(back), chain: CHAIN, safe, back })), root as never))
  }

  it('first read: a day of rows not read yet in the list’s place, a placeholder in each slot, the list busy and “Reading your activity…” said once; then the rows in the same elements', async () => {
    const { w, db } = await seeded()
    w.service.receive(SAFE, { from: DAVE, value: parseEther('0.5'), hash: `0x${'d1'.repeat(32)}`, at: new Date().toISOString() })
    const open = holdAll()
    try {
      await activity(db, w)
      for (let i = 0; i < 5; i++) await settle()
      expect($('[data-testid="activity-list"]')!.getAttribute('aria-busy')).toBe('true')
      const day = $('[data-testid="activity-reading"]')!
      expect(day.getAttribute('class')).toBe('activity__day')
      expect(day.querySelector('.activity__date')!.getAttribute('aria-hidden')).toBe('true')
      expect(day.querySelector('.activity__date .placeholder')!.getAttribute('class')).toBe('placeholder placeholder--muted')
      expect(day.querySelector('.activity__rows')!.getAttribute('aria-hidden')).toBe('true')
      const rows = $$('[data-testid="row-reading"]')
      expect(rows).toHaveLength(4)
      expect(rows[0].getAttribute('class')).toBe('activity-row')
      expect(rows[0].tagName.toLowerCase()).toBe('span')
      const slot = (c: string) => rows[0].querySelector(`.${c} .placeholder`)?.getAttribute('class')
      expect(['activity-art', 'activity-row__kind', 'activity-row__title', 'activity-amount__figure', 'activity-row__pic', 'activity-row__who', 'activity-row__end'].map(slot)).toEqual([
        'placeholder placeholder--disc',
        'placeholder placeholder--glyph placeholder--muted activity-row__icon',
        'placeholder',
        'placeholder',
        'placeholder placeholder--pic placeholder--muted',
        'placeholder placeholder--muted',
        'placeholder placeholder--muted',
      ])
      const status = day.querySelector('[role="status"]')!
      expect([status.getAttribute('class'), status.textContent]).toEqual(['sr-only', 'Reading your activity…'])
      expect($('[data-testid="activity-reading"] a')).toBeNull()
    } finally {
      open()
    }
    await until('[data-testid="activity-name"]')
    expect($('[data-testid="activity-reading"]')).toBeNull()
    expect($$('.placeholder')).toEqual([])
    expect($('[data-testid="activity-list"]')!.getAttribute('aria-busy')).toBeNull()
  })

  /** The wallet's Activity on Ethereum, Arbitrum One and Base (activity-networks), its stand-ins reached. */
  async function networks() {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await STATES.find((s) => s.id === 'activity-networks')!.seed!(db, w)
    return { w, db }
  }
  const rows = () => $$('[data-testid="activity-row"]').length

  it('one network hanging: after a moment the others’ rows, by time, and a line that names the one still read; then its rows among them (#386)', async () => {
    const { w, db } = await networks()
    const open = holdHost(chainById(8453).service!)
    try {
      await activity(db, w, WALLET)
      for (let i = 0; i < 20; i++) await settle()
      // for a moment they wait for each other, so that no row moves
      expect($('[data-testid="activity-reading"]')).not.toBeNull()
      expect($('[data-testid="activity-still"]')).toBeNull()
      await until('[data-testid="activity-row"]')
      expect($('[data-testid="activity-still"]')!.textContent).toBe('Still reading Base…')
      expect($('[data-testid="activity-still"]')!.getAttribute('role')).toBe('status')
      expect($('[data-testid="activity-reading"]')).toBeNull()
      expect($('[data-testid="activity-list"]')!.getAttribute('aria-busy')).toBeNull()
      const some = rows()
      const times = () => $$('[data-testid="activity-row"] time').map((t) => t.getAttribute('datetime')!)
      expect(times()).toEqual([...times()].sort().reverse())
      open()
      for (const end = Date.now() + 10_000; $('[data-testid="activity-still"]') && Date.now() < end; ) await settle()
      expect($('[data-testid="activity-still"]')).toBeNull()
      expect(rows()).toBe(some + 2)
      expect(times()).toEqual([...times()].sort().reverse())
    } finally {
      open()
      NETWORKS_STAND_IN.length = 0
    }
  })

  it('a row opened while a network still hangs: back on the list, that network is asked again (#386)', async () => {
    const { w, db } = await networks()
    const open = holdHost(chainById(8453).service!)
    try {
      await activity(db, w, WALLET)
      await until('[data-testid="activity-row"]')
      const some = rows()
      await act(() => void $('[data-testid="activity-row"]')!.dispatchEvent(new DomEvent('click', { bubbles: true })))
      await act(() => render(null, root as never))
      open()
      await activity(db, w, WALLET, true)
      // at once what it had, then the rest
      expect(rows()).toBe(some)
      for (const end = Date.now() + 10_000; rows() === some && Date.now() < end; ) await settle()
      expect(rows()).toBe(some + 2)
      expect($('[data-testid="activity-still"]')).toBeNull()
    } finally {
      open()
      NETWORKS_STAND_IN.length = 0
    }
  })

  it('an ENS name still read: a muted block in who’s place on a row that shows the rest, the row busy; then the name', async () => {
    forgetNames()
    const { w, db } = await seeded()
    w.service.receive(SAFE, { from: DAVE, value: parseEther('0.5'), hash: `0x${'d2'.repeat(32)}`, at: new Date().toISOString() })
    const open = holdNames(w)
    try {
      await activity(db, w)
      await until(`[data-testid="activity-party"][data-address="${DAVE}"]`)
      const who = $(`[data-testid="activity-party"][data-address="${DAVE}"]`)!
      expect(who.getAttribute('data-reading')).toBe('true')
      expect(who.getAttribute('class')).toBe('activity-row__who')
      expect(who.querySelectorAll('.placeholder').map((p) => [p.getAttribute('class'), p.getAttribute('aria-hidden')])).toEqual([['placeholder placeholder--muted', 'true']])
      const row = who.closest('[data-testid="activity-row"]')!
      expect(row.getAttribute('aria-busy')).toBe('true')
      expect(row.querySelector('.activity-row__title')!.textContent).toBe('Received')
      expect(row.querySelector('time')).not.toBeNull()
    } finally {
      open()
    }
    await until('[data-testid="activity-name"]')
    expect($('[data-testid="activity-name"]')!.textContent).toBe('dave.eth')
    expect($('[data-reading="true"]')).toBeNull()
    expect($('[data-testid="activity-row"][aria-busy="true"]')).toBeNull()
  })

  it('one name’s lookup hanging: the other parties show as theirs come', async () => {
    forgetNames()
    const { w, db } = await seeded()
    const NOBODY = '0x00000000000000000000000000000000000f00d5'
    for (const [from, hash] of [[DAVE, 'd2'], [NOBODY, 'd3']] as const) w.service.receive(SAFE, { from, value: parseEther('0.5'), hash: `0x${hash.repeat(32)}`, at: new Date().toISOString() })
    const open = holdNames(w, DAVE)
    const reading = (a: string) => $$('[data-testid="activity-party"]').find((p) => p.getAttribute('data-address')?.toLowerCase() === a.toLowerCase())?.getAttribute('data-reading')
    try {
      await activity(db, w)
      await until(`[data-testid="activity-party"][data-address="${DAVE}"]`)
      for (const end = Date.now() + 3_000; reading(NOBODY) === 'true' && Date.now() < end; ) await settle()
      expect(reading(NOBODY)).not.toBe('true')
      expect(reading(DAVE)).toBe('true')
    } finally {
      open()
    }
  })
})

describe('the bar’s account while the list of Safes is read', () => {
  it('the switcher’s own elements at their height, the picture, the name and the address each a placeholder, hidden from a screen reader', async () => {
    await act(() => render(h(SwitcherReading, null), root as never))
    const at = $('[data-testid="switcher-reading"]')!
    expect([at.getAttribute('class'), at.getAttribute('aria-hidden')]).toEqual(['switcher', 'true'])
    expect(at.querySelector('.switcher__toggle')!.getAttribute('class')).toBe('switcher__toggle switcher__toggle--copy')
    const slot = (c: string) => at.querySelector(`.${c}`)?.getAttribute('class')
    expect(slot('switcher__picture')).toBe('placeholder placeholder--pic switcher__picture')
    expect(at.querySelector('.switcher__who .switcher__line .switcher__name .placeholder')!.getAttribute('class')).toBe('placeholder')
    expect(at.querySelector('.switcher__copy .placeholder')!.getAttribute('class')).toBe('placeholder placeholder--muted')
    expect(at.querySelectorAll('button, a')).toEqual([])
  })
})

describe('the play states (src/play/states.ts)', () => {
  it('a first read of Home (its balance at each size), a token and Activity, a name still read, and the ways back to Home, each on its screen', () => {
    const want: [string, string, boolean][] = [
      ['home-loading', '/', false],
      ['home-refresh', '/', true],
      ['home-refresh-marked', '/', true],
      ['home-figure-poster', '/', false],
      ['home-figure-long', '/', false],
      ['home-figure-longer', '/', false],
      ['home-back-settings', '/', true],
      ['token-loading', `/safe/${CHAIN}/${WALLET}/token/${USDC}/${CHAIN}`, false],
      ['activity-loading', `/safe/${CHAIN}/${SAFE}/activity`, false],
      ['activity-loading-names', `/safe/${CHAIN}/${SAFE}/activity`, false],
    ]
    for (const [id, route, then] of want) {
      const state = STATES.find((s) => s.id === id)
      expect(state, id).toBeDefined()
      expect([state!.route, !!state!.seed, !!state!.then], id).toEqual([route, true, then])
    }
  })

  it('home-loading: nothing answers from the app’s first read on, so Home’s placeholders stay, the “$” in its place as on mainnet', async () => {
    const fetch = globalThis.fetch
    try {
      const w = standIns()
      network(w)
      const db = await openDb(new IDBFactory())
      await STATES.find((s) => s.id === 'home-loading')!.seed!(db, w)
      await home(db, w)
      for (let i = 0; i < 20; i++) await settle()
      expect($('[data-testid="figure-reading"] .poster__sign')!.textContent).toBe('$')
      expect($('[data-testid="sub-reading"]')).not.toBeNull()
      expect($$('[data-testid="tokens-reading"] li')).toHaveLength(3)
      expect($('[data-testid="balance-figure"]')).toBeNull()
    } finally {
      globalThis.fetch = fetch
    }
  })
})

describe('the steady figure line (components.css, 30)', () => {
  it('on Home and a token’s head a long or longer figure keeps the poster size’s line, the difference above it', () => {
    const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
    const px = (name: string): number => {
      const v = tokens.match(new RegExp(`--${name}: ([^;]+);`))![1]
      return v === 'var(--text-h2-floor)' ? px('text-h2-floor') : v.endsWith('rem') ? Number.parseFloat(v) * 16 : Number.parseFloat(v)
    }
    const leading = Number(tokens.match(/--leading-display: ([\d.]+);/)![1])
    for (const size of ['long', 'longer']) {
      const rule = css.match(new RegExp(`\\.poster--steady > \\.poster__figure--${size} \\{\\s+padding-block-start: calc\\(\\(var\\(--text-poster\\) - var\\(--text-poster-${size}\\)\\) \\* var\\(--leading-display\\)\\);\\s+\\}`))
      expect(rule, size).not.toBeNull()
      // the line's height: the smaller size's own and the difference above it, the poster size's
      expect(px(`text-poster-${size}`) * leading + (px('text-poster') - px(`text-poster-${size}`)) * leading).toBeCloseTo(px('text-poster') * leading)
    }
    for (const f of ['safe-home.tsx', 'token.tsx', 'flat-home.tsx']) expect(readFileSync(new URL(`../src/screens/${f}`, import.meta.url), 'utf8'), f).toContain('class="poster poster--steady')
  })
})

describe('in the design copy (components.css, 59)', () => {
  it('with reduced motion no light on the blocks or the band, and the refresh line still, lit along its length', () => {
    const at = css.indexOf('\n   59. ')
    const section = css.slice(at, css.indexOf('\n   60. ', at))
    const reduced = section.slice(section.indexOf('@media (prefers-reduced-motion: reduce) {'))
    expect(reduced).toMatch(/\.placeholder::after,\s+\.horizon--loading \.horizon__sky::after \{\s+content: none;/)
    expect(reduced).toMatch(/\.refresh-line::after \{\s+width: 100%;\s+transform: none;\s+animation: none;/)
  })
})

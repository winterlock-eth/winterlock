// Home when a read fails or hangs (#379's review): the last-known values of a network that couldn't
// be read again say they are old, and when they were read; the actions work while Home is read; and
// each network's rows show as its own read comes. Rendered into a page (test/mini-dom.ts) over the
// play page's stand-ins (src/play/world.ts), their chains refusing or holding back what is asked.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext } from '../src/app'
import { REGULAR_FIVE_SAFE } from '../src/play/states-join'
import { NETWORKS_STAND_IN } from '../src/lib/chain'
import { MULTICALL3 } from '../src/lib/chains'
import { openDb } from '../src/lib/db'
import { forgetKnown } from '../src/lib/last-known'
import { STATES } from '../src/play/states'
import { CHAIN, OWNER, SAFE, WALLET, type World, network, standIns } from '../src/play/world'
import { ReadAgainContext, SafeScreen, TxPagesContext, readAt } from '../src/screens/safe-home'
import { DomEvent, MiniDocument, type MiniElement, MiniNode } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '#/', href: 'http://localhost/', origin: 'http://localhost' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  root = doc.createElement('div')
  doc.body.appendChild(root)
  forgetKnown()
})
afterEach(async () => {
  await leave()
  NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length)
  vi.unstubAllGlobals()
})

const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
const $ = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const $$ = (selector: string) => doc.querySelectorAll(selector)
const rows = () => $$('[data-testid="safe-balance"] .token-row__side .token-row__amount').filter((a) => !a.querySelector('.placeholder'))
const press = (id: string) => act(() => void $(id)!.dispatchEvent(new DomEvent('click', { bubbles: true })))
const leave = () => act(() => render(null, root as never))

/** The play state `id`'s world, its stand-ins reached. */
async function world(id: string): Promise<{ w: World; db: IDBDatabase }> {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed!(db, w)
  return { w, db }
}

async function home(db: IDBDatabase, w: World, safe = SAFE, again = 0) {
  const app = { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} }
  await act(() => render(h(AppContext.Provider, { value: app as never }, h(ReadAgainContext.Provider, { value: again }, h(SafeScreen, { key: safe, chain: CHAIN, safe }))), root as never))
}

/** Settles until `done` holds. */
async function until(what: string, done: () => boolean) {
  for (const end = Date.now() + 15_000; !done() && Date.now() < end; ) await settle()
  expect(done(), what).toBe(true)
}
const readAgain = () => until('the reads ended', () => !$('refresh-line'))

/** Every request `chain` gets refused, as by an endpoint that is down; returns the way back up. */
const down = (chain: World['chain']) => chain.intercept(() => Promise.reject(new Error('down')))

/** The requests to `chain` that `held` picks held back, until the way to let them go is called. */
function hold(chain: World['chain'], held: (method: string, params: any[]) => boolean = () => true) {
  let open!: () => void
  const gate = new Promise<void>((r) => (open = r))
  const undo = chain.intercept((m, p) => (held(m, p) ? gate.then(() => undefined) : undefined))
  return () => {
    undo()
    open()
  }
}

const TIME = '\\d{1,2}:\\d\\d( [AP]M)?'

describe('a Home left open', () => {
  it('reads its balances again as the wallet says a site’s request or a delivery ended (#324)', async () => {
    const { w, db } = await world('home')
    await home(db, w)
    await until('Home read', () => !!$('balance-figure'))
    await readAgain()
    const before = $('balance-figure')!.textContent
    w.chain.setBalance(SAFE, 2n * 10n ** 18n)
    await home(db, w, SAFE, 1)
    await until('the balance read again', () => $('balance-figure')!.textContent !== before)
    expect($('balance-figure')!.textContent).toMatch(/^2/)
  })

  it('reads the Safe again once its nonce moved, so a transaction that went through waits no more', async () => {
    vi.useFakeTimers({ toFake: ['setInterval', 'clearInterval'] })
    try {
      const { w, db } = await world('home')
      await home(db, w)
      await until('Home read', () => $('pending-count')?.textContent?.startsWith('2') === true)
      await readAgain()
      // nothing moved: nothing is read again
      await act(async () => void vi.advanceTimersByTime(20_000))
      for (let i = 0; i < 5; i++) await settle()
      expect($('refresh-line')).toBeNull()
      // the first of the two went through
      w.chain.safe(SAFE).nonce = 4
      await act(async () => void vi.advanceTimersByTime(20_000))
      await until('one waits', () => $('pending-count')?.textContent?.startsWith('1') === true)
    } finally {
      vi.useRealTimers()
    }
  })
})

describe('a refresh that fails, on the way back', () => {
  it('every read failing: the last figure says it isn’t up to date and when it was read, until Try again reads it', async () => {
    const { w, db } = await world('home')
    await home(db, w)
    await until('Home read', () => !!$('pending-count') && !!$('held-usdc') && !!$('balance-figure'))
    const before = $('balance-figure')!.textContent
    const usdc = $('held-usdc')!.textContent
    expect($('balance-old')).toBeNull()
    await leave()
    w.chain.setBalance(SAFE, 0n)
    const up = down(w.chain)
    await home(db, w)
    await readAgain()
    expect($('balance-figure')!.textContent).toBe(before)
    // in the place of the line under the figure, so nothing under it moves
    expect($('balance-old')!.textContent).toMatch(new RegExp(`^Not up to date: read at ${TIME}\\.$`))
    expect($('balance-old')!.getAttribute('class')).toBe('poster__sub')
    expect($('no-price')).toBeNull()
    expect($('home-away')!.textContent).toMatch(new RegExp(`Sepolia couldn’t be read\\. Its amounts are from ${TIME}\\.Try again$`))
    // the tokens stay as last read, never none; what waits says it is old too
    expect($('held-usdc')!.textContent).toBe(usdc)
    expect($('pending-old')!.textContent).toMatch(new RegExp(`^Not up to date: read at ${TIME}\\.$`))
    // away and back while it is still down: marked from the first frame
    await leave()
    await home(db, w)
    expect($('balance-old')).not.toBeNull()
    await readAgain()
    expect($('balance-old')).not.toBeNull()
    up()
    await press('activity-again')
    await until('the mark gone', () => !$('balance-old'))
    await readAgain()
    expect($('balance-figure')!.textContent).toMatch(/^0/)
    for (const id of ['balance-old', 'home-away', 'pending-old']) expect($(id), id).toBeNull()
  })

  it('only the queue failing: the balance is current and not marked, what waits is', async () => {
    const { w, db } = await world('home')
    await home(db, w)
    await until('Home read', () => !!$('pending-count') && !!$('held-usdc'))
    await leave()
    // the queue checks its Safe at the head (lib/flows.ts, queue), after Home has read the Safe
    const flows = await import('../src/lib/flows')
    const spy = vi.spyOn(flows, 'queue').mockRejectedValue(new Error('The queue’s own trouble.'))
    try {
      await home(db, w)
      await readAgain()
      expect($('balance-old')).toBeNull()
      expect($('home-away')).toBeNull()
      expect($('pending-count')).not.toBeNull()
      expect($('pending-old')).not.toBeNull()
    } finally {
      spy.mockRestore()
    }
  })

  it('one network failing: its last amounts stay in the total, whose line names it; the others are current', async () => {
    const { w, db } = await world('networks-home')
    await home(db, w, WALLET)
    await until('Home read', () => !!$('balance-change'))
    const usd = $('balance-figure')!.getAttribute('data-usd')
    const n = rows().length
    await leave()
    const up = down(w.base.chain)
    await home(db, w, WALLET)
    await readAgain()
    expect($('balance-figure')!.getAttribute('data-usd')).toBe(usd)
    expect(rows()).toHaveLength(n)
    expect($('balance-old')!.textContent).toMatch(new RegExp(`^Not up to date: Base read at ${TIME}\\.$`))
    expect($('home-away')!.textContent).toMatch(/Base couldn’t be read\. Its amounts are from/)
    expect($('home-away')!.textContent).not.toMatch(/Arbitrum|Ethereum/)
    up()
    await press('activity-again')
    await until('the mark gone', () => !$('balance-old'))
    expect($('balance-change')).not.toBeNull()
  })

  it('a time of today is the clock’s, an earlier day’s names the day', () => {
    const now = new Date(2026, 11, 21, 15, 0).getTime()
    expect(readAt(new Date(2026, 11, 21, 14, 5).getTime(), now)).toMatch(/^at .*[02]?2?4?.*05/)
    expect(readAt(new Date(2026, 11, 20, 14, 5).getTime(), now)).toMatch(/^on .*20.* at .*05/)
  })
})

describe('Activity’s round action', () => {
  /** Whether Home of the Safe on `chain` shows it, the wallet's own network `on` (null: no wallet, the play page). */
  async function shown(chain: number, on: number | null) {
    const { w, db } = await world('home')
    down(w.chain)
    const app = { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} }
    await act(() => render(h(AppContext.Provider, { value: app as never }, h(TxPagesContext.Provider, { value: on }, h(SafeScreen, { key: `${chain}`, chain, safe: SAFE }))), root as never))
    const got = !!$('activity-action')
    await leave()
    return got
  }

  it('in the wallet, on its own network, where Safe runs no service too, and only there; else where Safe’s service runs (#347)', async () => {
    const ARB_SEPOLIA = 421614
    expect(await shown(ARB_SEPOLIA, ARB_SEPOLIA)).toBe(true)
    expect(await shown(CHAIN, CHAIN)).toBe(true)
    // the wallet has no Activity there: its route would open Home
    expect(await shown(CHAIN, ARB_SEPOLIA)).toBe(false)
    expect(await shown(CHAIN, null)).toBe(true)
    expect(await shown(ARB_SEPOLIA, null)).toBe(false)
  })
})

describe('the waiting screen’s rows', () => {
  it('open a transaction’s screen where the wallet has one, on its own network; on another they are no links (#326)', async () => {
    const { w, db } = await world('home')
    const app = { env: { db, core: w.core }, safeAccount: { owner: OWNER }, reload: async () => {} }
    for (const [on, tag, row] of [[CHAIN, 'a', 'list-row list-row--link'], [null, 'a', 'list-row list-row--link'], [8453, 'div', 'list-row']] as const) {
      await act(() => render(h(AppContext.Provider, { value: app as never }, h(TxPagesContext.Provider, { value: on }, h(SafeScreen, { chain: CHAIN, safe: SAFE, view: 'waiting' }))), root as never))
      await until('the rows', () => !!$('queue-item'))
      for (const r of $$('[data-testid="queue-item"]')) {
        expect([r.tagName.toLowerCase(), r.getAttribute('class')], String(on)).toEqual([tag, row])
        if (tag === 'a') expect(r.getAttribute('href')).toMatch(new RegExp(`^#/safe/${CHAIN}/${SAFE}/tx/0x`))
        else expect(r.getAttribute('href')).toBeNull()
        expect(r.textContent).toContain('signatures')
      }
      await leave()
    }
  })
})

describe('a first read that fails (#385)', () => {
  it('one network that never answered: the line over the tokens says its amounts aren’t in the total, until Try again reads it', async () => {
    const { w, db } = await world('networks-home')
    const up = down(w.base.chain)
    await home(db, w, WALLET)
    await until('the total', () => !!$('balance-figure') && !!$('balance-change'))
    const part = Number($('balance-figure')!.getAttribute('data-usd'))
    expect(rows()).toHaveLength(6)
    expect($('home-away')!.textContent).toBe('Base couldn’t be read. Its amounts aren’t in the total.Try again')
    expect($('balance-old')).toBeNull()
    up()
    await press('activity-again')
    await until('Base’s rows', () => rows().length === 8)
    await until('the line gone', () => !$('home-away'))
    expect(Number($('balance-figure')!.getAttribute('data-usd'))).toBeGreaterThan(part)
  })

  it('two that never answered: one line names both', async () => {
    const { w, db } = await world('networks-home')
    down(w.base.chain)
    down(w.arb.chain)
    await home(db, w, WALLET)
    await until('the total', () => !!$('balance-figure') && !!$('balance-change'))
    expect($('home-away')!.textContent).toBe('Arbitrum One and Base couldn’t be read. Their amounts aren’t in the total.Try again')
  })

  it('Home’s own network’s tokens alone failing: its ETH shows, and the line says its tokens aren’t in the total', async () => {
    const { w, db } = await world('home')
    // the Safe's own state answers; the read of its ETH and tokens fails, and each alone after it
    let off = false
    w.chain.intercept((m, p) => ((off ||= m === 'eth_call' && /70a08231/.test(String(p[0]?.data))) && (m === 'eth_getBalance' || /70a08231|4d2301cc/.test(String(p[0]?.data))) ? Promise.reject(new Error('down')) : undefined))
    await home(db, w)
    await until('the line', () => !!$('home-away'))
    expect($('balance-figure')).not.toBeNull()
    expect($('home-away')!.textContent).toBe('Your tokens on Sepolia couldn’t be read. They aren’t in the total.Try again')
  })

  it('every read failing: why, and Try again, which reads Home', async () => {
    const { w, db } = await world('home')
    const up = down(w.chain)
    await home(db, w)
    await until('the error', () => !!$('home-away'))
    expect($('balance-figure')).toBeNull()
    expect($('figure-reading')).toBeNull()
    // once every read has ended, still one line and one way on
    for (let i = 0; i < 20; i++) await settle()
    expect($$('.activity__error, .error')).toHaveLength(1)
    up()
    await until('Try again ready', () => $('activity-again')!.getAttribute('aria-disabled') !== 'true')
    await press('activity-again')
    await until('Home read', () => !!$('balance-figure') && !!$('held-usdc'))
    expect($('home-away')).toBeNull()
  })
})

describe('a first read that hangs', () => {
  it('Send, Receive and Activity work from the first frame', async () => {
    const { w, db } = await world('home')
    const open = hold(w.chain)
    try {
      await home(db, w)
      for (let i = 0; i < 5; i++) await settle()
      expect($('figure-reading')).not.toBeNull()
      for (const id of ['new-transfer', 'go-receive', 'activity-action']) expect($(id)!.getAttribute('aria-disabled'), id).toBeNull()
      expect($('go-receive')!.getAttribute('href')).toBe(`#/safe/${CHAIN}/${SAFE}/receive`)
      await press('new-transfer')
      expect(location.hash).toBe(`/safe/${CHAIN}/${SAFE}/send`)
    } finally {
      open()
    }
  })

  it('one network hanging: the other networks’ rows show as they come, while the total waits for all', async () => {
    const { w, db } = await world('networks-home')
    const open = hold(w.base.chain)
    try {
      await home(db, w, WALLET)
      await until('the rows of Ethereum and Arbitrum One', () => rows().length === 6)
      expect($$('[data-testid="row-place"]')).toEqual([])
      expect($('balance-figure')).toBeNull()
      expect($('figure-reading')).not.toBeNull()
    } finally {
      open()
    }
    await until('the total', () => !!$('balance-figure'))
    expect(rows()).toHaveLength(8)
    // rows that came in aren't marked as changed
    expect($$('[data-testid="mark-updated"]')).toEqual([])
  })

  it('every token read hanging: the ETH row as soon as its own read is in, the places left held under it', async () => {
    const { w, db } = await world('networks-home')
    const tokens = (m: string, p: any[]) => m === 'eth_call' && String(p[0]?.to).toLowerCase() === MULTICALL3.toLowerCase() && /70a08231/.test(String(p[0]?.data))
    const opens = [hold(w.chain, tokens), hold(w.base.chain), hold(w.arb.chain)]
    try {
      await home(db, w, WALLET)
      await until('the ETH row', () => !!$('held-eth'))
      expect(rows()).toHaveLength(1)
      const places = $$('[data-testid="row-place"]')
      expect(places).toHaveLength(2)
      for (const p of places) expect(p.getAttribute('aria-hidden')).toBe('true')
    } finally {
      for (const o of opens) o()
    }
    await until('every row', () => rows().length === 8)
    expect($$('[data-testid="row-place"]')).toEqual([])
  })
})

describe('Send on a Safe (Q393)', () => {
  it('on one only watched opens “Ask your team to add you”, never Send, and once the signer is added it sends', async () => {
    const { w, db } = await world('watched-home')
    await home(db, w, REGULAR_FIVE_SAFE)
    await until('Home read', () => !!$('not-owner'))
    expect($('ask-team')).toBeNull()
    await press('new-transfer')
    expect([!!$('ask-team'), location.hash]).toEqual([true, '#/'])
    await press('ask-team-done')
    expect([$('ask-team'), location.hash]).toEqual([null, '#/'])
    // the signer added on the chain: open, the dialog closes as Home reads it
    await press('new-transfer')
    w.chain.safe(REGULAR_FIVE_SAFE).owners.push(OWNER)
    await home(db, w, REGULAR_FIVE_SAFE, 1)
    await until('read as a signer', () => !$('not-owner'))
    expect($('ask-team')).toBeNull()
    await press('new-transfer')
    expect(location.hash).toBe(`/safe/${CHAIN}/${REGULAR_FIVE_SAFE}/send`)
  })

  it('and before its signers are read, as they were last read here', async () => {
    const { w, db } = await world('watched-home')
    hold(w.chain)
    await home(db, w, REGULAR_FIVE_SAFE)
    for (let i = 0; i < 10; i++) await settle()
    expect($('not-owner')).toBeNull()
    await press('new-transfer')
    expect([!!$('ask-team'), location.hash]).toEqual([true, '#/'])
  })

  it('on one the member signs for goes to Send', async () => {
    const { w, db } = await world('home')
    await home(db, w)
    await until('Home read', () => !!$('balance-figure'))
    await press('new-transfer')
    expect([$('ask-team'), location.hash]).toEqual([null, `/safe/${CHAIN}/${SAFE}/send`])
  })
})

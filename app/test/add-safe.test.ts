// Add a Safe's screens in a page (screens/join.tsx; design/components.css, 55), over the play page's
// chain, relayer and service: the first screen, its search that failed never read as none found and
// its field; then the Safe's own screen, its signers as the person's records name them.

import { IDBFactory } from 'fake-indexeddb'
import { type ComponentChildren, h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { TEXTS as MENU, renameSafe } from '../src/lib/account-menu'
import { addressBook } from '../src/lib/recipients'
import { chooseSafe } from '../src/lib/current'
import { addSafe } from '../src/lib/safe-list'
import { SAFE_141 } from '../src/lib/solo'
import { JOIN_SAMPLE, REGULAR_ONE_SAFE, seed } from '../src/play/states-join'
import { CHAIN, NOT_LISTED, OWNER, PROPOSER, SAFE, TEAMMATE, type World, network, standIns } from '../src/play/world'
import { checkRoute } from '../src/screens/check'
import { JoinPage, type JoinPort, joinRoute } from '../src/screens/join'
import { SafeSwitch } from '../src/screens/switcher'
import { HeaderExtra, Screen } from '../src/ui'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

let doc: MiniDocument
let root: MiniElement
const place = { hash: '' }

beforeEach(() => {
  doc = new MiniDocument()
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', place)
  vi.stubGlobal('addEventListener', doc.addEventListener.bind(doc))
  vi.stubGlobal('removeEventListener', doc.removeEventListener.bind(doc))
  root = doc.body.appendChild(doc.createElement('div'))
})

afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
const words = (id: string) => q(id)?.textContent.replace(/\s+/g, ' ').trim()

async function until(done: () => unknown) {
  for (let i = 0; i < 300 && !done(); i++) await act(() => new Promise((r) => setTimeout(r, 10)))
  expect(done(), 'shown').toBeTruthy()
}

/** `screen` at `route` over the sample's records, and what `also` adds to them. */
async function mount(route: string, screen: ComponentChildren, also?: (db: IDBDatabase, w: World) => Promise<unknown>) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await seed(db, w)
  await also?.(db, w)
  place.hash = `#${route}`
  const app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} } as AppState
  await act(() => render(h(AppContext.Provider, { value: app }, screen), root as never))
  return { db, w }
}

/** Add a Safe's screen at `route`, with `port`. */
const open = (route: string, port: JoinPort = JOIN_SAMPLE, also?: Parameters<typeof mount>[2]) => mount(route, h(JoinPage, { p: route.split('/').filter(Boolean), owner: OWNER, port }), also)

describe('the Safes you sign for', () => {
  const finds = (find: NonNullable<JoinPort['find']>): JoinPort => ({ chain: JOIN_SAMPLE.chain, find })

  it('found: one line over them; none: the address field and the scan alone (Max, Q400); a search that failed: why, under the field, never as if there were none', async () => {
    await open('/join', finds(async () => JOIN_SAMPLE.found))
    await until(() => q('join-found'))
    expect(words('join-yours-lead')).toBe('Your wallet here is one of their signers.')
    expect(q('join-search')).toBeNull()
    await act(() => render(null, root as never))
    let answer = (_: NonNullable<JoinPort['found']>) => {}
    await open('/join', { ...finds(() => new Promise((r) => (answer = r))), scanned: SAFE })
    // while it looks: under the field, so the field doesn't move as the search ends with none
    expect(q('join-search')!.textContent).toContain('Looking for your Safes…')
    const main = () => q('join-find')!.textContent
    expect(main().indexOf('Enter Safe address')).toBeLessThan(main().indexOf('Safes you sign for'))
    await act(() => answer([]))
    await until(() => !q('join-search'))
    expect([q('join-yours'), q('error')]).toEqual([null, null])
    expect(main()).not.toMatch(/None yet|Safes you sign for|Start by watching/)
    expect([q('join-safe-input'), q('join-scan'), q('join-check')]).not.toContain(null)
    await act(() => render(null, root as never))
    // every Safe found is in the list already: the same
    await open('/join', finds(async () => JOIN_SAMPLE.found!.slice(0, 1)), (db) => addSafe(db, CHAIN, SAFE))
    await until(() => !q('join-search') && !q('join-yours'))
    await act(() => render(null, root as never))
    let asked = 0
    await open('/join', finds(async () => (asked++ ? JOIN_SAMPLE.found! : Promise.reject(new Error('The relayer didn’t answer.')))))
    await until(() => q('error'))
    expect(words('error')).toBe('The relayer didn’t answer.')
    expect(q('join-yours')).toBeNull()
    // “Try again” asks once more, and the error goes
    await act(() => q('join-search-again')!.click())
    await until(() => q('join-found'))
    expect([asked, q('error'), q('join-search-again')]).toEqual([2, null, null])
  })
})

describe('the field for a Safe’s address (#315)', () => {
  const field = () => q('join-safe-input')! as MiniElement & { value: string }
  const type = async (text: string) => {
    field().value = text
    await act(() => void field().dispatchEvent(new DomEvent('input', { bubbles: true })))
  }
  const check = () => act(() => void doc.querySelector('form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
  const state = () => {
    const label = field().parentNode as MiniElement
    return [label.getAttribute('class')!.split(' ').includes('field--missing'), words('join-safe-label'), field().getAttribute('aria-invalid') !== null, doc.activeElement === field()]
  }

  it('Check with nothing typed, or with what is no address, marks the field, says what it needs and puts focus in it; typing takes it away; an address goes on', async () => {
    await open('/join')
    expect(state()).toEqual([false, 'Enter Safe address', false, false])
    await check()
    expect(state()).toEqual([true, 'Enter Safe address', true, true])
    // a truncated address
    await type(SAFE.slice(0, 20))
    expect(state()).toEqual([false, 'Enter Safe address', false, true])
    await check()
    expect(state()).toEqual([true, 'Not an address: 0x and 40 hex digits', true, true])
    // said too, for whom focus was in the field already; no second line of the same under it
    expect(doc.querySelector('form [aria-live="polite"]')!.textContent).toBe('Not an address: 0x and 40 hex digits')
    expect(q('error')).toBeNull()
    // one letter's case changed
    const at = [...SAFE].findIndex((c, i) => i > 1 && /[a-f]/.test(c))
    await type(SAFE.slice(0, at) + SAFE[at].toUpperCase() + SAFE.slice(at + 1))
    await check()
    expect(state().slice(0, 2)).toEqual([true, 'Checksum doesn’t match: look for a typo'])
    expect(place.hash).toBe('#/join')
    await type(` sep:${SAFE} `)
    await check()
    expect(place.hash).toBe(joinRoute(CHAIN, SAFE))
  })
})

describe('the Safe’s signers and its read (#393)', () => {
  const row = (a: string) => doc.querySelectorAll('[data-testid="safe-check-signer"]').find((r) => r.getAttribute('data-address') === a)!
  const offer = (a: string) => row(a).querySelector('[data-testid="safe-check-book-hint"]')
  const short = (a: string) => `${a.slice(0, 8)}…${a.slice(-6)}`

  it('a contract named from its row keeps its “Contract” tag in the address book, a key has none; each offer and each name’s field says which signer it is for', async () => {
    const { db } = await open(joinRoute(CHAIN, NOT_LISTED.quorum))
    await until(() => q('safe-check-book-hint'))
    const rows = doc.querySelectorAll('[data-testid="safe-check-signer"]').map((r) => r.getAttribute('data-address')!)
    expect(rows).toContain(TEAMMATE)
    const names = rows.map((a) => offer(a)!.getAttribute('aria-label'))
    expect(names).toEqual(rows.map((a) => `Add to address book: ${short(a)}`))
    const key = rows.find((a) => row(a).getAttribute('data-state') !== 'protected')!
    for (const [a, name] of [
      [TEAMMATE, 'Carol'],
      [key, 'Dave'],
    ]) {
      await act(() => offer(a)!.click())
      const field = row(a).querySelector('[data-testid="to-book-name"]')! as MiniElement & { value: string }
      expect(field.getAttribute('aria-label')).toBe(`Name in your address book: ${short(a)}`)
      field.value = name
      await act(() => void field.dispatchEvent(new DomEvent('input', { bubbles: true })))
      await act(() => row(a).querySelector('[data-testid="to-book-save"]')!.click())
      await until(() => row(a).querySelector('[data-testid="safe-check-name"]'))
    }
    const book = await addressBook(db)
    expect(book.map((e) => [e.name, !!e.contract]).sort()).toEqual([
      ['Carol', true],
      ['Dave', false],
    ])
  })

  it('one of your own Safes among the signers goes by the name you gave it, and isn’t offered to the address book', async () => {
    await open(joinRoute(CHAIN, REGULAR_ONE_SAFE), JOIN_SAMPLE, async (db, w) => {
      await addSafe(db, CHAIN, SAFE)
      await renameSafe(db, CHAIN, SAFE, 'Treasury')
      w.chain.addSafe({ address: REGULAR_ONE_SAFE, owners: [SAFE, PROPOSER.address], threshold: 2 })
      w.chain.setStorage(REGULAR_ONE_SAFE, 0n, SAFE_141.singletonL2)
    })
    await until(() => q('safe-check-book-hint'))
    expect(row(SAFE).querySelector('[data-testid="safe-check-name"]')?.textContent).toBe('Treasury')
    expect(offer(SAFE)).toBeNull()
    expect(offer(PROPOSER.address)).not.toBeNull()
  })

  it('where the wallet’s own read of the Safe fails, “Check again” reads once more, and the way on is back', async () => {
    let reads = 0
    await open(joinRoute(CHAIN, SAFE), {
      chain: CHAIN,
      read: async () => {
        if (!reads++) throw new Error('Your RPC endpoint didn’t answer.')
        return { signer: true, kinds: JOIN_SAMPLE.kinds![SAFE.toLowerCase()] }
      },
    })
    await until(() => q('join-check-again'))
    expect([words('error'), words('join-check-again'), q('join-foot')]).toEqual(['Your RPC endpoint didn’t answer.', 'Check again', null])
    await act(() => q('join-check-again')!.click())
    await until(() => q('join-name'))
    expect([reads, q('join-check-again'), q('error'), words('join-use')]).toEqual([2, null, null, 'Add this Safe'])
  })
})

describe('the account menu’s rows (Max, 22 Dec)', () => {
  const copied: string[] = []
  const rows = () => doc.querySelectorAll('.switcher__menu [data-testid="safe-row-copy"]')

  const menu = async () => {
    const bar = h(HeaderExtra.Provider, { value: h(SafeSwitch, null) }, h(Screen, { title: 'Settings', children: null }))
    await mount('/settings', bar, async (db) => {
      await addSafe(db, CHAIN, SAFE)
      await chooseSafe(db, CHAIN, SAFE)
    })
    await until(() => q('safe-switch')?.getAttribute('data-safe'))
    await act(() => q('safe-switch')!.click())
    await until(() => rows().length === 2)
  }

  it('each address with its icon is a button of its own beside the row’s link, which copies the whole address and leaves the menu open; the link still opens the account', async () => {
    vi.stubGlobal('navigator', { ...navigator, clipboard: { writeText: async (t: string) => void copied.push(t) } })
    await menu()
    // the wallet's and the Safe's, neither inside a link or another button
    for (const b of rows()) {
      const li = b.parentNode!.parentNode as MiniElement
      expect(li.tagName).toBe('LI')
      expect(li.querySelector('a')!.querySelector('button')).toBeNull()
      expect(li.querySelector('a')!.getAttribute('data-testid')).toBe('safe-option')
      expect(b.getAttribute('aria-label')).toMatch(/^Copy address: 0x[0-9a-fA-F]{6}…[0-9a-fA-F]{6}$/)
    }
    await act(async () => rows()[1].click())
    expect(copied).toEqual([SAFE])
    expect([!!q('safe-menu'), place.hash]).toEqual([true, '#/settings'])
    expect(rows()[1].getAttribute('class')).toContain('is-done')
  })

  it('a Safe’s own menu has no copy, and its Exposure check opens the check of that address on its network', async () => {
    await menu()
    await act(() => q('safe-more')!.click())
    const items = q('safe-own-menu')!.querySelectorAll('[role="menuitem"]')
    expect(items.map((i) => i.textContent)).toEqual([MENU.rename, 'Exposure check', `${MENU.explorer} (opens in a new tab)`, MENU.hide])
    expect(q('safe-exposure')!.getAttribute('href')).toBe(`#${checkRoute(CHAIN, SAFE)}`)
  })
})

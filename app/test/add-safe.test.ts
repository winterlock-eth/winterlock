// Add a Safe's screens in a page (screens/join.tsx; design/components.css, 55), over the play page's
// chain, relayer and service: the first screen, its search that failed never read as "None yet" and
// its field; then the Safe's own screen, its signers as the person's records name them.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { AppContext, type AppState } from '../src/app'
import { openDb } from '../src/lib/db'
import { renameSafe } from '../src/lib/account-menu'
import { addressBook } from '../src/lib/recipients'
import { addSafe } from '../src/lib/safe-list'
import { SAFE_141 } from '../src/lib/solo'
import { JOIN_SAMPLE, REGULAR_ONE_SAFE, seed } from '../src/play/states-join'
import { CHAIN, NOT_LISTED, OWNER, PROPOSER, SAFE, TEAMMATE, type World, network, standIns } from '../src/play/world'
import { JoinPage, type JoinPort, joinRoute } from '../src/screens/join'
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

/** The screen at `route` over the sample's records, with `port`. */
async function open(route: string, port: JoinPort = JOIN_SAMPLE, also?: (db: IDBDatabase, w: World) => Promise<unknown>) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await seed(db, w)
  await also?.(db, w)
  place.hash = `#${route}`
  const app = { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} } as AppState
  await act(() => render(h(AppContext.Provider, { value: app }, h(JoinPage, { p: route.split('/').filter(Boolean), owner: OWNER, port })), root as never))
  return { db, w }
}

describe('the Safes you sign for', () => {
  const finds = (find: NonNullable<JoinPort['find']>): JoinPort => ({ chain: JOIN_SAMPLE.chain, find })

  it('found: one line over them; none: “None yet”; a search that failed: why, and never “None yet”', async () => {
    await open('/join', finds(async () => JOIN_SAMPLE.found))
    await until(() => q('join-found'))
    expect(words('join-yours-lead')).toBe('Your Winterlock signer is on these.')
    expect(q('join-none')).toBeNull()
    await act(() => render(null, root as never))
    await open('/join', finds(async () => []))
    await until(() => q('join-none'))
    expect(words('join-none')).toContain('None yet.')
    expect([q('join-yours-lead'), q('error')]).toEqual([null, null])
    await act(() => render(null, root as never))
    await open('/join', finds(async () => Promise.reject(new Error('The relayer didn’t answer.'))))
    await until(() => q('error'))
    expect(words('error')).toBe('The relayer didn’t answer.')
    expect([q('join-none'), q('join-yours-lead')]).toEqual([null, null])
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

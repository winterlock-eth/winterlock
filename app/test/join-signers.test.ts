// The signers on Adding a Safe's screen (screens/safe-check.tsx, CheckView and its address book;
// screens/join.tsx; design/components.css, 55; Max, 21 Dec, #372: "Already give the option here to
// name the signers. By an address book display and our add address flow when opened."): each signer
// the address book names shows the name before its short address; the member's own is "You" before
// its short address, its line "Your Winterlock signer" where the wallet labels it, a label never
// amber and never offered to the book; one nothing names offers Send's "Add to address book" under
// its line, which opens Send's naming step for its address, saves to the address book and names the
// row. The view's function components are called and the tree walked, as details-book.test.ts does,
// with each component's state kept between two walks, so a tap, a name typed and a save show in the
// next.

import { Fragment } from 'preact'
import { type Address, getAddress, keccak256, toBytes } from 'viem'
import { beforeEach, describe, expect, it, vi } from 'vitest'
import { type BookEntry, addressBook, putBookEntry, saveToBook } from '../src/lib/recipients'
import type { SafeSigners, Signer } from '../src/lib/safe-check'
import { BOOK_TEXTS } from '../src/screens/recipients'
import { CheckView, type SignerBook, TEXTS } from '../src/screens/safe-check'
import { freshDb } from './helpers'

/** Each function component's state, by its name and its place among the walk's components of that
 * name, kept from one walk to the next; effects don't run. */
const H = vi.hoisted(() => ({ slots: new Map<string, unknown[]>(), at: '', i: 0 }))
vi.mock('preact/hooks', async (orig) => {
  const slot = (init: () => unknown) => {
    const s = H.slots.get(H.at) ?? []
    H.slots.set(H.at, s)
    const k = H.i++
    if (!(k in s)) s[k] = init()
    return { s, k }
  }
  return {
    ...(await orig<typeof import('preact/hooks')>()),
    useState: (v: unknown) => {
      const { s, k } = slot(() => (typeof v === 'function' ? (v as () => unknown)() : v))
      return [s[k], (x: unknown) => (s[k] = typeof x === 'function' ? (x as (y: unknown) => unknown)(s[k]) : x)]
    },
    useRef: (v: unknown) => {
      const { s, k } = slot(() => ({ current: v }))
      return s[k]
    },
    useEffect: () => {},
    useLayoutEffect: () => {},
    useId: () => 'id',
    useContext: () => null,
  }
})

beforeEach(() => H.slots.clear())

interface El {
  tag: string
  props: Record<string, any>
  kids: (El | string)[]
}

/** One walk of the view: each function component called, its state kept under its name and place. */
function walk(n: any): (El | string)[] {
  const seen = new Map<string, number>()
  const expand = (x: any): (El | string)[] => {
    if (x == null || typeof x === 'boolean') return []
    if (Array.isArray(x)) return x.flatMap(expand)
    if (typeof x === 'string' || typeof x === 'number') return [String(x)]
    if (x.type === Fragment) return expand(x.props.children)
    if (typeof x.type === 'function') {
      const name = x.type.name || 'anonymous'
      const nth = seen.get(name) ?? 0
      seen.set(name, nth + 1)
      H.at = `${name}#${nth}`
      H.i = 0
      // a component keeps its own name in the tree, its props on it, for the checks below
      return [{ tag: name, props: x.props, kids: expand(x.type(x.props)) }]
    }
    return [{ tag: x.type, props: x.props, kids: expand(x.props.children) }]
  }
  return expand(n)
}

const els = (t: (El | string)[]): El[] => t.flatMap((k) => (typeof k === 'string' ? [] : [k, ...els(k.kids)]))
const text = (t: El | (El | string)[]): string => (Array.isArray(t) ? t : t.kids).map((k) => (typeof k === 'string' ? k : text(k))).join('')
const byId = (t: (El | string)[], id: string) => els(t).filter((e) => e.props['data-testid'] === id)
const one = (t: (El | string)[], id: string) => {
  const got = byId(t, id)
  if (got.length !== 1) throw new Error(`${got.length} × ${id}`)
  return got[0]
}

const addr = (s: string): Address => getAddress(`0x${keccak256(toBytes(`join signers test: ${s}`)).slice(26)}`)
const YOU = addr('your winterlock signer')
const KEY = addr('a key that has signed')
const OTHER = addr('a key with no signature seen')

/** The team Safe's check as read: 2 of 3, your Winterlock signer (a contract the check can't tell),
 * a key that has signed, a key with no signature seen. */
const RESULT: SafeSigners = {
  chain: 11155111,
  safe: addr('safe'),
  block: 1n,
  threshold: 2,
  signers: [
    { address: YOU, kind: 'contract', quantumSafe: null },
    { address: KEY, kind: 'key', quantumSafe: false, signed: { state: 'sent', transactions: 4 }, delegated: false, published: false },
    { address: OTHER, kind: 'key', quantumSafe: false, signed: { state: 'not-known' }, delegated: false, published: false },
  ] as Signer[],
  verdict: { kind: 'cannot-tell', reasons: ['unknown-owners'] },
  wayForward: null,
  serviceHistory: { state: 'read', complete: true },
  modules: 0,
}
const LABELS = { [YOU.toLowerCase()]: { kind: 'winterlock' as const }, [KEY.toLowerCase()]: { kind: 'key' as const }, [OTHER.toLowerCase()]: { kind: 'key' as const } }

/** The check as Adding a Safe shows it, the address book in `db` read once, as join.tsx's SafeScreen
 * reads it: its entries, then each one saved on the screen. */
async function screen(db: IDBDatabase) {
  const entries: BookEntry[] = await addressBook(db)
  const said = { words: '' }
  const book = (): SignerBook => ({
    name: (a) => entries.find((e) => e.address.toLowerCase() === a.toLowerCase())?.name || null,
    said: said.words,
    save: async (a, name, anyway) => {
      const got = await saveToBook(db, a, name, anyway)
      if ('entry' in got) {
        entries.push(got.entry)
        said.words = BOOK_TEXTS.added(got.entry.name)
      }
      return got
    },
  })
  const render = () => walk(CheckView({ result: RESULT, you: YOU, kinds: LABELS, book: book() }))
  return { render, entries }
}

const row = (t: (El | string)[], a: Address) => els(t).find((e) => e.props['data-testid'] === 'safe-check-signer' && e.props['data-address'] === a)!

describe('your own signer', () => {
  it('reads as yours: “You” before your short address, “Your Winterlock signer”, a label, its band never amber; no offer to the book', async () => {
    const { db } = await freshDb()
    const t = (await screen(db)).render()
    const you = row(t, YOU)
    expect(you.props['data-you']).toBe('')
    expect(you.props['data-state']).toBe('unknown')
    expect(text(one([you], 'safe-check-name'))).toBe('You')
    // the name, then the short address after it
    const who = els([you]).find((e) => e.props.class === 'safe-check__who')!
    expect(who.kids.flatMap((k) => (typeof k === 'string' ? [] : [k.tag === 'ShortAddr' ? `short:${k.props.value}` : k.props.class]))).toEqual(['safe-check__name', `short:${YOU}`])
    expect(text(you)).toContain(TEXTS.yourWinterlock.text)
    expect(byId([you], 'safe-check-book')).toEqual([])
    // the same label for another person's Winterlock signer, not said as theirs
    const theirs = walk(CheckView({ result: RESULT, you: KEY, kinds: LABELS }))
    expect(text(row(theirs, YOU))).toContain(TEXTS.winterlock.text)
    expect(text(row(theirs, YOU))).not.toContain(TEXTS.yourWinterlock.text)
  })

  it('stays “You” alone where the screen keeps no address book (the signers’ screen)', () => {
    const t = walk(CheckView({ result: RESULT, you: YOU, kinds: LABELS }))
    const who = els([row(t, YOU)]).find((e) => e.props.class === 'safe-check__who')!
    expect(text(who)).toBe('You')
    expect(byId(t, 'safe-check-book')).toEqual([])
    expect(byId(t, 'safe-check-book-said')).toEqual([])
  })
})

describe('a signer the address book names', () => {
  it('shows the name before its short address, and no offer', async () => {
    const { db } = await freshDb()
    await putBookEntry(db, KEY, 'Alice')
    const t = (await screen(db)).render()
    const key = row(t, KEY)
    expect(text(one([key], 'safe-check-name'))).toBe('Alice')
    expect(byId([key], 'safe-check-book')).toEqual([])
    // the one nothing names keeps its short address alone, and the offer
    expect(byId([row(t, OTHER)], 'safe-check-name')).toEqual([])
    expect(byId([row(t, OTHER)], 'safe-check-book-hint')).toHaveLength(1)
  })
})

describe('naming a signer from its row', () => {
  it('offers Send’s hint under the signer’s line: the book’s icon, then “Add to address book”', async () => {
    const { db } = await freshDb()
    const t = (await screen(db)).render()
    expect(byId(t, 'safe-check-book-hint').map((e) => els([e]).find((x) => x.tag === 'use')!.props.href.split('#')[1])).toEqual(['addr-book', 'addr-book'])
    const key = row(t, KEY)
    const order = key.kids.flatMap((k) => (typeof k === 'string' ? [] : [k.props.class?.startsWith('state-mark') ? 'line' : k.tag === 'BookOffer' ? 'book' : null])).filter(Boolean)
    expect(order).toEqual(['line', 'book'])
    const hint = one([key], 'safe-check-book-hint')
    expect([hint.tag, hint.props.class, text(hint)]).toEqual(['button', 'to-hint', BOOK_TEXTS.hint])
  })

  it('opens Send’s naming step for that signer’s address, in the hint’s place: an empty name, Save, the cross', async () => {
    const { db } = await freshDb()
    const s = await screen(db)
    one([row(s.render(), KEY)], 'safe-check-book-hint').props.onClick()
    const t = s.render()
    const key = row(t, KEY)
    expect(byId([key], 'safe-check-book-hint')).toEqual([])
    expect(one([key], 'safe-check-book').props['data-address']).toBe(KEY)
    expect(one([key], 'to-book-name').props.value).toBe('')
    expect(one([key], 'to-book-name').props['aria-label']).toBe(`${BOOK_TEXTS.name}: ${KEY.slice(0, 8)}…${KEY.slice(-6)}`)
    expect(one([key], 'to-book-save').props.disabled).toBe(true)
    expect(one([key], 'to-book-cancel').props['aria-label']).toBe(BOOK_TEXTS.cancel)
    // only that row's step opens
    expect(byId([row(t, OTHER)], 'safe-check-book-hint')).toHaveLength(1)
  })

  it('saves the name to the address book for that signer’s address; the row names it, the hint gone, said for a screen reader', async () => {
    const { db } = await freshDb()
    const s = await screen(db)
    one([row(s.render(), KEY)], 'safe-check-book-hint').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Alice' } })
    expect(one(s.render(), 'to-book-save').props.disabled).toBe(false)
    one(s.render(), 'to-book-save').props.onClick()
    await vi.waitFor(() => expect(byId(s.render(), 'to-book-name')).toEqual([]))
    expect((await addressBook(db)).map((e) => [e.address, e.name])).toEqual([[KEY, 'Alice']])
    const t = s.render()
    expect(text(one([row(t, KEY)], 'safe-check-name'))).toBe('Alice')
    expect(byId([row(t, KEY)], 'safe-check-book')).toEqual([])
    expect(text(one(t, 'safe-check-book-said'))).toBe(BOOK_TEXTS.added('Alice'))
  })

  it('the cross drops the name and adds nothing, the hint back', async () => {
    const { db } = await freshDb()
    const s = await screen(db)
    one([row(s.render(), KEY)], 'safe-check-book-hint').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Alice' } })
    one(s.render(), 'to-book-cancel').props.onClick()
    expect(byId([row(s.render(), KEY)], 'safe-check-book-hint')).toHaveLength(1)
    expect(await addressBook(db)).toEqual([])
  })

  it('a look-alike of an address already known: its warning and the hold, nothing saved until it is held', async () => {
    const { db } = await freshDb()
    // known: the key's first and last characters, the middle another's
    const alike = getAddress(`${KEY.slice(0, 8)}${'0'.repeat(28)}${KEY.slice(-6)}`)
    await putBookEntry(db, alike, 'Mallory')
    const s = await screen(db)
    one([row(s.render(), KEY)], 'safe-check-book-hint').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Alice' } })
    one(s.render(), 'to-book-save').props.onClick()
    await vi.waitFor(() => expect(byId(s.render(), 'safe-check-book-alike')).toHaveLength(1))
    expect(byId(s.render(), 'to-book-save')).toEqual([])
    const hold = () => els(s.render()).find((e) => e.tag === 'HoldButton' && e.props.testid === 'safe-check-book-save-anyway')!
    expect(hold().props.label).toBe(BOOK_TEXTS.saveAnyway)
    expect((await addressBook(db)).map((e) => e.name)).toEqual(['Mallory'])
    hold().props.onDone()
    await vi.waitFor(async () => expect((await addressBook(db)).map((e) => e.name).sort()).toEqual(['Alice', 'Mallory']))
  })
})

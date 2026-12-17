// The address book from a transaction's details (screens/activity-detail.tsx; design/components.css,
// 50 and 52; Max, 17 Dec, Q172: "add an option to the transaction details, that when a name is not
// set or in the address book -> you have a button here as well to add it - same component as under
// send. maybe a small logo next to the icon? ... also allow contracts to be added?"): the offer, in
// its three looks, only for a party nothing names but its ENS name; Send's naming step over the
// address; saved, the name in the details and on Activity's rows; a contract tagged as one; the
// cross, Escape and a look-alike's warning adding nothing. The view's function components are called
// and the tree walked, as activity-detail.test.ts does, with each component's state kept between two
// walks, so a tap, a name typed and a save show in the next.

import { readFileSync } from 'node:fs'
import { type Address, type Hex, getAddress, keccak256, parseEther, toBytes } from 'viem'
import { beforeEach, describe, expect, it, vi } from 'vitest'
import { type ActivityEntry, type PartyName, partyName } from '../src/lib/activity'
import { putSetting } from '../src/lib/db'
import { type BookEntry, addressBook, putBookEntry, saveToBook } from '../src/lib/recipients'
import { STATES } from '../src/play/states'
import { BOOK_LOOKS, BOOK_LOOK_KEY, type BookLook, type DetailBook, DetailView, bookLook, namedWith, offersBook } from '../src/screens/activity-detail'
import { BOOK_TEXTS, BookTag } from '../src/screens/recipients'
import { Screen, ScreenFoot } from '../src/ui'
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

/** The function components of the last walk, by name, with their props. */
const called: { name: string; props: Record<string, any> }[] = []

/** One walk of the view: each function component called, its state kept under its name and place. */
function walk(n: any): (El | string)[] {
  const seen = new Map<string, number>()
  called.length = 0
  const expand = (x: any): (El | string)[] => {
    if (x == null || typeof x === 'boolean') return []
    if (Array.isArray(x)) return x.flatMap(expand)
    if (typeof x === 'string' || typeof x === 'number') return [String(x)]
    if (x.type === Screen || x.type === ScreenFoot) return [{ tag: 'screen', props: x.props, kids: expand(x.props.children) }]
    if (typeof x.type === 'function') {
      const name = x.type.name || 'anonymous'
      const nth = seen.get(name) ?? 0
      seen.set(name, nth + 1)
      called.push({ name, props: x.props })
      H.at = `${name}#${nth}`
      H.i = 0
      return expand(x.type(x.props))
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

const label = (s: string): Hex => keccak256(toBytes(`details book test: ${s}`))
const addr = (s: string): Address => getAddress(`0x${label(s).slice(26)}`)
const SAFE = addr('safe')
const DAVE = addr('dave')
const BOB = addr('bob')
const SITE = addr('a site’s contract')
const IN: ActivityEntry = {
  id: label('in'),
  kind: 'received',
  amount: { value: parseEther('1500'), decimals: 18, symbol: 'FROST', token: addr('frost') },
  party: DAVE,
  at: Date.UTC(2026, 11, 14, 11, 2),
  hash: label('in tx'),
  explorer: `https://etherscan.io/tx/${label('in tx')}`,
  ok: true,
}
const CALL: ActivityEntry = { ...IN, id: label('call'), kind: 'call', amount: null, party: SITE, ok: false, safeTx: { nonce: 2, hash: label('call'), signed: [], threshold: 2, refund: { token: null } } }

/** The details as ActivityDetail shows them, the address book in `db`: its entries saved on the
 * screen named first (namedWith), the names Activity gives (`names`), the offer in `look`. */
function screen(db: IDBDatabase, o: { entry?: ActivityEntry; look?: BookLook; names?: Record<string, PartyName> } = {}) {
  const saved: BookEntry[] = []
  const said = { words: '' }
  const base = (a: Address) => o.names?.[a] ?? null
  const book = (): DetailBook => ({
    look: o.look ?? 'a',
    said: said.words,
    save: async (party, name, anyway, contract) => {
      const got = await saveToBook(db, party, name, anyway, contract)
      if ('entry' in got) {
        saved.push(got.entry)
        said.words = BOOK_TEXTS.added(got.entry.name)
      }
      return got
    },
  })
  const render = () =>
    walk(
      DetailView({ entry: o.entry ?? IN, fee: null, safe: SAFE, on: 1, back: `/safe/1/${SAFE}/activity`, team: false, nameOf: namedWith(saved, base), usd: () => null, book: book() }),
    )
  return { render, saved }
}

const DAVE_ENS: Record<string, PartyName> = { [DAVE]: { name: 'dave.eth', from: 'ens' } }

/** Save tapped on the naming step of `s`, and its save done: the step gone, or a look-alike's
 * warning in its place. */
async function saved(s: { render: () => (El | string)[] }) {
  one(s.render(), 'to-book-save').props.onClick()
  await vi.waitFor(() => expect(byId(s.render(), 'to-book-name').length === 0 || byId(s.render(), 'activity-detail-book-alike').length > 0).toBe(true))
}

describe('the offer', () => {
  it('only for a party nothing names but its ENS name: none for one of your accounts, an entry of the address book, a signer, or without the book', async () => {
    expect([offersBook(null), offersBook({ name: 'dave.eth', from: 'ens' }), offersBook({ name: 'Bob', from: 'book' }), offersBook({ name: 'Treasury', from: 'account' })]).toEqual([true, true, false, false])
    const { db } = await freshDb()
    expect(byId(screen(db).render(), 'activity-detail-book')).toHaveLength(1)
    expect(byId(screen(db, { names: DAVE_ENS }).render(), 'activity-detail-book')).toHaveLength(1)
    expect(byId(screen(db, { names: { [DAVE]: { name: 'Dave', from: 'book' } } }).render(), 'activity-detail-book')).toEqual([])
    expect(byId(screen(db, { names: { [DAVE]: { name: 'Treasury', from: 'account' } } }).render(), 'activity-detail-book')).toEqual([])
    expect(byId(screen(db, { entry: { ...IN, kind: 'signers', change: 'add', amount: null } }).render(), 'activity-detail-book')).toEqual([])
    const without = walk(DetailView({ entry: IN, fee: null, safe: SAFE, on: 1, back: '/', team: false, nameOf: () => null, usd: () => null }))
    expect(byId(without, 'activity-detail-book')).toEqual([])
  })

  it('in three looks, each named "Add to address book": A under the address, B under its copy icon, C beside the picture', async () => {
    const { db } = await freshDb()
    const party = (look: BookLook) => one(screen(db, { look }).render(), 'activity-detail-party')
    const order = (p: El) => els(p.kids).flatMap((e) => (e.props['data-testid'] === 'activity-detail-book' ? ['book'] : e.props['data-testid'] === 'activity-detail-copy-address' ? ['copy'] : e.props.class === 'addr-pic' || String(e.props.class).startsWith('addr-pic ') ? ['picture'] : []))
    const a = party('a')
    const offer = (p: El) => one([p], 'activity-detail-book')
    expect([offer(a).props['data-look'], offer(a).props.class, text(offer(a))]).toEqual(['a', 'to-hint', BOOK_TEXTS.hint])
    expect(order(a)).toEqual(['picture', 'copy', 'book'])
    const b = party('b')
    expect([offer(b).props['data-look'], offer(b).props.class, offer(b).props['aria-label'], offer(b).props.title, text(offer(b))]).toEqual(['b', 'menu-button tx-party__book', BOOK_TEXTS.hint, BOOK_TEXTS.hint, ''])
    expect(order(b)).toEqual(['picture', 'copy', 'book'])
    const c = party('c')
    expect([offer(c).props['data-look'], offer(c).props.class, offer(c).props['aria-label'], offer(c).props.title]).toEqual(['c', 'tx-party__mark', BOOK_TEXTS.hint, BOOK_TEXTS.hint])
    expect(order(c)).toEqual(['book', 'picture', 'copy'])
    // the icons: A the book's, before its words as under Send's "To"; B and C the book with a plus
    const iconOf = (o: El) => els(o.kids).find((e) => e.tag === 'use')!.props.href.split('#')[1]
    expect([iconOf(offer(a)), iconOf(offer(b)), iconOf(offer(c))]).toEqual(['addr-book', 'addr-book-add', 'addr-book-add'])
  })

  it('the look is the setting details:bookLook, A where none or another is set; the play page shows each at rest and naming', async () => {
    const { db } = await freshDb()
    expect(BOOK_LOOKS).toEqual(['a', 'b', 'c'])
    expect(await bookLook(db)).toBe('a')
    await putSetting(db, BOOK_LOOK_KEY, 'c')
    expect(await bookLook(db)).toBe('c')
    await putSetting(db, BOOK_LOOK_KEY, 'summary')
    expect(await bookLook(db)).toBe('a')
    const ids = STATES.filter((s) => s.id.includes('-book')).map((s) => s.id)
    expect(ids).toEqual(
      expect.arrayContaining([
        ...BOOK_LOOKS.flatMap((l) => [`activity-detail-book-${l}`, `activity-detail-book-${l}-naming`]),
        'activity-detail-book-contract',
        'activity-detail-book-contract-saved',
        'activity-book-saved',
        'send-book-contract',
      ]),
    )
    for (const l of BOOK_LOOKS) {
      const s = STATES.find((x) => x.id === `activity-detail-book-${l}`)!
      expect([s.route.endsWith('/activity'), !!s.seed, !!s.then]).toEqual([true, true, true])
    }
  })
})

describe('naming it', () => {
  it('opens Send’s naming step over the address, its ENS name offered, the offer gone while it is open', async () => {
    const { db } = await freshDb()
    for (const look of BOOK_LOOKS) {
      H.slots.clear()
      const s = screen(db, { look, names: DAVE_ENS })
      one(s.render(), 'activity-detail-book').props.onClick()
      const t = s.render()
      expect(byId(t, 'activity-detail-book'), look).toEqual([])
      expect(one(t, 'to-book-name').props.value, look).toBe('dave.eth')
      expect(one(t, 'to-book-name').props['aria-label']).toBe(BOOK_TEXTS.name)
      expect(one(t, 'to-book-save').props.disabled).toBe(false)
      expect(one(t, 'to-book-cancel').props['aria-label']).toBe(BOOK_TEXTS.cancel)
      // over the address: after the picture's line, before the address's copy
      const party = one(t, 'activity-detail-party')
      const at = (id: string) => els(party.kids).findIndex((e) => e.props['data-testid'] === id)
      expect(at('to-book-name')).toBeLessThan(at('activity-detail-copy-address'))
      expect(els(party.kids).findIndex((e) => e.props.class === 'tx-party__who')).toBeLessThan(at('to-book-name'))
    }
  })

  it('saved: the name in the details, the offer gone, said for a screen reader; on Activity’s rows the address book’s name before ENS’s', async () => {
    const { db } = await freshDb()
    const s = screen(db, { look: 'b', names: DAVE_ENS })
    one(s.render(), 'activity-detail-book').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Dave' } })
    await saved(s)
    const t = s.render()
    expect([byId(t, 'activity-detail-book'), byId(t, 'to-book-name')]).toEqual([[], []])
    expect(one(t, 'activity-detail-name').props['data-from']).toBe('book')
    expect(text(one(t, 'activity-detail-name'))).toBe('Dave')
    expect(text(t)).toContain('Added to your address book as “Dave”.')
    const book = await addressBook(db)
    expect(book.map((e) => [e.address, e.name, e.contract])).toEqual([[DAVE, 'Dave', undefined]])
    // Activity's rule (lib/activity.ts, partyName), the book read afresh as its screen reads it
    const names = new Map(book.map((e) => [e.address.toLowerCase(), e.name]))
    expect(partyName(DAVE, [], names, new Map([[DAVE.toLowerCase(), 'dave.eth']]))).toEqual({ name: 'Dave', from: 'book' })
  })

  it('a contract, the party of a call, saved with its tag; a transfer’s party without one', async () => {
    const { db } = await freshDb()
    const s = screen(db, { entry: CALL })
    expect(text(one(s.render(), 'activity-detail-party')).startsWith('Contract')).toBe(true)
    one(s.render(), 'activity-detail-book').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Swap site' } })
    await saved(s)
    expect(text(one(s.render(), 'activity-detail-name'))).toBe('Swap site')
    const r = screen(db, { names: DAVE_ENS })
    H.slots.clear()
    one(r.render(), 'activity-detail-book').props.onClick()
    await saved(r)
    expect((await addressBook(db)).map((e) => [e.name, e.contract])).toEqual([
      ['dave.eth', undefined],
      ['Swap site', true],
    ])
    // the tag's word, after an entry's name in Send's book and in Settings
    expect(text(walk(BookTag()))).toBe('Contract')
    expect(walk(BookTag())[0]).toMatchObject({ tag: 'span', props: { class: 'book-tag' } })
  })

  it('the cross and Escape add nothing, the name typed gone, the offer back', async () => {
    const { db } = await freshDb()
    const s = screen(db, { look: 'c', names: DAVE_ENS })
    one(s.render(), 'activity-detail-book').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Dave' } })
    one(s.render(), 'to-book-cancel').props.onClick()
    let t = s.render()
    expect([byId(t, 'to-book-name').length, byId(t, 'activity-detail-book').length]).toEqual([0, 1])
    one(t, 'activity-detail-book').props.onClick()
    expect(one(s.render(), 'to-book-name').props.value).toBe('dave.eth')
    const keyed = vi.fn()
    one(s.render(), 'to-book-name').props.onKeyDown({ key: 'Escape', preventDefault: keyed })
    t = s.render()
    expect([byId(t, 'to-book-name').length, byId(t, 'activity-detail-book').length, keyed.mock.calls.length]).toEqual([0, 1, 1])
    expect(await addressBook(db)).toEqual([])
  })

  it('a look-alike of an address already known: its warning and a hold, nothing saved until the hold is done', async () => {
    const { db } = await freshDb()
    await putBookEntry(db, BOB, 'Bob')
    const like = getAddress(`0x${BOB.slice(2, 8)}${'0'.repeat(28)}${BOB.slice(-6)}`)
    const s = screen(db, { entry: { ...IN, party: like } })
    one(s.render(), 'activity-detail-book').props.onClick()
    one(s.render(), 'to-book-name').props.onInput({ target: { value: 'Not Bob' } })
    await saved(s)
    const t = s.render()
    expect(one(t, 'activity-detail-book-alike').props['data-address']).toBe(BOB)
    expect(text(one(t, 'activity-detail-book-alike'))).toContain('“Bob” in your address book')
    expect(byId(t, 'to-book-save')).toEqual([])
    expect(one(t, 'activity-detail-book-save-anyway').props.class).toContain('btn--danger')
    const hold = called.find((c) => c.name === 'HoldButton' && c.props.testid === 'activity-detail-book-save-anyway')!
    expect(hold.props.label).toBe(BOOK_TEXTS.saveAnyway)
    expect((await addressBook(db)).map((e) => e.name)).toEqual(['Bob'])
    await hold.props.onDone()
    expect((await addressBook(db)).map((e) => e.name)).toEqual(['Bob', 'Not Bob'])
    expect(text(one(s.render(), 'activity-detail-name'))).toBe('Not Bob')
  })
})

describe('the design copy', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const sprite = readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')

  it('names every class each look and its naming step use, and the tag’s; the sprite draws the book with a plus', async () => {
    const { db } = await freshDb()
    const classes = new Set<string>(['book-tag'])
    for (const look of BOOK_LOOKS) {
      H.slots.clear()
      const s = screen(db, { look })
      const t = s.render()
      one(t, 'activity-detail-book').props.onClick()
      for (const e of [...els(t), ...els(s.render())]) for (const c of String(e.props.class ?? '').split(/\s+/).filter(Boolean)) classes.add(c)
    }
    expect([...classes].filter((c) => !css.includes(`.${c}`))).toEqual([])
    expect(sprite).toMatch(/<symbol id="addr-book-add" viewBox="0 0 24 24">[\s\S]*?stroke-width="2"[\s\S]*?<\/symbol>/)
  })
})

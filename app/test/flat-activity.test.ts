// The flat wallet's Activity (screens/wallet-shell.tsx, flatHistory, over screens/activity.tsx),
// rendered into a small DOM (test/mini-dom.ts) through the wallet's routes, johba's read of it
// (lib/flat-home.ts, readFlatActivity) a stand-in: its rows by day, each a link to its details in the
// wallet; the filter where more than one token moved, with no network in it; his line under the list
// where the transfers in weren't read from the wallet's first block; where the read failed, its own
// words and Try again; a token's Activity; and a row's details opened on the entry the list read,
// with no read of their own.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { type Address, getAddress } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { MiniDocument, type MiniElement, MiniNode } from './mini-dom'

const F = vi.hoisted(() => ({ readFlatActivity: vi.fn() }))
const LOCAL = vi.hoisted(() => ({ chain: 11155111 }))

vi.mock('../src/lib/flat-owner', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-owner')>()),
  connectFlat: async () => LOCAL,
}))
vi.mock('../src/lib/flat-home', async (orig) => ({
  ...(await orig<typeof import('../src/lib/flat-home')>()),
  readFlatActivity: F.readFlatActivity,
}))

const { AppContext } = await import('../src/app')
const { walletRoutes, SHELL_TEXTS } = await import('../src/screens/wallet-shell')
const { route } = await import('../src/screens/router')
const { ReadAgainContext } = await import('../src/screens/safe-home')
const { NO_FILTER, detailPage, entryOf } = await import('../src/lib/activity')
const { TEXTS: FLAT_TEXTS } = await import('../src/screens/flat-home')
const { DETAIL_TEXTS } = await import('../src/screens/activity-detail')
const { TEXTS, filterChoices, menuTokens } = await import('../src/screens/activity')
const { flatSample } = await import('../src/play/states-flat-activity')
const { openDb } = await import('../src/lib/db')
const { walletRoute } = await import('../src/lib/wallet-route')

const CHAIN = 11155111
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OWNER = getAddress('0x0000000000000000000000000000000000000a11')
const TO = getAddress('0x0000000000000000000000000000000000000b0b')
const FROM = getAddress('0x00000000000000000000000000000000000f00d5')
const USDC = getAddress('0x1c7d4b196cb0c7b01d743fbc6116a902379c7238')
const HOME = `/safe/${CHAIN}/${SAFE}`
const SAFE_TX = `0x${'ab'.repeat(32)}` as const
const TX = `0x${'cd'.repeat(32)}` as const
const IN = `0x${'ef'.repeat(32)}` as const
const NOW = Date.now()
const eth = (value: bigint) => ({ value, decimals: 18, symbol: 'ETH', token: null })
/** A payment of 0.001 ETH with the relayer's fee, 2 USDC in from the setup account, 0.0025 ETH in. */
const SENT = { id: SAFE_TX, kind: 'sent', amount: eth(10n ** 15n), party: TO, at: NOW - 60_000, hash: TX, explorer: null, ok: true, moved: [{ ...eth(4n * 10n ** 13n), way: 'out', fee: true }] }
const GOT_USDC = { id: `${IN}:7`, kind: 'received', amount: { value: 2_000_000n, decimals: 6, symbol: 'USDC', token: USDC }, party: FROM, at: NOW - 120_000, hash: IN, explorer: null, ok: true }
const GOT_ETH = { id: `${IN}:3`, kind: 'received', amount: eth(25n * 10n ** 14n), party: FROM, at: NOW - 120_000, hash: IN, explorer: null, ok: true }

let doc: MiniDocument
let root: MiniElement
beforeEach(() => {
  doc = new MiniDocument()
  const page = new MiniNode(null)
  vi.stubGlobal('document', doc)
  vi.stubGlobal('location', { hash: '' })
  vi.stubGlobal('addEventListener', page.addEventListener.bind(page))
  vi.stubGlobal('removeEventListener', page.removeEventListener.bind(page))
  vi.stubGlobal('fetch', async () => {
    throw new Error('offline')
  })
  root = doc.body.appendChild(doc.createElement('div'))
  F.readFlatActivity.mockReset()
})
afterEach(async () => {
  await act(() => render(null, root as never))
  vi.unstubAllGlobals()
})

const settle = () => act(() => new Promise<void>((r) => setTimeout(r, 0)))
const all = (id: string) => doc.querySelectorAll(`[data-testid="${id}"]`)
const one = (id: string) => doc.querySelector(`[data-testid="${id}"]`)

/** The wallet's screen at `path`, on a fresh browser, once its reads came back; `again`: the shell's
 * count of the wallet read again (ReadAgainContext), raised on the screen already shown. */
async function wallet(path: string, db?: IDBDatabase, again = 0) {
  db ??= await openDb(new IDBFactory())
  const app = appOn(db)
  const routes = walletRoutes({ account: { owner: OWNER, safe: SAFE } as never, chain: CHAIN, send: null as never })
  await act(() => render(h(AppContext.Provider, { value: app as never }, h(ReadAgainContext.Provider, { value: again }, route(path, { owner: OWNER } as never, routes))), root as never))
  for (let i = 0; i < 30 && (one('activity-reading') || one('activity-detail-reading')); i++) await settle()
  await settle()
  return db
}

const apps = new WeakMap<IDBDatabase, unknown>()
/** The app's context over `db`, the same one each time, as the shell keeps it. */
function appOn(db: IDBDatabase) {
  if (!apps.has(db)) apps.set(db, { env: { db, core: {} as never }, safeAccount: { owner: OWNER }, reload: async () => {} })
  return apps.get(db)
}

describe('the flat wallet’s Activity', () => {
  it('its rows by day, each opening its details in the wallet; the filter for its two tokens, no network in it; the line on the blocks read', async () => {
    F.readFlatActivity.mockResolvedValue({ entries: [SENT, GOT_USDC, GOT_ETH], complete: false, blocks: 10_000n })
    await wallet(`${HOME}/activity`)
    expect(F.readFlatActivity.mock.calls[0].slice(1)).toEqual([LOCAL, SAFE])
    const rows = all('activity-row')
    expect(rows.map((r) => r.getAttribute('data-kind'))).toEqual(['sent', 'received', 'received'])
    // each a link to its details here, never the explorer in a new tab
    expect(rows.map((r) => [r.tagName.toLowerCase(), r.getAttribute('href'), r.getAttribute('target')])).toEqual([
      ['a', `#${detailPage(CHAIN, SAFE, CHAIN, SAFE_TX)}`, null],
      ['a', `#${detailPage(CHAIN, SAFE, CHAIN, `${IN}:7`)}`, null],
      ['a', `#${detailPage(CHAIN, SAFE, CHAIN, `${IN}:3`)}`, null],
    ])
    expect(rows[1].getAttribute('href')).toBe(`#${HOME}/activity/tx/${IN}%3A7`)
    // the payment's fee as what else left: "+1"
    expect(rows[0].querySelector('[data-testid="activity-count"]')?.getAttribute('data-n')).toBe('1')
    // the filter, at the end of the first day's line: ETH and USDC moved; one network, no group for it
    expect(one('activity-filter-button')?.getAttribute('aria-label')).toBe(TEXTS.filterName(TEXTS.filterAll))
    expect(one('activity-list')?.getAttribute('data-chains')).toBe(String(CHAIN))
    const choices = filterChoices([CHAIN], menuTokens([SENT, GOT_USDC, GOT_ETH].map((e) => ({ ...e, chain: CHAIN })) as never, [CHAIN], NO_FILTER), NO_FILTER)
    expect([choices.network, choices.token.map((c) => c.key)]).toEqual([[], ['all', `${CHAIN}:eth`, `${CHAIN}:${USDC}`]])
    expect(one('activity-range')?.textContent).toBe(FLAT_TEXTS.range(10_000n))
    // one read, the whole of it: nothing more to read
    expect(one('activity-more')).toBeNull()
  })

  it('filtered to a token, as a token’s page opens it: its rows alone, the funnel marked', async () => {
    F.readFlatActivity.mockResolvedValue({ entries: [SENT, GOT_USDC, GOT_ETH], complete: true, blocks: 10_000n })
    await wallet(`${HOME}/activity/${USDC}`)
    expect(all('activity-row').map((r) => r.getAttribute('href'))).toEqual([`#${HOME}/activity/tx/${IN}%3A7`])
    expect(one('activity-filter-button')?.getAttribute('data-filtered')).toBe('true')
    // read from the wallet's first block: no line on the blocks read
    expect(one('activity-range')).toBeNull()
  })

  it('one token alone: no filter; nothing yet: “Nothing yet”', async () => {
    F.readFlatActivity.mockResolvedValue({ entries: [SENT], complete: true, blocks: 10_000n })
    await wallet(`${HOME}/activity`)
    expect(all('activity-row')).toHaveLength(1)
    expect(one('activity-filter')).toBeNull()
    await act(() => render(null, root as never))
    F.readFlatActivity.mockResolvedValue({ entries: [], complete: false, blocks: 10_000n })
    await wallet(`${HOME}/activity`)
    expect(one('activity-empty')?.textContent).toBe(TEXTS.empty)
    expect(one('activity-range')?.textContent).toBe(FLAT_TEXTS.range(10_000n))
  })

  it('where the read failed: its words, never Safe’s service’s, and Try again reads it again', async () => {
    F.readFlatActivity.mockRejectedValueOnce(new Error('HTTP request failed.\nURL: https://rpc.example'))
    F.readFlatActivity.mockResolvedValueOnce({ entries: [GOT_ETH], complete: true, blocks: 10_000n })
    await wallet(`${HOME}/activity`)
    expect(one('activity-error')?.textContent).toBe('HTTP request failed.')
    expect(doc.body.textContent).not.toContain('Safe’s Transaction Service')
    await act(() => one('activity-again')!.click())
    for (let i = 0; i < 10 && !one('activity-row'); i++) await settle()
    expect(all('activity-row')).toHaveLength(1)
    expect(one('activity-error')).toBeNull()
  })

  it('where a payment’s receipt couldn’t be read: what was read, with why under it and Try again; never “Nothing yet”', async () => {
    const unread = new Error('HTTP request failed.')
    F.readFlatActivity.mockResolvedValueOnce({ entries: [GOT_ETH], complete: true, blocks: 10_000n, unread })
    F.readFlatActivity.mockResolvedValueOnce({ entries: [SENT, GOT_ETH], complete: true, blocks: 10_000n })
    await wallet(`${HOME}/activity`)
    expect(all('activity-row')).toHaveLength(1)
    expect(one('activity-away-later')?.textContent).toContain('HTTP request failed.')
    await act(() => one('activity-again')!.click())
    await settle()
    await settle()
    expect(all('activity-row')).toHaveLength(2)
    expect(one('activity-error')).toBeNull()
    await act(() => render(null, root as never))
    F.readFlatActivity.mockResolvedValue({ entries: [], complete: true, blocks: 10_000n, unread })
    await wallet(`${HOME}/activity`)
    expect(one('activity-error')?.textContent).toBe('HTTP request failed.')
    expect(one('activity-empty')).toBeNull()
  })

  it('the wallet read again, as when a payment that waited is recorded: Activity reads again, its rows and the filter kept meanwhile, and where that read fails', async () => {
    F.readFlatActivity.mockResolvedValueOnce({ entries: [GOT_USDC, GOT_ETH], complete: true, blocks: 10_000n })
    const db = await wallet(`${HOME}/activity/native`)
    const kept = one('activity-row')
    expect(all('activity-row').map((r) => r.getAttribute('href'))).toEqual([`#${HOME}/activity/tx/${IN}%3A3`])
    let answer!: (l: unknown) => void
    F.readFlatActivity.mockReturnValueOnce(new Promise((r) => (answer = r)))
    await wallet(`${HOME}/activity/native`, db, 1)
    expect(F.readFlatActivity).toHaveBeenCalledTimes(2)
    // while it is read, the same row, no reading line in its place
    expect(all('activity-row')).toEqual([kept])
    expect(one('activity-reading')).toBeNull()
    answer({ entries: [SENT, GOT_USDC, GOT_ETH], complete: true, blocks: 10_000n })
    await settle()
    await settle()
    expect(all('activity-row').map((r) => r.getAttribute('data-kind'))).toEqual(['sent', 'received'])
    expect(all('activity-row')[1]).toBe(kept)
    expect(one('activity-filter-button')?.getAttribute('data-filtered')).toBe('true')
    // the next one fails: the rows stay, its words under them
    F.readFlatActivity.mockRejectedValueOnce(new Error('HTTP request failed.'))
    await wallet(`${HOME}/activity/native`, db, 2)
    expect(all('activity-row')).toHaveLength(2)
    expect(one('activity-away-later')?.textContent).toContain('HTTP request failed.')
    // the same count: no read
    await wallet(`${HOME}/activity/native`, db, 2)
    expect(F.readFlatActivity).toHaveBeenCalledTimes(3)
    // one that misses the payment's receipt keeps its row too
    F.readFlatActivity.mockResolvedValueOnce({ entries: [GOT_USDC, GOT_ETH], complete: true, blocks: 10_000n, unread: new Error('HTTP request failed.') })
    await wallet(`${HOME}/activity/native`, db, 3)
    expect(all('activity-row').map((r) => r.getAttribute('data-kind'))).toEqual(['sent', 'received'])
    expect(one('activity-away-later')?.textContent).toContain('HTTP request failed.')
  })

  it('a row’s details open on the entry the list read, with no read of their own; one it didn’t list, as the wallet reads it', async () => {
    F.readFlatActivity.mockResolvedValue({ entries: [SENT, GOT_USDC], complete: true, blocks: 10_000n })
    const db = await wallet(`${HOME}/activity`)
    // shares lib/activity.ts's single session cache with entryOf
    expect(await entryOf(db, CHAIN, SAFE, GOT_USDC.id)).toBe(GOT_USDC)
    const href = all('activity-row')[1].getAttribute('href')!
    await act(() => render(null, root as never))
    await wallet(href.slice(1), db)
    expect(F.readFlatActivity).toHaveBeenCalledTimes(1)
    const shown = one('activity-detail')
    expect(shown?.getAttribute('data-kind')).toBe('received')
    expect(one('activity-detail-amount')?.getAttribute('data-value')).toBe('2000000')
    await act(() => render(null, root as never))
    // an entry the list didn't read: the wallet reads it; not there, the wallet's words
    const OTHER: Address = getAddress('0x7ea0000000000000000000000000000000007ea0')
    F.readFlatActivity.mockResolvedValue({ entries: [], complete: true, blocks: 10_000n })
    await wallet(detailPage(CHAIN, OTHER, CHAIN, SAFE_TX), db)
    expect(F.readFlatActivity.mock.calls.at(-1)?.slice(1)).toEqual([LOCAL, OTHER])
    expect(one('activity-detail-missing')?.textContent).toContain(SHELL_TEXTS.missing)
  })

  it('back from a row’s details: the list as it was, on a route the wallet takes, with no read; read again under it where the wallet was read again meanwhile', async () => {
    F.readFlatActivity.mockResolvedValueOnce({ entries: [GOT_USDC, GOT_ETH], complete: true, blocks: 10_000n })
    const db = await wallet(`${HOME}/activity/native`)
    /** Opens the last row's details as a click on it does, then gives their way back. */
    const there = async (again: number) => {
      const row = all('activity-row').at(-1)!
      const href = row.getAttribute('href')!
      await act(() => row.click())
      await wallet(href.slice(1), db, again)
      expect(one('activity-detail')?.getAttribute('data-kind')).toBe('received')
      const back = doc.querySelectorAll('a').map((a) => a.getAttribute('href')).find((h) => h?.endsWith('/activity/back'))
      expect(back).toBe(`#${HOME}/activity/back`)
      expect(walletRoute(back!.slice(1), { DEV: true, VITE_FLAT_NETWORKS: 'testnets' }, true)).toBe('ordinary')
      return back!.slice(1)
    }
    await wallet(await there(0), db, 0)
    expect(all('activity-row').map((r) => r.getAttribute('data-kind'))).toEqual(['received'])
    expect(one('activity-filter-button')?.getAttribute('data-filtered')).toBe('true')
    expect(F.readFlatActivity).toHaveBeenCalledTimes(1)
    // a payment recorded while the details show
    F.readFlatActivity.mockResolvedValueOnce({ entries: [SENT, GOT_USDC, GOT_ETH], complete: true, blocks: 10_000n })
    await wallet(await there(1), db, 1)
    expect(F.readFlatActivity).toHaveBeenCalledTimes(2)
    expect(all('activity-row').map((r) => r.getAttribute('data-kind'))).toEqual(['sent', 'received'])
  })

  it('details whose read failed: why and Try again, which reads them; that they aren’t in Activity only after a whole read without them', async () => {
    const paid = detailPage(CHAIN, SAFE, CHAIN, `0x${'31'.repeat(32)}`)
    const down = new Error('HTTP request failed.')
    const missing = () => one('activity-detail-missing')?.textContent ?? null
    F.readFlatActivity.mockRejectedValueOnce(down)
    F.readFlatActivity.mockResolvedValueOnce({ entries: [{ ...SENT, id: `0x${'31'.repeat(32)}` }], complete: true, blocks: 10_000n })
    await wallet(paid)
    expect([one('activity-error')?.textContent, missing()]).toEqual(['HTTP request failed.', null])
    await act(() => one('activity-again')!.click())
    await settle()
    expect([one('activity-detail')?.getAttribute('data-kind'), one('activity-error')]).toEqual(['sent', null])
    // a payment's receipt that couldn't be read may be this one's
    const other = `0x${'32'.repeat(32)}`
    const cases: [string, object, string | null][] = [
      [other, { complete: true, unread: down }, 'HTTP request failed.'],
      [other, { complete: false }, null],
      [`${other}:4`, { complete: false }, `${SHELL_TEXTS.notFound} ${TEXTS.why}${SHELL_TEXTS.searched(10_000n)}`],
      [`${other}:4`, { complete: true, unread: down }, null],
    ]
    for (const [id, read, said] of cases) {
      await act(() => render(null, root as never))
      F.readFlatActivity.mockResolvedValueOnce({ entries: [], blocks: 10_000n, ...read })
      await wallet(detailPage(CHAIN, SAFE, CHAIN, id))
      expect(one('activity-error')?.textContent ?? null).toBe(said)
      if (said) expect(missing()).toBeNull()
      else expect(missing()).toContain(SHELL_TEXTS.missing)
      // Try again stands wherever a read may still bring it
      expect(!!one('activity-again')).toBe(!!said)
    }
  })

  it('a transfer in that the blocks read don’t hold: one short sentence, how far back it looked behind “Why?”; under the list the wallet’s line stays', async () => {
    F.readFlatActivity.mockResolvedValue({ entries: [GOT_ETH], complete: false, blocks: 10_000n })
    const db = await wallet(detailPage(CHAIN, SAFE, CHAIN, `0x${'33'.repeat(32)}:4`))
    expect(SHELL_TEXTS.notFound).toBe('We couldn’t find this transfer.')
    expect(one('activity-why')?.querySelector('.term__label')?.textContent).toBe('Why?')
    expect(one('activity-why')?.querySelector('.term__tip')?.textContent).toBe('Only the last 10,000 blocks are searched.')
    await act(() => render(null, root as never))
    await wallet(`${HOME}/activity`, db)
    expect(one('activity-range')?.textContent).toBe('Transfers into this Safe are read from the last 10,000 blocks.')
  })

  it('names the wallet’s own signer contract “Your signer” where a payment went to it, and “You” where it was added as a signer', async () => {
    const added = { id: `0x${'44'.repeat(32)}`, kind: 'signers', change: 'add', amount: null, party: OWNER, at: NOW - 70_000, hash: TX, explorer: null, ok: true }
    F.readFlatActivity.mockResolvedValue({ entries: [{ ...SENT, party: OWNER }, added], complete: true, blocks: 10_000n })
    await wallet(`${HOME}/activity`)
    expect(all('activity-name').map((n) => n.textContent)).toEqual(['Your signer', 'You'])
  })

  it('a failed payment still shows the relayer’s fee leaving on its row and in the play sample; its details say it was paid and how much, not that it moved', async () => {
    const FAILED_CALL = { id: `0x${'11'.repeat(32)}` as const, kind: 'call', amount: null, party: TO, at: NOW - 30_000, hash: TX, explorer: null, ok: false, moved: [{ ...eth(31n * 10n ** 12n), way: 'out', fee: true }] }
    const FAILED_SEND = { id: `0x${'22'.repeat(32)}` as const, kind: 'sent', amount: { value: 1_000_000n, decimals: 6, symbol: 'USDC', token: USDC }, party: TO, at: NOW - 40_000, hash: TX, explorer: null, ok: false, moved: [{ ...eth(31n * 10n ** 12n), way: 'out', fee: true }] }
    F.readFlatActivity.mockResolvedValue({ entries: [FAILED_CALL, FAILED_SEND], complete: true, blocks: 10_000n })
    const db = await wallet(`${HOME}/activity`)
    const rows = all('activity-row')
    // both rows show Failed and only the fee that actually left (not the failed USDC send)
    for (const row of rows) {
      expect(row.querySelector('[data-testid="activity-failed"]')?.textContent).toBe(TEXTS.failed)
      const count = row.querySelector('[data-testid="activity-count"]')
      expect(count?.getAttribute('data-n')).toBe('1')
      expect(count?.getAttribute('title')).toBe('−0.000031 ETH')
      expect(count?.textContent).toContain('sent 0.000031 ETH')
    }
    // opening the failed row's details says so in its status, with no line of what moved
    const href = rows[0].getAttribute('href')!
    await act(() => render(null, root as never))
    await wallet(href.slice(1), db)
    expect(one('activity-detail')?.getAttribute('data-ok')).toBe('false')
    expect(all('activity-detail-failed')).toHaveLength(2)
    expect(one('activity-detail-why')?.textContent).toBe(DETAIL_TEXTS.failedWhy)
    expect(one('activity-detail-moved')).toBeNull()
    expect(one('activity-detail-fee')?.textContent).toBe(`${DETAIL_TEXTS.fee}0.000031 ETH`)
    // the play sample's failed call carries its relayer fee too
    const failedSample = flatSample().entries.find((e) => !e.ok)
    expect(failedSample?.moved).toEqual([{ value: 31_000_000_000_000n, decimals: 18, symbol: 'ETH', token: null, way: 'out', fee: true }])
  })

  it('a payment that never ran: “Not sent”, its amount without a minus, no “Failed”; its details say why, with no fee and no hash of its own, and the one that ran in its place (#382)', async () => {
    const { moved: _, ...sent } = SENT
    const OTHER = `0x${'33'.repeat(32)}` as const
    const RETIRED = { ...sent, id: `0x${'11'.repeat(32)}`, hash: null, ok: false, never: { instead: null } }
    const SUPERSEDED = { ...sent, id: `0x${'22'.repeat(32)}`, hash: null, ok: false, never: { instead: OTHER } }
    F.readFlatActivity.mockResolvedValue({ entries: [RETIRED, SUPERSEDED], complete: true, blocks: 10_000n })
    const db = await wallet(`${HOME}/activity`)
    const rows = all('activity-row')
    expect(rows).toHaveLength(2)
    for (const row of rows) {
      expect(row.querySelector('[data-slot="title"]')?.textContent).toBe(TEXTS.never)
      expect(row.querySelector('[data-testid="activity-failed"]')).toBeNull()
      expect(row.querySelector('[data-testid="activity-count"]')).toBeNull()
      expect(row.querySelector('[data-slot="amount"]')?.textContent).toContain('0.001 ETH')
      expect(row.querySelector('[data-slot="amount"]')?.textContent).not.toMatch(/−|sent/)
    }
    for (const [row, why, instead] of [[rows[0], DETAIL_TEXTS.neverRetired, null], [rows[1], DETAIL_TEXTS.neverInstead, OTHER]] as const) {
      const href = row.getAttribute('href')!
      await act(() => render(null, root as never))
      await wallet(href.slice(1), db)
      expect(one('activity-detail-never')?.textContent).toBe(DETAIL_TEXTS.never)
      expect(one('activity-detail-why')?.textContent).toBe(why)
      expect(one('activity-detail-amount')?.textContent).toBe('0.001 ETH')
      expect(one('activity-detail-date')?.textContent).toContain(DETAIL_TEXTS.signed)
      for (const id of ['activity-detail-failed', 'activity-detail-fee', 'activity-detail-hash', 'activity-detail-moved']) expect(one(id), id).toBeNull()
      expect(one('activity-detail-copy-instead')?.getAttribute('aria-label') ?? null).toBe(instead && `${DETAIL_TEXTS.copyHash}: ${instead}`)
    }
  })

  it('a payment that never ran, signed again and paid since under the same hash: its details are read again, never the kept “Not sent”', async () => {
    const { moved: _, ...sent } = SENT
    F.readFlatActivity.mockResolvedValue({ entries: [{ ...sent, hash: null, ok: false, never: { instead: null } }], complete: true, blocks: 10_000n })
    const db = await wallet(`${HOME}/activity`)
    await act(() => render(null, root as never))
    F.readFlatActivity.mockResolvedValue({ entries: [SENT], complete: true, blocks: 10_000n })
    await wallet(detailPage(CHAIN, SAFE, CHAIN, SAFE_TX), db)
    expect(one('activity-detail-never')).toBeNull()
    expect(one('activity-detail-status')?.getAttribute('data-ok')).toBe('true')
  })
})

// The play page's states of what waits (src/play/states.ts; design/components.css, 51), in Node:
// each seeds, and the app's reads give what its screen shows: Home's block on top or at the foot
// with five or eleven tokens, the mark's three looks with what the extension's background counted
// (its own script, run by the play page's stand-in chrome), and nothing waiting.

import { IDBFactory } from 'fake-indexeddb'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { menuParts, waitsAmong, waitsIn } from '../src/lib/account-menu'
import { joinedSafes } from '../src/lib/admin-join'
import { adminSafeView } from '../src/lib/admin-flows'
import { pendingGroups } from '../src/lib/activity'
import { ctxFor } from '../src/lib/chain'
import { currentSafe } from '../src/lib/current'
import { getAdminDevice, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { sortedHoldings } from '../src/lib/held-tokens'
import { chainOffer } from '../src/lib/relayer'
import { waitingForYou } from '../src/lib/waiting-badge'
import { FOOT_TOKENS, waitingLooks } from '../src/lib/waiting-looks'
import { installPanel, toolbar } from '../src/play/chrome'
import { STATES } from '../src/play/states'
import { ALL_SIGN_SAFE, CHAIN, OWNER, SAFE, TREASURY_WAITING_HASH, WALLET, network, standIns } from '../src/play/world'

afterEach(() => vi.unstubAllGlobals())

/** The play page's stand-in chrome, with the background script, in a page of the extension's. */
function onPlay(id: string) {
  for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
  vi.stubGlobal('location', { protocol: 'chrome-extension:', host: '127.0.0.1:5191', href: `http://127.0.0.1:5191/?state=${id}`, hash: '#/' })
  installPanel(null)
}

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  return { w, db, env: { db, core: w.core }, dev: (await getAdminDevice(db))! }
}

const state = (id: string) => STATES.find((s) => s.id === id)!

describe('what waits: the play states', () => {
  it('the block on top or at the foot: the team Safe’s two transfers to sign, five tokens or eleven', async () => {
    for (const [id, place, rows] of [
      ['waiting-top', 'top', 5],
      ['waiting-foot', 'foot', 5],
      ['waiting-top-many', 'top', 11],
      ['waiting-foot-many', 'foot', 11],
    ] as const) {
      expect(state(id).route, id).toBe('/')
      const { db, env, dev } = await seeded(id)
      expect((await waitingLooks(db)).place, id).toBe(place)
      expect((await currentSafe(db, await joinedSafes(db)))?.safe, id).toBe(SAFE)
      // Home's rows: ETH and USDC, then the other tokens it holds
      const ctx = await ctxFor(db, CHAIN)
      const h = await sortedHoldings(db, ctx, SAFE, [], (await chainOffer(db, CHAIN)).usdc)
      expect(2 + h.main.length, id).toBe(rows)
      expect(h.other, id).toEqual([])
      // the block: two waiting, both for this signer
      const v = await adminSafeView(env, dev, CHAIN, SAFE)
      const q = await queue(env, dev, CHAIN, SAFE, v.state.nonce)
      expect(q.items.length, id).toBe(2)
      expect(pendingGroups(q.items, v.state.threshold, v.isOwner).toSign.length, id).toBe(2)
    }
    // at the foot the list keeps two, "Show 3 more tokens" or "Show 9 more tokens"
    expect(FOOT_TOKENS).toBe(2)
  })

  it('the marks: the background counted the team Safe’s two and Treasury’s one; on the team Safe’s Home the switcher counts Treasury’s, from your wallet both; the team Safe’s row, and “Show all” Treasury’s under it', async () => {
    for (const look of ['count', 'dot', 'chip'] as const) {
      for (const menu of [false, true]) {
        const id = menu ? `mark-${look}-menu` : `mark-${look}`
        onPlay(id)
        const { db } = await seeded(id)
        expect((await waitingLooks(db)).mark, id).toBe(look)
        const counts = await waitingForYou(db)
        expect(counts.get(`${CHAIN}:${SAFE.toLowerCase()}`), id).toBe(2)
        expect(counts.get(`${CHAIN}:${ALL_SIGN_SAFE.toLowerCase()}`), id).toBe(1)
        expect(toolbar.text, id).toBe('3')
        const list = await joinedSafes(db)
        const chosen = await currentSafe(db, list)
        expect(chosen?.safe, id).toBe(menu ? WALLET : SAFE)
        expect(waitsAmong(counts, list, chosen), id).toBe(menu ? 3 : 1)
        // in the menu: the team Safe among the three used last, Treasury under "Show all"
        const parts = menuParts(list, OWNER, chosen)
        expect(parts.recent.map((s) => [s.safe, waitsIn(counts, s)]), id).toEqual([[SAFE, 2], expect.anything(), expect.anything()])
        expect(parts.recent.slice(1).map((s) => waitsIn(counts, s)), id).toEqual([0, 0])
        expect(parts.more.map((s) => s.safe)[0], id).toBe(ALL_SIGN_SAFE)
        expect(waitsAmong(counts, parts.more), id).toBe(1)
        expect(state(id).then !== undefined, id).toBe(menu)
      }
    }
  })

  it('Treasury’s transfer waits at the relayer for its signers, the proposer’s signature on it', async () => {
    const { env, dev } = await seeded('mark-count')
    const v = await adminSafeView(env, dev, CHAIN, ALL_SIGN_SAFE)
    const q = await queue(env, dev, CHAIN, ALL_SIGN_SAFE, v.state.nonce)
    expect(q.items.map((i) => [i.hash, i.confirmations, i.mine])).toEqual([[TREASURY_WAITING_HASH, 1, false]])
    expect(pendingGroups(q.items, v.state.threshold, v.isOwner).toSign.length).toBe(1)
  })

  it('nothing waits: no block, no mark', async () => {
    onPlay('waiting-none')
    const { db, env, dev } = await seeded('waiting-none')
    const v = await adminSafeView(env, dev, CHAIN, SAFE)
    expect((await queue(env, dev, CHAIN, SAFE, v.state.nonce)).items).toEqual([])
    expect(await waitingForYou(db)).toEqual(new Map())
    expect(toolbar.text).toBe('')
  })
})


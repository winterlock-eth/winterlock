// Activity's play states (src/play/states.ts): the team Safe with what waits, To sign and Waiting,
// over its History, To sign in its tint (activity-ledger, activity-sign-tint; the other two boxes
// and their setting are gone); the Winterlock Wallet's History alone, with
// two swaps read from the service's transfers, a call that moved nothing, one that failed and long
// amounts (activity-ledger-history).

import { IDBFactory } from 'fake-indexeddb'
import { parseEther, parseUnits } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { FILTER_MARKS, filterMark, pendingGroups, readActivity } from '../src/lib/activity'
import { adminSafeView } from '../src/lib/admin-flows'
import { getAdminDevice, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { STATES } from '../src/play/states'
import { BOB, CAROL, CHAIN, SAFE, SITE_CONTRACT, WALLET, network, standIns } from '../src/play/world'
import { pastRow, waitingRow } from '../src/screens/activity'

afterEach(() => vi.unstubAllGlobals())

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  return { w, db, env: { db, core: w.core }, dev: (await getAdminDevice(db))! }
}

describe('Activity’s play states', () => {
  it('the ledger’s, the team Safe’s and the wallet’s; To sign in its tint; no other look, no other box', async () => {
    expect(STATES.find((s) => s.id === 'activity-ledger')!.route).toBe(`/safe/${CHAIN}/${SAFE}/activity`)
    expect(STATES.find((s) => s.id === 'activity-ledger-history')!.route).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
    expect(STATES.find((s) => s.id === 'activity-sign-tint')!.route).toBe(`/safe/${CHAIN}/${SAFE}/activity`)
    // the tint is decided: the line on its left and the hairline round it are gone
    for (const id of ['activity-sign-bar', 'activity-sign-outline']) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
    // the filter's mark where none is set: the dot
    expect(await filterMark((await seeded('activity-ledger')).db)).toBe('dot')
    expect(FILTER_MARKS.map((m) => STATES.find((s) => s.id === `activity-filter-${m}`)?.route)).toEqual(FILTER_MARKS.map(() => `/safe/${CHAIN}/${WALLET}/activity`))
    // A is decided: the other looks' states are gone
    for (const look of ['pair', 'headline', 'strip', 'people'])
      for (const id of [`activity-${look}`, `activity-${look}-history`]) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
  })

  it('the team Safe: To sign, the two transfers that wait for your signature; Waiting, the site’s call you signed, 1 of 2', async () => {
    const { db, env, dev } = await seeded('activity-sign-tint')
    const v = await adminSafeView(env, dev, CHAIN, SAFE)
    const q = await queue(env, dev, CHAIN, SAFE, v.state.nonce)
    const g = pendingGroups(q.items, v.state.threshold, v.isOwner)
    expect(g.toSign.map((i) => [Number(i.tx.nonce), i.confirmations, i.mine])).toEqual([
      [3, 1, false],
      [4, 1, false],
    ])
    expect(g.waiting.map((i) => [Number(i.tx.nonce), i.confirmations, i.mine])).toEqual([[5, 1, true]])
    const call = waitingRow({ id: g.waiting[0].hash, kind: 'call', amount: { value: parseEther('0.03'), decimals: 18, symbol: 'ETH', token: null }, party: SITE_CONTRACT, signed: 1, of: 2, broken: false, chain: CHAIN }, SAFE, CHAIN)
    expect([call.title, call.when]).toEqual(['Contract call', { signed: 1, of: 2 }])
    // History: received, sent, the signer added, the failed call
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map((e) => [e.kind, e.ok])).toEqual([
      ['received', true],
      ['received', true],
      ['call', false],
      ['received', true],
      ['sent', true],
      ['signers', true],
    ])
    expect(p.entries.map((e) => e.party).slice(0, 2)).toEqual([CAROL, WALLET])
    expect(p.entries[4].party).toBe(BOB)
  })

  it('the wallet: two swaps from the transfers, a call that moved nothing, one that failed, 1,234.56 USDC and 1,234,567,890 SHIB in', async () => {
    const { db } = await seeded('activity-ledger-history')
    const p = await readActivity(db, CHAIN, WALLET)
    if (p.status !== 'ok') throw new Error(p.status)
    const swaps = p.entries.filter((e) => e.swap).map((e) => `${e.swap!.out.value} ${e.swap!.out.symbol} → ${e.swap!.in.value} ${e.swap!.in.symbol}`)
    expect(swaps).toEqual([`41860000 USDC → ${parseEther('0.0278')} WETH`, `${parseEther('0.05')} ETH → 160120000 USDC`])
    expect(p.entries.filter((e) => e.swap).map((e) => pastRow(e).title)).toEqual(['Swapped', 'Swapped'])
    const call = p.entries.find((e) => e.kind === 'call' && !e.swap && e.ok)!
    expect([call.amount, call.moved, call.party]).toEqual([null, undefined, SITE_CONTRACT])
    const failed = p.entries.find((e) => !e.ok)!
    expect([failed.kind, failed.amount?.value, failed.swap]).toEqual(['call', parseEther('0.01'), undefined])
    const got = p.entries.filter((e) => e.kind === 'received').map((e) => `${e.amount?.value} ${e.amount?.symbol}`)
    expect(got).toContain(`${parseUnits('1234.56', 6)} USDC`)
    expect(got).toContain(`${parseEther('1234567890')} SHIB`)
    // what waits: nothing, so History alone shows
    expect(p.entries.length).toBe(13)
  })
})

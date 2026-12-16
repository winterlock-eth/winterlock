// Activity's play states (src/play/states.ts): the team Safe's History, what waits in its queue
// kept off Activity (activity-ledger; To sign's tint, the groups and their setting are gone); the
// Winterlock Wallet's History alone, with
// two swaps read from the service's transfers, a call that moved nothing, one that failed and long
// amounts (activity-ledger-history).

import { IDBFactory } from 'fake-indexeddb'
import { parseEther, parseUnits } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { pendingGroups, readActivity } from '../src/lib/activity'
import { safeView } from '../src/lib/safe-view'
import { getSafeAccount, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { STATES } from '../src/play/states'
import { BOB, CAROL, CHAIN, SAFE, SITE_CONTRACT, WALLET, network, standIns } from '../src/play/world'
import { pastRow } from '../src/screens/activity'

afterEach(() => vi.unstubAllGlobals())

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  return { w, db, env: { db, core: w.core }, dev: (await getSafeAccount(db))! }
}

describe('Activity’s play states', () => {
  it('the ledger’s, the team Safe’s and the wallet’s; no other look, no other box, no dollar value', async () => {
    expect(STATES.find((s) => s.id === 'activity-ledger')!.route).toBe(`/safe/${CHAIN}/${SAFE}/activity`)
    expect(STATES.find((s) => s.id === 'activity-ledger-history')!.route).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
    // A is picked (Q148): To sign's tint, its line on the left and its hairline are gone; and the
    // dollar value at a row's end (Q130)
    for (const id of ['activity-sign-tint', 'activity-sign-bar', 'activity-sign-outline', 'activity-value', 'activity-value-team']) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
    // the filter's dot is decided: the inverted and count states are gone
    expect(STATES.find((s) => s.id === 'activity-filter-dot')!.route).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
    for (const id of ['activity-filter-invert', 'activity-filter-count']) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
    // A is decided: the other looks' states are gone
    for (const look of ['pair', 'headline', 'strip', 'people'])
      for (const id of [`activity-${look}`, `activity-${look}-history`]) expect(STATES.find((s) => s.id === id), id).toBeUndefined()
  })

  it('the team Safe: its History; in its queue the two transfers that wait for your signature and the site’s call you signed, 1 of 2', async () => {
    const { db, env, dev } = await seeded('activity-ledger')
    const v = await safeView(env, dev, CHAIN, SAFE)
    const q = await queue(env, dev, CHAIN, SAFE, v.state.nonce)
    const g = pendingGroups(q.items, v.state.threshold, v.isOwner)
    expect(g.toSign.map((i) => [Number(i.tx.nonce), i.confirmations, i.mine])).toEqual([
      [3, 1, false],
      [4, 1, false],
    ])
    expect(g.waiting.map((i) => [Number(i.tx.nonce), i.confirmations, i.mine])).toEqual([[5, 1, true]])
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

// The play page's states of #195, all networks to see, one network to act (src/play/states.ts), in
// Node: each seeds a build of mainnets stood in (lib/account-networks.ts, NETWORKS_STAND_IN), and the
// app's reads give what its screens show: the wallet across three networks, the same token on two,
// a team Safe whose signers differ, the account menu a row an address, a token's page naming its
// network; and the reads a refresh of Home makes on each network.

import { IDBFactory } from 'fake-indexeddb'
import { getAddress, parseEther } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { menuParts } from '../src/lib/account-menu'
import { NETWORKS_STAND_IN, accountNetworks, buildNetworks, keptSafeNetworks, namesOf, readCtx, safeOn, safeReads, shownAs, signersDiffer } from '../src/lib/account-networks'
import { joinedSafes } from '../src/lib/admin-join'
import { adminSafeView } from '../src/lib/admin-flows'
import { MULTICALL3 } from '../src/lib/chains'
import { currentSafe } from '../src/lib/current'
import { getAdminDevice, openDb } from '../src/lib/db'
import { sortedHoldings } from '../src/lib/held-tokens'
import { countedAssets } from '../src/lib/hidden-tokens'
import { quotesFor, totalOf } from '../src/lib/prices'
import { chainOffer } from '../src/lib/relayer'
import { readToken } from '../src/screens/token'
import { STATES } from '../src/play/states'
import { ALL_SIGN_SAFE, CHAIN, L2_TOKENS, OWNER, PROPOSER, SAFE, WALLET, WETH, network, standIns } from '../src/play/world'
import type { ChainStandIn } from './chain-stand-in'

afterEach(() => {
  vi.unstubAllGlobals()
  NETWORKS_STAND_IN.length = 0
})

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  return { w, db, env: { db, core: w.core }, dev: (await getAdminDevice(db))! }
}

const state = (id: string) => STATES.find((s) => s.id === id)!
const calls = (c: ChainStandIn) => c.asked.filter((a) => a.method === 'eth_call').map((a) => getAddress(a.params[0].to))

/** What Home reads on each network the account is on, as safe-home.tsx does: one read a network,
 * the relayer's USDC there with it, a team Safe's threshold and signers on another network. */
async function homeReads(db: IDBDatabase, safe: `0x${string}`, team: boolean) {
  return Promise.all(
    buildNetworks().map(async (chain) => {
      const ctx = await readCtx(db, chain)
      const usdc = await chainOffer(db, chain).then((o) => o.usdc, () => null)
      const also = team && chain !== CHAIN ? safeReads(ctx, safe) : []
      const h = await sortedHoldings(db, ctx, safe, [], usdc, also)
      return { chain, h, usdc, on: also.length ? safeOn(chain, h.also ?? []) : null }
    }),
  )
}

describe('#195 on the play page', () => {
  it('the states, each saying what it shows', () => {
    expect(STATES.filter((s) => s.id.startsWith('networks-')).map((s) => [s.id, s.route])).toEqual([
      ['networks-home', '/'],
      ['networks-same-token', '/'],
      ['networks-acting', `/safe/${CHAIN}/${WALLET}/send`],
      ['networks-menu', '/'],
      ['networks-signers-differ', '/'],
      ['networks-token', `/safe/${CHAIN}/${WALLET}/token/${WETH}`],
    ])
  })

  it('networks-home: the wallet on Ethereum, OP Mainnet and Arbitrum One, the play page’s chain as Ethereum; one read on each other network; the total over all three', async () => {
    const { w, db } = await seeded('networks-home')
    expect(buildNetworks().map(shownAs)).toEqual([1, 10, 42161])
    expect(namesOf(buildNetworks())).toBe('Ethereum, OP Mainnet and Arbitrum One')
    expect(accountNetworks(WALLET, OWNER, [CHAIN])).toEqual([CHAIN, 10, 42161])
    w.op.chain.asked.length = 0
    w.arb.chain.asked.length = 0
    const read = await homeReads(db, WALLET, false)
    const held = read.map((r) => [r.chain, r.h.eth, ...r.h.main.map((t) => `${t.symbol} ${t.balance}`), r.h.usdc ?? null])
    expect(held).toEqual([
      [CHAIN, parseEther('0.42'), 'FROST 1500000000000000000000', `WETH ${parseEther('0.05')}`, 320_000000n],
      [10, parseEther('0.12'), `WETH ${parseEther('0.8')}`, null],
      [42161, parseEther('0.25'), 'USDC 1000000000', null],
    ])
    // a refresh: one eth_call on each other network, ETH and the tokens the app knows together
    expect([calls(w.op.chain), calls(w.arb.chain)]).toEqual([[MULTICALL3], [MULTICALL3]])
    // the dollar total over the three, as Home counts it
    const quotes = (await quotesFor(db, CHAIN))!
    const assets = read.flatMap((r) => countedAssets(r.h.eth ?? 0n, r.h.usdc ?? null, r.usdc, r.h.main, r.h.choice).map((a) => ({ ...a, chain: r.chain })))
    const total = totalOf(CHAIN, assets, quotes)
    // 0.79 ETH, 0.85 WETH and 1,320 USDC at MAINNET_PRICES; FROST has no price
    expect(total.left).toEqual(['FROST'])
    expect(total.usd).toBeCloseTo(0.79 * 3214.37 + 0.85 * 3213.91 + 1320 * 0.9999, 6)
  })

  it('networks-same-token: USDC on Ethereum and on Arbitrum One, two rows, nothing else but ETH', async () => {
    const { db } = await seeded('networks-same-token')
    const read = await homeReads(db, WALLET, false)
    expect(read.map((r) => [r.chain, r.h.main.map((t) => t.symbol), r.h.usdc ?? null])).toEqual([
      [CHAIN, [], 320_000000n],
      [10, [], null],
      [42161, ['USDC'], null],
    ])
    expect(read[2].h.main[0].token).toBe(L2_TOKENS[42161].usdc)
  })

  it('networks-signers-differ: the team Safe stands on Ethereum (2 of 3) and Arbitrum One (1 of 2), not on OP Mainnet; its signers differ', async () => {
    const { w, db, env, dev } = await seeded('networks-signers-differ')
    expect((await currentSafe(db, await joinedSafes(db)))?.safe).toBe(SAFE)
    w.arb.chain.asked.length = 0
    const read = await homeReads(db, SAFE, true)
    expect(read.map((r) => r.on)).toEqual([null, null, { chain: 42161, threshold: 1, owners: [OWNER, PROPOSER.address] }])
    // its ETH and USDC on Arbitrum One, in the same read: two eth_calls there, the Safe's alone
    expect(read[2].h.eth).toBe(parseEther('0.2'))
    expect(read[2].h.main.map((t) => `${t.symbol} ${t.balance}`)).toEqual(['USDC 500000000'])
    expect(calls(w.arb.chain)).toEqual([MULTICALL3, MULTICALL3])
    const v = await adminSafeView(env, dev, CHAIN, SAFE)
    const on = [{ chain: CHAIN, threshold: v.state.threshold, owners: v.state.owners }, read[2].on!]
    expect(on[0].threshold).toBe(2)
    expect(signersDiffer(on)).toBe(true)
  })

  it('networks-menu: a row an address; the wallet on all three networks, Treasury on Ethereum and Arbitrum One, the sample’s Safe on Ethereum', async () => {
    const { db } = await seeded('networks-menu')
    const list = await joinedSafes(db)
    const parts = menuParts(list, OWNER, await currentSafe(db, list))
    expect(parts.wallets).toHaveLength(1)
    expect(accountNetworks(parts.wallets[0].safe, OWNER, parts.wallets[0].entries.map((e) => e.chain))).toEqual([CHAIN, 10, 42161])
    const treasury = [...parts.recent, ...parts.more].find((r) => r.safe === ALL_SIGN_SAFE)!
    const kept = (await keptSafeNetworks(db, ALL_SIGN_SAFE)).map((s) => s.chain)
    expect(accountNetworks(treasury.safe, OWNER, treasury.entries.map((e) => e.chain), kept)).toEqual([CHAIN, 42161])
    expect(accountNetworks(SAFE, OWNER, [CHAIN], (await keptSafeNetworks(db, SAFE)).map((s) => s.chain))).toEqual([CHAIN])
    expect(state('networks-menu').then).toBeDefined()
  })

  it('networks-token: your 0.05 WETH on the play page’s chain, shown as Ethereum', async () => {
    const { db } = await seeded('networks-token')
    const got = await readToken(db, await readCtx(db, CHAIN), WALLET, WETH, { symbol: 'WETH', decimals: 18 })
    expect(got.balance).toBe(parseEther('0.05'))
    expect(shownAs(CHAIN)).toBe(1)
  })
})

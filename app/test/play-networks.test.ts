// The play page's states of #195, all networks to see, one network to act (src/play/states.ts), in
// Node: each seeds a build of mainnets stood in (lib/account-networks.ts, NETWORKS_STAND_IN), and the
// app's reads give what its screens show: the wallet across three networks, the same token on two,
// a team Safe whose signers differ, the account menu a row an address, a token's page naming its
// network; and the reads a refresh of Home makes on each network. The second half's: Receive's
// networks, Send's list across networks, its form and review on the token row's network, and a
// token's page on another network than the one Home acts on, its way back on that Home.

import { IDBFactory } from 'fake-indexeddb'
import { getAddress, parseEther } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { menuParts } from '../src/lib/account-menu'
import { NETWORKS_STAND_IN, accountNetworks, buildNetworks, byStanding, keptSafeNetworks, namesOf, networksOf, readCtx, safeOn, safeReads, shownAs, shownName, signersDiffer } from '../src/lib/account-networks'
import { joinedSafes } from '../src/lib/admin-join'
import { adminSafeView, transferCall } from '../src/lib/admin-flows'
import { MULTICALL3 } from '../src/lib/chains'
import { currentSafe } from '../src/lib/current'
import { getAdminDevice, openDb } from '../src/lib/db'
import { sortedHoldings } from '../src/lib/held-tokens'
import { countedAssets } from '../src/lib/hidden-tokens'
import { TOKEN_BAND, coinOf, oneOf, quotesFor, rangeRidgeOf, rangeSetting, rangeUsdText, ridgeShape, totalOf } from '../src/lib/prices'
import { chainOffer } from '../src/lib/relayer'
import { SEND_OFF, keptSend, noteSend } from '../src/lib/send-state'
import { ctxFor, safeCallFails } from '../src/lib/chain'
import { tokenInfo } from '../src/lib/flows'
import { checkRecipient } from '../src/lib/recipients'
import { page } from '../src/app'
import { listRows, reviewTransfer } from '../src/screens/send'
import { TokenScreen, readToken } from '../src/screens/token'
import { HeldApart, type Holdings, holdsApart } from '../src/screens/safe-shared'
import { STATES } from '../src/play/states'
import { ALL_SIGN_SAFE, CHAIN, DAVE, L2_TOKENS, OWNER, PROPOSER, SAFE, USDC, WALLET, WETH, network, standIns } from '../src/play/world'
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
      ['networks-acting', `/safe/${CHAIN}/${WALLET}/send/pick/native`],
      ['networks-menu', '/'],
      ['networks-signers-differ', '/'],
      ['networks-held-apart', '/'],
      ['networks-token', `/safe/${CHAIN}/${WALLET}/token/${WETH}`],
      ['networks-token-other', `/safe/${CHAIN}/${WALLET}/token/${L2_TOKENS[42161].usdc}/42161`],
      ['networks-token-safe', `/safe/${CHAIN}/${SAFE}/token/${L2_TOKENS[42161].usdc}/42161`],
      ['networks-send-list', `/safe/${CHAIN}/${WALLET}/send`],
      ['networks-send-form', `/safe/42161/${WALLET}/send/pick/${L2_TOKENS[42161].usdc}/home/${CHAIN}`],
      ['networks-send-review', `/safe/${CHAIN}/${WALLET}/send/pick/native`],
      ['networks-send-review-other', `/safe/42161/${WALLET}/send/pick/${L2_TOKENS[42161].usdc}/home/${CHAIN}`],
      ['networks-receive', `/safe/${CHAIN}/${WALLET}/receive`],
      ['networks-receive-safe', `/safe/${CHAIN}/${SAFE}/receive`],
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

  it('networks-held-apart (#200): no Safe on OP Mainnet or Arbitrum One, its 250 USDC on Arbitrum One read in the same two calls as before, listed apart, out of the total, opening nothing', async () => {
    const { w, db } = await seeded('networks-held-apart')
    expect((await currentSafe(db, await joinedSafes(db)))?.safe).toBe(SAFE)
    w.op.chain.asked.length = 0
    w.arb.chain.asked.length = 0
    const read = await homeReads(db, SAFE, true)
    expect(read.map((r) => r.on)).toEqual([null, null, null])
    expect(read[2].h.main.map((t) => `${t.symbol} ${t.token} ${t.balance}`)).toEqual([`USDC ${L2_TOKENS[42161].usdc} 250000000`])
    // the reads a refresh makes on each other network, as before #200: the tokens the app knows in
    // one call, the Safe's threshold and signers in one of their own; the balances were in the first
    expect([calls(w.op.chain), calls(w.arb.chain)]).toEqual([
      [MULTICALL3, MULTICALL3],
      [MULTICALL3, MULTICALL3],
    ])
    // by standing, as Home splits them: none to count, Arbitrum One apart; OP Mainnet holds nothing
    const holdings = (r: (typeof read)[number]): Holdings => ({ chain: r.chain, eth: r.h.eth ?? 0n, usdc: r.h.usdc ?? null, usdcToken: r.usdc, held: r.h.main, hide: r.h.choice.hidden })
    const there = byStanding(read.slice(1), false, (r) => holdsApart(holdings(r)))
    expect([there.on, there.apart.map((r) => r.chain)]).toEqual([[], [42161]])
    // the total is Ethereum's alone, as Home counts it: the 250 USDC on Arbitrum One left out
    const quotes = (await quotesFor(db, CHAIN))!
    const counted = [read[0], ...there.on].flatMap((r) => countedAssets(r.h.eth ?? 0n, r.h.usdc ?? null, r.usdc, r.h.main, r.h.choice).map((a) => ({ ...a, chain: r.chain })))
    const ethereum = countedAssets(read[0].h.eth ?? 0n, read[0].h.usdc ?? null, read[0].usdc, read[0].h.main, read[0].h.choice)
    expect(totalOf(CHAIN, counted, quotes)).toEqual(totalOf(CHAIN, ethereum, quotes))
    expect(counted.some((a) => a.chain === 42161)).toBe(false)
    // the group shows (its rows and note: account-networks.test.ts)
    expect(HeldApart({ apart: there.apart.map(holdings), quotes })?.props['data-testid']).toBe('held-apart')
    expect(STATES.find((s) => s.id === 'networks-held-apart')!.label).toContain('No Safe is set up at this address on Arbitrum One, so these funds can’t be moved yet.')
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

  it('networks-receive: your wallet’s address on all three networks; networks-receive-safe: the team Safe on Ethereum and Arbitrum One, never OP Mainnet', async () => {
    const wallet = await seeded('networks-receive')
    expect(await networksOf(wallet.db, WALLET, OWNER, [CHAIN])).toEqual([CHAIN, 10, 42161])
    expect(namesOf([CHAIN, 10, 42161])).toBe('Ethereum, OP Mainnet and Arbitrum One')
    NETWORKS_STAND_IN.length = 0
    const team = await seeded('networks-receive-safe')
    expect(await networksOf(team.db, SAFE, OWNER, [CHAIN])).toEqual([CHAIN, 42161])
  })

  it('networks-send-list: the rows of every network, Ethereum’s first, each on its own network', async () => {
    const { db } = await seeded('networks-send-list')
    const read = await Promise.all(
      (await networksOf(db, WALLET, OWNER, [CHAIN])).map(async (chain) => {
        const usdc = await chainOffer(db, chain).then((o) => o.usdc, () => null)
        return listRows(chain, CHAIN, await sortedHoldings(db, await readCtx(db, chain), WALLET, [], usdc), usdc)
      }),
    )
    expect(read.flat().map((r) => `${r.chain} ${r.symbol}`)).toEqual([`${CHAIN} ETH`, `${CHAIN} USDC`, `${CHAIN} FROST`, `${CHAIN} WETH`, '10 ETH', '10 WETH', '42161 ETH', '42161 USDC'])
    expect(read.flat().find((r) => r.chain === 42161 && r.symbol === 'USDC')?.token).toBe(L2_TOKENS[42161].usdc)
  })

  it('networks-send-form: the form on Arbitrum One’s USDC acts on Arbitrum One, its balance read through its stand-in, its way back on Ethereum', async () => {
    const { db, dev } = await seeded('networks-send-form')
    const at = page(state('networks-send-form').route, dev) as unknown as { props: Record<string, unknown> }
    expect(at.props).toMatchObject({ chain: 42161, safe: WALLET, token: L2_TOKENS[42161].usdc, from: 'list', home: CHAIN })
    const got = await readToken(db, await readCtx(db, 42161), WALLET, L2_TOKENS[42161].usdc, { symbol: 'USDC', decimals: 6 })
    expect(got.balance).toBe(1_000_000000n)
  })

  it('token-alpenglow (Q124): your 0.25 ETH on Arbitrum One, priced there, its page on the Home on Ethereum', async () => {
    NETWORKS_STAND_IN.length = 0
    const { db, dev } = await seeded('token-alpenglow')
    const at = page(state('token-alpenglow').route, dev) as unknown as { type: unknown; props: Record<string, unknown> }
    expect(at.type).toBe(TokenScreen)
    expect(at.props).toMatchObject({ chain: CHAIN, safe: WALLET, token: 'native', on: 42161 })
    expect((await readToken(db, await readCtx(db, 42161), WALLET, null, { symbol: 'ETH', decimals: 18 })).balance).toBe(parseEther('0.25'))
    expect(coinOf(42161, null)).toBe('coingecko:ethereum')
    expect((await quotesFor(db, 42161))?.usd['coingecko:ethereum']).toBeGreaterThan(0)
  })

  it('token-stable-week (Max, 15 Dec): the team Safe’s USDC over 1W, a stablecoin’s tiny moves, each 0.01 % step 3.2 px of the band, its range in words', async () => {
    const { db, dev } = await seeded('token-stable-week')
    const route = state('token-stable-week').route
    // its own route, so the play page's list follows the frame to it
    expect(STATES.filter((s) => s.route === route)).toHaveLength(1)
    const at = page(route, dev) as unknown as { type: unknown; props: Record<string, unknown> }
    expect(at.type).toBe(TokenScreen)
    expect(at.props).toMatchObject({ chain: CHAIN, safe: SAFE, token: USDC })
    expect(await rangeSetting(db)).toBe('1w')
    const series = rangeRidgeOf(CHAIN, [oneOf(USDC)], (await quotesFor(db, CHAIN))!, '1w')!
    expect(series).toEqual([1.0001, 0.9999, 0.9997, 0.9999, 1.0001, 0.9998, 0.9997, 0.9999])
    expect(rangeUsdText(series)).toEqual({ lo: '0.9997', hi: '1.0001' })
    // the lowest on the foot, each step 6.7 % of the 48 px band up: 3.2 px
    expect(ridgeShape(series, TOKEN_BAND)!.map((p) => p.y)).toEqual([73.2, 86.6, 100, 86.6, 73.2, 93.3, 100, 86.6])
  })

  it('networks-token-other and networks-token-safe: the page on the Home on Ethereum, the token read on Arbitrum One, Send on there', async () => {
    for (const [id, safe, held] of [
      ['networks-token-other', WALLET, 1_000_000000n],
      ['networks-token-safe', SAFE, 500_000000n],
    ] as const) {
      NETWORKS_STAND_IN.length = 0
      const { db, dev } = await seeded(id)
      const at = page(state(id).route, dev) as unknown as { type: unknown; props: Record<string, unknown> }
      expect(at.type, id).toBe(TokenScreen)
      expect(at.props, id).toMatchObject({ chain: CHAIN, safe, token: L2_TOKENS[42161].usdc, on: 42161 })
      expect((await readToken(db, await readCtx(db, 42161), safe, L2_TOKENS[42161].usdc, { symbol: 'USDC', decimals: 6 })).balance, id).toBe(held)
      // nothing kept before the page: it reads the Safe on Arbitrum One through its stand-in, as on
      // the build's own networks
      expect(keptSend(dev, 42161, safe), id).toBeUndefined()
    }
  })

  it('a token’s page on Arbitrum One reads Send’s state there itself: your wallet’s on before it exists there; the team Safe’s off, your signer not on Arbitrum One', async () => {
    for (const [id, safe, why] of [
      ['networks-token-other', WALLET, null],
      ['networks-token-safe', SAFE, SEND_OFF.unavailable],
    ] as const) {
      NETWORKS_STAND_IN.length = 0
      const { env, dev } = await seeded(id)
      const v = await adminSafeView(env, dev, 42161, safe)
      expect([v.toCreate ?? false, v.problem], id).toEqual(safe === WALLET ? [true, null] : [false, 'Your Winterlock signer isn’t on Arbitrum One yet: join a Safe there first.'])
      expect(noteSend(dev, 42161, safe, v), id).toBe(why)
      expect(keptSend(dev, 42161, safe), id).toBe(why)
    }
  })

  it('networks-send-review-other: Review on Arbitrum One reads it through its stand-in, as every read of the review does, never “disabled in this build”; your wallet created there first', async () => {
    const { w, db, env, dev } = await seeded('networks-send-review-other')
    expect(state('networks-send-review-other').then).toBeTypeOf('function')
    expect(page(state('networks-send-review-other').route, dev) as unknown).toMatchObject({ props: { chain: 42161, safe: WALLET, token: L2_TOKENS[42161].usdc, home: CHAIN } })
    // the review's reads, in its order (screens/send.tsx, next): the network, the token, the call, the Safe
    const ctx = await ctxFor(db, 42161)
    expect(ctx.chain.id).toBe(42161)
    const r = reviewTransfer(DAVE, '0.01', L2_TOKENS[42161].usdc, await tokenInfo(ctx, L2_TOKENS[42161].usdc, { db }))
    expect([r.token, r.amount]).toEqual([L2_TOKENS[42161].usdc, 10_000n])
    expect(await checkRecipient(env, ctx, { chain: 42161, safe: WALLET, owner: OWNER, to: DAVE, token: r.token })).toMatchObject({ to: DAVE, contract: false })
    expect(await safeCallFails(ctx, WALLET, transferCall(r))).toBeNull()
    expect(await adminSafeView(env, dev, 42161, WALLET)).toMatchObject({ toCreate: true, problem: null, isOwner: true })
    // read on Arbitrum One's stand-in, never on the play page's chain
    expect(w.arb.chain.methods()).toContain('eth_getCode')
    expect(shownName(42161)).toBe('Arbitrum One')
  })

  it('networks-send-review: the form on the play page’s chain, named Ethereum, reviewed', async () => {
    const { dev } = await seeded('networks-send-review')
    expect(state('networks-send-review').then).toBeTypeOf('function')
    expect(page(state('networks-send-review').route, dev) as unknown).toMatchObject({ props: { chain: CHAIN, token: null, from: 'list' } })
    expect(shownName(CHAIN)).toBe('Ethereum')
  })
})

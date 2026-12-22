import { safeView } from '../src/lib/safe-view'
// The play page's states (src/play/states.ts), in Node: each seeds, and the app's reads give what its
// screen is for. The stand-in core (src/play/core.ts) answers in place of the WebAssembly.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { formatUnits, getAddress, parseEther, toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { joinedSafes } from '../src/lib/safe-list'
import { addressBook } from '../src/lib/recipients'
import { partyEnsNames, partyName, readActivity } from '../src/lib/activity'
import { quoteCall } from '../src/lib/safe-quote'
import { simulate } from '../src/lib/balance-changes'
import { ctxFor } from '../src/lib/chain'
import type { SiteTx } from '../src/lib/flat-dapps'
import { sendCallsWant } from '../src/lib/batch'
import { ensName } from '../src/lib/ens'
import { heldTokens, knownHoldings, seenTokens } from '../src/lib/held-tokens'
import { chainOffer } from '../src/lib/relayer'
import { ERC20_ABI } from '../src/lib/safe'
import { currentSafe } from '../src/lib/current'
import { answer, asks, reject } from '../src/lib/dapp-ext'
import { getSafeAccount, openDb } from '../src/lib/db'
import { collect, queue } from '../src/lib/flows'
import { checkSafeSigners } from '../src/lib/safe-check'
import { sortedHosts } from '../src/lib/warnlist-bundled'
import { installPanel } from '../src/play/chrome'
import { LONG_SITE, MAINNETS, PAY_BOB_AND_CAROL, STATES } from '../src/play/states'
// the site bar's states (#181): imported apart, to keep the lines above as they were
import { REAL_ICONS, UNISWAP, activeTabAt } from '../src/play/chrome'
import { sites } from '../src/lib/dapp-ext'
import { activeIcon, activeSite, startSiteHere } from '../src/lib/site-here'
import { connectNetworks } from '../src/lib/site-chains'
import { barAccount } from '../src/screens/site-bar'
import { ALL_SIGN_SAFE, BOB, CAROL, CHAIN, DAVE, EXCHANGE, FROST, OWNER, PAYEE, PROPOSER, PROPOSER_SENT, SAFE, SITE, SITE_CONTRACT, THIRD_OWNER, USDC, USDT, WAITING_HASH, WAITING_USDC_HASH, WALLET, WETH, network, standIns } from '../src/play/world'
import { type Asset, HOURS, balanceChangeOf, changeText, coinOf, emptyRows, hourRidgeOf, oneOf, pricedTokens, quotesFor, rangeRidgeOf, ridgeOf, totalOf } from '../src/lib/prices'
import { checkWords } from '../src/screens/safe-check'
import { listedCounts } from '../src/lib/queue-view'
// the hidden tokens' and the notifications' states (#171, #172): imported apart, as the site bar's
import { browserAllows, toolbar } from '../src/play/chrome'
import { SHIB, SPAM } from '../src/play/world'
// the team Safe's history at a given hour: imported apart, as the site bar's
import { history } from '../src/play/world'
import { posterUnits } from '../src/lib/amounts'
import { knownTokens, readLabel, sortedHoldings } from '../src/lib/held-tokens'
import { countedAssets, placeOf, spamSigns } from '../src/lib/hidden-tokens'
import { SAFE_SERVICE_ID, serviceOn } from '../src/lib/services'
import { askNotifications, notifyOn, setNotify } from '../src/lib/waiting-badge'
// a site's own request in the bar's steps (#261): imported apart, as the site bar's
import { ASKED_NETWORK } from '../src/play/states'
import { barChoices } from '../src/screens/site-bar'
import { backgroundKept } from './helpers'
// Send through the catalog's port (play/catalog-send.tsx): imported apart, as the site bar's
import type { Address } from 'viem'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import { usdOf } from '../src/lib/prices'
import { joinedOwn, needsHold } from '../src/lib/recipients'
import { SENT_WAIT_MS, catalogPort } from '../src/play/catalog-send'
// a shared Safe's send beside the wallet's (Q300): imported apart, as the lines above
import { STEP_MS, TEAM_STAND_IN_KEY, TX_ACTS, standInActs } from '../src/play/catalog-send'
import { FeeMovedError, TEAM_TEXTS } from '../src/lib/team-send'
import { ADD_OWNER_HASH } from '../src/play/states'
import { POST_TEXTS } from '../src/lib/queues'
import { Refused } from '../src/lib/keylog'
import { RESULT_TEXTS } from '../src/screens/send-result'
import { setting } from '../src/lib/db'
import { listingHash } from '../src/lib/flows'
import { queuesFor, transaction } from '../src/lib/queues'
import { decode, fromService, mostPaid } from '../src/lib/safe'
import { sendable } from '../src/screens/transaction'
import { LOOKS_LIKE_BOB } from '../src/play/states'
import { sendRoute } from '../src/screens/send'
// Send's fee options, a design option: imported apart, as the lines above
import { catalogFees } from '../src/play/catalog-fees'
// the wallet's "needs more ETH" (Q323): imported apart, as the lines above
import { LowEth } from '../src/lib/flat-relay'
import { LOW_ETH_SAMPLE, SITE_ASK } from '../src/play/states'
// the flat wallet's token page (#328): imported apart, as the lines above
import { listedToken } from '../src/lib/flat-tokens'
import { FLAT_TOKEN } from '../src/play/states'

afterEach(() => vi.unstubAllGlobals())

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  const env = { db, core: w.core }
  return { w, db, env, dev: (await getSafeAccount(db))! }
}

describe('play states', () => {
  it('every state has its own id', () => {
    expect(new Set(STATES.map((s) => s.id)).size).toBe(STATES.length)
  })

  it('home: the team Safe lists this owner, with its two transfers waiting', async () => {
    const { env, dev } = await seeded('home')
    const v = await safeView(env, dev, CHAIN, SAFE)
    expect({ owner: v.isOwner, problem: v.problem, nonce: v.state.nonce }).toEqual({ owner: true, problem: null, nonce: 3 })
    const q = await queue(env, dev, CHAIN, SAFE, v.state.nonce)
    expect(q.items.map((i) => [i.hash, i.confirmations, i.hashOk])).toEqual([
      [WAITING_HASH, 1, true],
      [WAITING_USDC_HASH, 1, true],
    ])
  })

  it('queue-unchecked: the 0.25 ETH to Bob lists a second vote, a contract’s signature the RPC endpoint couldn’t check: it doesn’t count, and the waiting list says so', async () => {
    const { env, dev } = await seeded('queue-unchecked')
    expect(STATES.find((s) => s.id === 'queue-unchecked')!.route).toBe(`/safe/${CHAIN}/${SAFE}/waiting`)
    const v = await safeView(env, dev, CHAIN, SAFE)
    const q = await queue(env, dev, CHAIN, SAFE, v.state.nonce)
    const bob = q.items.find((i) => i.hash === WAITING_HASH)!
    expect([bob.confirmations, bob.notCounted, bob.hashOk]).toEqual([1, 1, true])
    expect(listedCounts(bob.signatures)).toEqual({ invalid: 0, forged: 0, duplicate: 0, unchecked: 1 })
    expect(STATES.find((s) => s.id === 'queue-unchecked')!.label).toContain('“The queue lists a signature for it that your RPC endpoint couldn’t check.”')
  })

  it('home: the team Safe holds USDC and WETH beside its ETH; Bob and Carol have ENS names', async () => {
    const { env } = await seeded('home')
    const ctx = await ctxFor(env.db, CHAIN)
    expect((await chainOffer(env.db, CHAIN)).usdc).toBe(USDC)
    const usdc = await ctx.client.readContract({ address: USDC, abi: ERC20_ABI, functionName: 'balanceOf', args: [SAFE] })
    expect(usdc).toBe(2480_000000n)
    const held = await knownHoldings(env.db, ctx, SAFE, [USDC])
    expect(held.map((h) => [h.token, h.symbol, h.balance])).toEqual([[WETH, 'WETH', parseEther('0.75')]])
    expect([await ensName(ctx, BOB), await ensName(ctx, CAROL), await ensName(ctx, SAFE)]).toEqual(['bob.eth', 'carol.eth', null])
  })

  it('batch: the site’s calls to pay Bob and Carol together are taken for its batch', async () => {
    const { env } = await seeded('batch')
    const want = await sendCallsWant(env.db, SITE, { chain: CHAIN, safe: SAFE }, [PAY_BOB_AND_CAROL])
    expect(want.calls.map((c) => [c.to, c.value])).toEqual([
      [BOB, parseEther('0.001')],
      [CAROL, parseEther('0.002')],
    ])
  })

  it('wallet: the Winterlock Wallet, funded, to be created', async () => {
    const { env, dev } = await seeded('wallet')
    const v = await safeView(env, dev, CHAIN, WALLET)
    expect({ toCreate: v.toCreate, balance: v.balance }).toEqual({ toCreate: true, balance: parseEther('0.3') })
  })

  it('waiting and receive: the screens of Safes the member has, the first chosen as the home’s', async () => {
    for (const [id, safe] of [['waiting', SAFE], ['receive', WALLET]] as const) {
      const { env } = await seeded(id)
      const route = STATES.find((s) => s.id === id)!.route
      expect(route.startsWith(`/safe/${CHAIN}/${safe}/`)).toBe(true)
      const chosen = await currentSafe(env.db, await joinedSafes(env.db))
      expect(chosen?.safe.toLowerCase()).toBe(safe.toLowerCase())
    }
  })

  it('sign: the team Safe’s transfer has one of its two signatures, not this browser’s', async () => {
    const { env, dev } = await seeded('sign')
    expect(STATES.find((s) => s.id === 'sign')!.route).toBe(`/safe/${CHAIN}/${SAFE}/tx/${WAITING_HASH}`)
    const c = await collect(env, CHAIN, SAFE, WAITING_HASH)
    expect({ sigs: c.sigs.length, threshold: c.threshold, mine: c.sigs.some((x) => x.owner.toLowerCase() === dev.owner.toLowerCase()) }).toEqual({ sigs: 1, threshold: 2, mine: false })
  })

  it('move-in: the Winterlock Wallet’s address, the wallet chosen', async () => {
    const { env } = await seeded('move-in')
    expect(STATES.find((s) => s.id === 'move-in')!.route).toBe(`/safe/${CHAIN}/${WALLET}/receive/move`)
    expect((await currentSafe(env.db, await joinedSafes(env.db)))?.safe.toLowerCase()).toBe(WALLET.toLowerCase())
  })

  it('check: the connected site’s transaction waits for the member, and is quoted', async () => {
    const { env, dev } = await seeded('check')
    const call = { to: PAYEE, value: parseEther('0.05'), data: '0x' } as const
    answer(env, dev, SITE, 7, 'eth_sendTransaction', [{ from: SAFE, to: PAYEE, value: toHex(call.value) }]).catch(() => {})
    await vi.waitFor(() => expect(asks().map((a) => a.want.kind)).toEqual(['tx']))
    reject(asks()[0])
    // the next nonce after the transfers waiting at 3 and 4
    expect((await quoteCall(env, CHAIN, SAFE, call)).tx.nonce).toBe(5n)
  })

  it('activity: the team Safe’s history at Safe’s service, newest first, its parties by name: 0.5 ETH from Carol, 0.2 ETH from the Winterlock Wallet, a site’s call that failed, 1,500 FROST from dave.eth, 200 USDC to Bob, your signer added', async () => {
    const { db } = await seeded('activity')
    expect(STATES.find((s) => s.id === 'activity')!.route).toBe(`/safe/${CHAIN}/${SAFE}/activity`)
    const p = await readActivity(db, CHAIN, SAFE)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map((e) => [e.kind, e.party, e.amount ? `${e.amount.value} ${e.amount.symbol}` : null, e.ok])).toEqual([
      ['received', CAROL, `${parseEther('0.5')} ETH`, true],
      ['received', WALLET, `${parseEther('0.2')} ETH`, true],
      ['call', SITE_CONTRACT, `${parseEther('0.02')} ETH`, false],
      // the service gives no details of FROST: its symbol and decimals are the chain's
      ['received', DAVE, `${parseEther('1500')} FROST`, true],
      ['sent', BOB, '200000000 USDC', true],
      ['signers', OWNER, null, true],
    ])
    expect(p.next).toBeNull()
    // the names over them, as the screen reads them (screens/activity.tsx)
    const accounts = (await joinedSafes(db)).filter((s) => s.chain === CHAIN)
    const book = new Map((await addressBook(db)).map((e) => [e.address.toLowerCase(), e.name]))
    const ens = await partyEnsNames(await ctxFor(db, CHAIN), p.entries.flatMap((e) => (e.party ? [e.party] : [])), accounts, book)
    expect(p.entries.map((e) => e.party && partyName(e.party, accounts, book, ens))).toEqual([
      { name: 'Carol', from: 'book' },
      { name: 'Winterlock Wallet', from: 'account' },
      null,
      { name: 'dave.eth', from: 'ens' },
      { name: 'Bob', from: 'book' },
      null,
    ])
  })

  it('activity early in the day: today’s two entries, set a minute ago before 09:41, keep their order', async () => {
    for (const [h, m] of [[0, 5], [8, 19], [9, 40]]) {
      const { w, db } = await seeded('home')
      const now = new Date()
      now.setHours(h, m, 0, 0)
      history(w, now.getTime())
      const p = await readActivity(db, CHAIN, SAFE)
      if (p.status !== 'ok') throw new Error(p.status)
      expect(p.entries.slice(0, 3).map((e) => e.party)).toEqual([CAROL, WALLET, SITE_CONTRACT])
    }
  })

  it('activity-swap: a swap through the site from the Winterlock Wallet, the ETH it paid and the USDC that came back', async () => {
    const { db, env, dev } = await seeded('activity-swap')
    expect(STATES.find((s) => s.id === 'activity-swap')!.route).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
    expect((await safeView(env, dev, CHAIN, WALLET)).state.nonce).toBe(2)
    const p = await readActivity(db, CHAIN, WALLET)
    if (p.status !== 'ok') throw new Error(p.status)
    const swap = p.entries[0]
    expect([swap.kind, swap.party, swap.amount && `${swap.amount.value} ${swap.amount.symbol}`, swap.moved?.map((m) => `${m.way} ${m.value} ${m.symbol}`)]).toEqual([
      'call',
      SITE_CONTRACT,
      `${parseEther('0.05')} ETH`,
      ['in 160120000 USDC'],
    ])
    expect(p.entries).toHaveLength(8)
  })

  it('safe-check-unknown: the second team Safe, 3 of 3, read through the check: the required contract cannot be classified', async () => {
    const { db } = await seeded('safe-check-unknown')
    expect(STATES.find((s) => s.id === 'safe-check-unknown')!.route).toBe(`/safe/${CHAIN}/${ALL_SIGN_SAFE}/check`)
    const r = await checkSafeSigners(CHAIN, ALL_SIGN_SAFE, { db, you: OWNER })
    expect({ threshold: r.threshold, signers: r.signers.map((s) => [s.address, s.kind, 'signed' in s ? s.signed.state : null]) }).toEqual({
      threshold: 3,
      signers: [
        [OWNER, 'contract', null],
        [PROPOSER.address, 'key', 'sent'],
        [THIRD_OWNER, 'key', 'not-known'],
      ],
    })
    expect(r.signers[1]).toMatchObject({ signed: { transactions: PROPOSER_SENT } })
    expect(r.verdict).toEqual({ kind: 'cannot-tell', reasons: ['unknown-owners'] })
    expect(r.wayForward?.raiseThreshold).toBeNull()
    // the third owner sent nothing, so Safe's service was asked, and holds nothing of it
    expect(r.serviceHistory).toEqual({ state: 'read', complete: true })
    const words = checkWords(r, { you: OWNER })
    expect(words.verdict.title).toBe('Can’t tell')
  })

  it('home and wallet: a test network, no prices asked', async () => {
    for (const id of ['home', 'wallet']) {
      const { db, w } = await seeded(id)
      expect(await quotesFor(db, CHAIN)).toBeNull()
      expect(w.prices.asked).toEqual([])
    }
  })

  /** What the Winterlock Wallet holds, as Home values it. */
  async function walletAssets(db: IDBDatabase): Promise<Asset[]> {
    const ctx = await ctxFor(db, CHAIN)
    const usdc = await ctx.client.readContract({ address: USDC, abi: ERC20_ABI, functionName: 'balanceOf', args: [WALLET] })
    const held = await knownHoldings(db, ctx, WALLET, [USDC])
    return [{ token: null, symbol: 'ETH', decimals: 18, balance: await ctx.client.getBalance({ address: WALLET }) }, { token: USDC, symbol: 'USDC', decimals: 6, balance: usdc }, ...held]
  }

  it('home-empty: a new wallet that holds nothing, priced as on mainnet: ETH, USDT and USDC at $0, no change, a flat ridge', async () => {
    const { db, env, dev, w } = await seeded('home-empty')
    const v = await safeView(env, dev, CHAIN, WALLET)
    expect({ toCreate: v.toCreate, balance: v.balance }).toEqual({ toCreate: true, balance: 0n })
    expect(await joinedSafes(db).then((s) => s.map((x) => x.safe))).toEqual([WALLET])
    expect(emptyRows(CHAIN, USDC).map((t) => [t.symbol, t.token])).toEqual([
      ['USDT', USDT],
      ['USDC', USDC],
    ])
    const q = (await quotesFor(db, CHAIN))!
    const assets = await walletAssets(db)
    expect(assets.map((a) => a.balance)).toEqual([0n, 0n])
    expect(totalOf(CHAIN, assets, q)).toEqual({ usd: 0, left: [] })
    expect(balanceChangeOf(CHAIN, assets, q)).toBeNull()
    expect(ridgeOf(CHAIN, assets, q)).toBeNull()
    expect(hourRidgeOf(CHAIN, assets, q)).toBeNull()
    // the fixed list only
    expect(w.prices.asked).toHaveLength(4)
    for (const u of w.prices.asked) expect(u).not.toMatch(/0x/i)
  })

  it('home-funded: funds just in, a total in dollars, up on the day, a ridge of 31 points', async () => {
    const { db } = await seeded('home-funded')
    const q = (await quotesFor(db, CHAIN))!
    const assets = await walletAssets(db)
    expect(assets.map((a) => [a.symbol, a.balance])).toEqual([
      ['ETH', parseEther('0.3')],
      ['USDC', 120_000000n],
      ['WETH', parseEther('0.05')],
    ])
    const t = totalOf(CHAIN, assets, q)
    expect(t.usd).toBeCloseTo(0.3 * 3214.37 + 120 * 0.9999 + 0.05 * 3213.91, 6)
    expect(t.left).toEqual([])
    expect(changeText(balanceChangeOf(CHAIN, assets, q)!).sign).toBe('up')
    expect(ridgeOf(CHAIN, assets, q)).toHaveLength(31)
    expect(hourRidgeOf(CHAIN, assets, q)).toHaveLength(HOURS + 1)
  })

  it('home-week: the wallet created a week ago, a token without a price left out of the total, a week of Activity', async () => {
    const { db, env, dev } = await seeded('home-week')
    const v = await safeView(env, dev, CHAIN, WALLET)
    expect({ toCreate: v.toCreate, owner: v.isOwner, problem: v.problem, nonce: v.state.nonce, balance: v.balance }).toEqual({ toCreate: undefined, owner: true, problem: null, nonce: 1, balance: parseEther('0.42') })
    const q = (await quotesFor(db, CHAIN))!
    const assets = await walletAssets(db)
    expect(assets.map((a) => [a.symbol, a.balance])).toEqual([
      ['ETH', parseEther('0.42')],
      ['USDC', 320_000000n],
      ['FROST', parseEther('1500')],
      ['WETH', parseEther('0.05')],
    ])
    expect(assets[2].token).toBe(FROST)
    expect(totalOf(CHAIN, assets, q).left).toEqual(['FROST'])
    expect(ridgeOf(CHAIN, assets, q)).toHaveLength(31)
    // the 24 hours a point an hour, ending near now's value
    const day = hourRidgeOf(CHAIN, assets, q)!
    expect(day).toHaveLength(HOURS + 1)
    expect(Math.abs(day[HOURS] - day[HOURS - 1]) / day[HOURS]).toBeLessThan(0.01)
    const p = await readActivity(db, CHAIN, WALLET)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.map((e) => [e.kind, e.party, e.amount ? `${e.amount.value} ${e.amount.symbol}` : null])).toEqual([
      ['received', CAROL, `${parseEther('0.2')} ETH`],
      ['received', BOB, '200000000 USDC'],
      ['received', SITE_CONTRACT, `${parseEther('1500')} FROST`],
      ['sent', BOB, `${parseEther('0.08')} ETH`],
      ['received', CAROL, `${parseEther('0.05')} WETH`],
      ['received', CAROL, '120000000 USDC'],
      ['received', CAROL, `${parseEther('0.3')} ETH`],
    ])
  })

  it('token-usdc, token-eth and token-unpriced: a token’s page on the week’s wallet, opened from its row on Home', async () => {
    const ids = ['token-usdc', 'token-eth', 'token-unpriced']
    expect(ids.map((id) => STATES.find((s) => s.id === id)!.route)).toEqual([`/safe/${CHAIN}/${WALLET}/token/${USDC}`, `/safe/${CHAIN}/${WALLET}/token/native`, `/safe/${CHAIN}/${WALLET}/token/${FROST}`])
    // each its own route, so the play page's list follows the frame to it
    for (const id of ids) expect(STATES.filter((s) => s.route === STATES.find((x) => x.id === id)!.route)).toHaveLength(1)
    // what each page reads: the amount held, at the chain's RPC, and the prices Home reads
    const { db, w } = await seeded('token-usdc')
    const ctx = await ctxFor(db, CHAIN)
    expect(await ctx.client.readContract({ address: USDC, abi: ERC20_ABI, functionName: 'balanceOf', args: [WALLET] })).toBe(320_000000n)
    expect(await ctx.client.getBalance({ address: WALLET })).toBe(parseEther('0.42'))
    expect(await ctx.client.readContract({ address: FROST, abi: ERC20_ABI, functionName: 'balanceOf', args: [WALLET] })).toBe(parseEther('1500'))
    const q = (await quotesFor(db, CHAIN))!
    // USDC and ETH priced; FROST not
    expect([coinOf(CHAIN, USDC), coinOf(CHAIN, null), coinOf(CHAIN, FROST)]).toEqual(['coingecko:usd-coin', 'coingecko:ethereum', null])
    expect(rangeRidgeOf(CHAIN, [oneOf(null)], q, '24h')).toHaveLength(HOURS + 1)
    expect(rangeRidgeOf(CHAIN, [oneOf(USDC)], q, '1m')).toHaveLength(31)
    expect(w.prices.asked).toHaveLength(4)
  })

  it('flat-token-usdc and flat-token-unlisted: the flat wallet’s token page, as the tester build and the test networks’ build show it', async () => {
    try {
      const ids = ['flat-token-usdc', 'flat-token-unlisted']
      expect(ids.map((id) => STATES.find((s) => s.id === id)!.route)).toEqual([`/safe/${CHAIN}/${WALLET}/token/${USDC}/${CHAIN}`, `/safe/${CHAIN}/${WALLET}/token/${FROST}/${CHAIN}`])
      // no other state on their routes but the token page's own first read
      for (const id of ids) expect(STATES.filter((s) => s.id !== 'token-loading' && s.route === STATES.find((x) => x.id === id)!.route)).toHaveLength(1)
      // the tester build: Sepolia as Ethereum, USDC priced, and listed, so Send pays it
      const tester = await seeded('flat-token-usdc')
      expect(FLAT_TOKEN.on).toBe(true)
      expect(NETWORKS_STAND_IN.map((n) => [n.chain, n.as])).toEqual([[CHAIN, 1]])
      expect(coinOf(CHAIN, USDC)).toBe('coingecko:usd-coin')
      expect(listedToken(CHAIN, USDC)?.symbol).toBe('USDC')
      const ctx = await ctxFor(tester.db, CHAIN)
      expect(await ctx.client.readContract({ address: USDC, abi: ERC20_ABI, functionName: 'balanceOf', args: [WALLET] })).toBe(320_000000n)
      NETWORKS_STAND_IN.length = 0
      FLAT_TOKEN.on = false
      // the test networks' build: no prices; FROST held and not listed
      const testnet = await seeded('flat-token-unlisted')
      expect(FLAT_TOKEN.on).toBe(true)
      expect([NETWORKS_STAND_IN.length, pricedTokens(CHAIN)]).toEqual([0, []])
      expect(listedToken(CHAIN, FROST)).toBeUndefined()
      const read = await ctxFor(testnet.db, CHAIN)
      expect(await read.client.readContract({ address: FROST, abi: ERC20_ABI, functionName: 'balanceOf', args: [WALLET] })).toBe(parseEther('1500'))
    } finally {
      NETWORKS_STAND_IN.length = 0
      FLAT_TOKEN.on = false
    }
  })

  it('home-usdt: USDT paid in from outside, never seen here, with its value on Home (#143)', async () => {
    for (const id of ['home-usdt']) {
      const { db } = await seeded(id)
      const ctx = await ctxFor(db, CHAIN)
      expect(await seenTokens(db, CHAIN, WALLET)).not.toContain(USDT)
      // The tokens Home lists beside ETH and the relayer's USDC
      const held = await knownHoldings(db, ctx, WALLET, [USDC])
      expect(held.map((h) => [h.token, h.symbol, h.decimals, h.balance])).toEqual([
        [FROST, 'FROST', 18, parseEther('1500')],
        [WETH, 'WETH', 18, parseEther('0.05')],
        [USDT, 'USDT', 6, 250_000000n],
      ])
      // every priced token the wallet holds is among them
      const priced = await heldTokens(ctx, WALLET, pricedTokens(CHAIN).flatMap((t) => (t.token ? [t.token] : [])), [USDC])
      expect(priced.map((h) => h.symbol)).toEqual(['USDT', 'WETH'])
      expect(held).toEqual(expect.arrayContaining(priced))
    }
    const { db } = await seeded('home-usdt')
    const q = (await quotesFor(db, CHAIN))!
    const t = totalOf(CHAIN, await walletAssets(db), q)
    expect(t.usd).toBeCloseTo(0.42 * 3214.37 + 320 * 0.9999 + 0.05 * 3213.91 + 250 * 1.0002, 6)
    expect(t.left).toEqual(['FROST'])
    const p = await readActivity(db, CHAIN, WALLET)
    if (p.status !== 'ok') throw new Error(p.status)
    expect([p.entries[0].kind, p.entries[0].party, p.entries[0].amount && `${p.entries[0].amount.value} ${p.entries[0].amount.symbol}`]).toEqual(['received', EXCHANGE, '250000000 USDT'])
  })

  it('site-bar-*: the week’s wallet on Home and Treasury beside it, Uniswap (or the long host) in the active tab of the stand-in’s window with the favicon it serves, connected to the wallet, to Treasury or not at all, a build of mainnets’ networks; the connect steps and Details opened by taps (#181)', async () => {
    type Want = [string, string | null, string | null, boolean, number]
    const want: Record<string, Want> = {
      'site-bar-connected': [UNISWAP, WALLET, 'Winterlock Wallet', false, 0],
      'site-bar-details': [UNISWAP, WALLET, 'Winterlock Wallet', false, 1],
      'site-bar-details-choose': [UNISWAP, WALLET, 'Winterlock Wallet', false, 2],
      'site-bar-other': [UNISWAP, SAFE, 'Safe: Treasury', false, 1],
      'site-bar-connect': [UNISWAP, null, null, false, 0],
      'site-bar-connect-wallet': [UNISWAP, null, null, false, 1],
      'site-bar-connect-network': [UNISWAP, null, null, true, 2],
      'site-bar-connect-gets': [UNISWAP, null, null, true, 3],
      'site-bar-connect-safe': [UNISWAP, null, null, false, 3],
      'site-bar-long': [LONG_SITE, WALLET, 'Winterlock Wallet', false, 0],
      'site-bar-long-full': [LONG_SITE, WALLET, 'Winterlock Wallet', false, 1],
    }
    expect(STATES.filter((s) => s.id.startsWith('site-bar')).map((s) => s.id)).toEqual(Object.keys(want))
    for (const [id, [origin, safe, name, mainnets, taps]] of Object.entries(want)) {
      // on Home, which many states share, so the play page's list stays on the state (notes.ts, follow)
      const state = STATES.find((s) => s.id === id)!
      expect(state.route, id).toBe('/')
      expect(!!state.then, id).toBe(taps > 0)
      const { db, dev } = await seeded(id)
      // a build of mainnets' networks in place of Sepolia, Base not among them (Q112)
      expect(connectNetworks(), id).toEqual(mainnets ? MAINNETS : [CHAIN])
      // Treasury beside the wallet, so the wallet step has two to choose from
      expect((await joinedSafes(db)).find((s) => s.safe.toLowerCase() === SAFE.toLowerCase())?.name, id).toBe('Treasury')
      const list = await sites(db)
      expect(list.map((s) => [s.origin, s.chain, s.safe]), id).toEqual(safe ? [[origin, CHAIN, safe]] : [])
      // Home shows the wallet; the site's account is it, or Treasury beside it
      const chosen = await currentSafe(db, await joinedSafes(db))
      expect(chosen, id).toEqual({ chain: CHAIN, safe: WALLET })
      if (safe) {
        const named = (await joinedSafes(db)).find((s) => s.safe.toLowerCase() === safe.toLowerCase())?.name
        const bar = barAccount(list[0], getAddress(dev.owner), named)
        expect([bar.name, bar.network], id).toEqual([name, 'Sepolia'])
      }
      // the stand-in's active tab says where it is when the panel asks (src/play/chrome.ts): the long
      // host's favicon a data: URL, as Firefox gives one; Uniswap's tab none, as Chrome's, so the
      // panel asks the favicon cache, which the stand-in answers with the favicon Uniswap serves
      for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
      vi.stubGlobal('location', { protocol: 'chrome-extension:', hash: '#/', href: 'http://localhost:5191/?state=x' })
      installPanel(null)
      const stop = await startSiteHere()
      await vi.waitFor(() => expect(activeSite(), id).toBe(origin))
      if (origin === UNISWAP) expect(activeIcon(), id).toBe('https://cdn.app.uniswap.org/favicon.png')
      else expect(activeIcon(), id).toMatch(/^data:image\/svg\+xml,/)
      stop()
      vi.unstubAllGlobals()
    }
    // Uniswap's favicon is the one its page names, loaded from its CDN at run time: no copy of it in
    // the repository
    expect(REAL_ICONS).toEqual({ [UNISWAP]: 'https://cdn.app.uniswap.org/favicon.png' })
    // the long host takes more than two lines of the bar's room at 320 and 360 px, so the bar cuts it
    expect(new URL(LONG_SITE).host.length).toBeGreaterThan(50)
    // a state that stands no site in a tab: the stand-in's window has none
    activeTabAt(null)
    for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
    vi.stubGlobal('location', { protocol: 'chrome-extension:', hash: '#/' })
    installPanel(null)
    const stop = await startSiteHere()
    await new Promise((r) => setTimeout(r, 20))
    expect(activeSite()).toBeNull()
    stop()
  })

  it('site-ask-*: a site’s own request to connect in the bar’s steps, from the stand-in’s active tab, nothing connected; each step by taps; Arbitrum Sepolia asked for, which Treasury isn’t on (#261)', async () => {
    const want: Record<string, [string, number[]]> = {
      'site-ask-wallet': [UNISWAP, [CHAIN]],
      'site-ask-network': [UNISWAP, MAINNETS],
      'site-ask-gets': [UNISWAP, MAINNETS],
      'site-ask-other-network': [UNISWAP, [CHAIN, ASKED_NETWORK]],
      'site-ask-long': [LONG_SITE, [CHAIN]],
    }
    expect(STATES.filter((s) => s.id.startsWith('site-ask')).map((s) => s.id)).toEqual(Object.keys(want))
    for (const [id, [origin, networks]] of Object.entries(want)) {
      const state = STATES.find((s) => s.id === id)!
      expect([state.route, !!state.then], id).toEqual(['/', true])
      const { db, dev } = await seeded(id)
      expect(connectNetworks(), id).toEqual(networks)
      expect(await sites(db), id).toEqual([])
      const choices = barChoices(await joinedSafes(db), getAddress(dev.owner), connectNetworks())
      // the wallet on each network offered; Treasury on Sepolia alone, so not where only mainnets are
      expect(choices.map((c) => [c.safe, c.chains]), id).toEqual([[WALLET, networks], ...(networks.includes(CHAIN) ? [[getAddress(SAFE), [CHAIN]]] : [])])
      for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
      vi.stubGlobal('location', { protocol: 'chrome-extension:', hash: '#/', href: 'http://localhost:5191/?state=x' })
      installPanel(null)
      const stop = await startSiteHere()
      await vi.waitFor(() => expect(activeSite(), id).toBe(origin))
      stop()
      vi.unstubAllGlobals()
    }
    activeTabAt(null)
  })

  /** The week's total in dollars: 0.42 ETH, 320 USDC and 0.05 WETH (FROST has no price). */
  const WEEK_USD = 0.42 * 3214.37 + 320 * 0.9999 + 0.05 * 3213.91

  it('home-spam and token-spam: three tokens sent unasked that look like spam, under “Other tokens” and out of the balance; FROST stays in the list (#171)', async () => {
    expect(STATES.find((s) => s.id === 'home-spam')!.route).toBe('/')
    const route = `/safe/${CHAIN}/${WALLET}/token/${SPAM.visit}`
    expect(STATES.find((s) => s.id === 'token-spam')!.route).toBe(route)
    // its own route, so the play page's list follows the frame to it
    expect(STATES.filter((s) => s.route === route)).toHaveLength(1)
    for (const id of ['home-spam', 'token-spam']) {
      const { db } = await seeded(id)
      const ctx = await ctxFor(db, CHAIN)
      // Home's tokens beside ETH and the relayer's USDC (safe-home.tsx), by where it lists them
      const s = await sortedHoldings(db, ctx, WALLET, [USDC])
      expect(s.main.map((h) => [h.token, h.symbol]), id).toEqual([
        [FROST, 'FROST'],
        [WETH, 'WETH'],
      ])
      expect(s.other.map((h) => [h.token, h.symbol, h.decimals, h.balance, h.own, spamSigns(CHAIN, h)]), id).toEqual([
        [SPAM.visit, 'tokens', 18, parseEther('8888'), 'Visit claim-xyz.com', ['symbol', 'link']],
        [SPAM.usdt, 'tokens', 6, 5000_000000n, 'USD\u0422', ['symbol']],
        [SPAM.airdrop, 'AIRDROP', 0, 1000n, undefined, ['decimals']],
      ])
      expect(s.hidden, id).toEqual([])
      // the balance in dollars counts the list's tokens only: the week's
      const q = (await quotesFor(db, CHAIN))!
      expect(totalOf(CHAIN, countedAssets(parseEther('0.42'), 320_000000n, USDC, s.main, s.choice), q).usd, id).toBeCloseTo(WEEK_USD, 6)
      // the token's page: titled "tokens", as its symbol isn't shown; under "Other tokens" on Home
      const label = await readLabel(ctx, SPAM.visit)
      expect(label, id).toEqual({ symbol: undefined, decimals: 18, own: 'Visit claim-xyz.com' })
      const page = { token: SPAM.visit, symbol: 'tokens', decimals: 18, balance: parseEther('8888'), own: label.own }
      expect(placeOf(CHAIN, page, await knownTokens(CHAIN), s.choice), id).toBe('other')
      // Activity lists the three transfers in, after the week's seven
      const p = await readActivity(db, CHAIN, WALLET)
      if (p.status !== 'ok') throw new Error(p.status)
      expect(p.entries, id).toHaveLength(10)
      expect(p.entries.slice(0, 3).map((e) => e.kind), id).toEqual(['received', 'received', 'received'])
    }
  })

  it('home-hidden and token-hidden: the USDT from outside hidden on its page, under “Hidden tokens” and out of the balance (#171)', async () => {
    expect(STATES.find((s) => s.id === 'home-hidden')!.route).toBe('/')
    const route = `/safe/${CHAIN}/${WALLET}/token/${USDT}`
    expect(STATES.find((s) => s.id === 'token-hidden')!.route).toBe(route)
    expect(STATES.filter((s) => s.route === route)).toHaveLength(1)
    for (const id of ['home-hidden', 'token-hidden']) {
      const { db } = await seeded(id)
      const ctx = await ctxFor(db, CHAIN)
      const s = await sortedHoldings(db, ctx, WALLET, [USDC])
      expect(s.choice, id).toEqual({ hidden: [USDT], shown: [] })
      expect(s.main.map((h) => h.symbol), id).toEqual(['FROST', 'WETH'])
      expect(s.hidden.map((h) => [h.token, h.symbol, h.balance]), id).toEqual([[USDT, 'USDT', 250_000000n]])
      expect(s.other, id).toEqual([])
      // the balance without the 250 USDT: the week's
      const q = (await quotesFor(db, CHAIN))!
      expect(totalOf(CHAIN, countedAssets(parseEther('0.42'), 320_000000n, USDC, s.main, s.choice), q).usd, id).toBeCloseTo(WEEK_USD, 6)
      // the token's page: hidden, so "Show this token"
      expect(placeOf(CHAIN, s.hidden[0], await knownTokens(CHAIN), s.choice), id).toBe('hidden')
    }
  })

  it('settings-notify and settings-notify-off: Settings’ notifications, which the stand-in browser allows in the first only; the toolbar icon counts what waits, by the extension’s own background script (#172)', async () => {
    for (const id of ['settings-notify', 'settings-notify-off']) expect(STATES.find((s) => s.id === id)!.route).toBe('/settings')
    /** The play page's stand-in `chrome` (src/play/chrome.ts), with the background script, in a page of the extension's. */
    const onPlay = (id: string) => {
      for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
      vi.stubGlobal('location', { protocol: 'chrome-extension:', host: '127.0.0.1:5191', href: `http://127.0.0.1:5191/?state=${id}`, hash: '#/settings' })
      installPanel(null)
    }
    onPlay('settings-notify')
    const { db, env, dev } = await seeded('settings-notify')
    expect([await serviceOn(db, SAFE_SERVICE_ID), await notifyOn(db)]).toEqual([true, false])
    // the switch turned on (screens/settings.tsx, WaitingSetting): the browser allows it, the background is told
    expect(await askNotifications()).toBe(true)
    await setNotify(db, true)
    expect(await notifyOn(db)).toBe(true)
    await vi.waitFor(async () => expect((await backgroundKept())[`winterlock-waiting:${db.name}`]).toMatchObject({ on: true, notify: true, owner: OWNER.toLowerCase() }))
    // drawn once the background has counted, which the panel doesn't wait for
    await vi.waitFor(() => expect(toolbar).toEqual({ text: '', title: 'Open Winterlock' }))
    // Home's read of the team Safe's queue: its two transfers wait for this browser's signer
    await queue(env, dev, CHAIN, SAFE, (await safeView(env, dev, CHAIN, SAFE)).state.nonce)
    await vi.waitFor(() => expect(toolbar).toEqual({ text: '2', title: 'Open Winterlock: 2 transactions wait for your signature' }))
    // turned off: the permission given back
    await setNotify(db, false)
    expect(await notifyOn(db)).toBe(false)
    // Safe's service off, and the browser refuses as it does in every state but the first
    onPlay('settings-notify-off')
    const off = await seeded('settings-notify-off')
    expect(await serviceOn(off.db, SAFE_SERVICE_ID)).toBe(false)
    expect(await askNotifications()).toBe(false)
    browserAllows(true)
    expect(await askNotifications()).toBe(true)
  })

  it('home-eth-dust, token-dust and token-huge: amounts at the poster’s ends, dust as “< 0.00001” and a whole part of ten digits (#199)', async () => {
    expect(STATES.find((s) => s.id === 'home-eth-dust')!.route).toBe('/')
    for (const [id, route] of [
      ['token-dust', `/safe/${CHAIN}/${SAFE}/token/native`],
      ['token-huge', `/safe/${CHAIN}/${WALLET}/token/${SHIB}`],
    ]) {
      expect(STATES.find((s) => s.id === id)!.route).toBe(route)
      // its own route, so the play page's list follows the frame to it
      expect(STATES.filter((s) => s.route === route)).toHaveLength(1)
    }
    {
      // Home in ETH: a test network, no prices; the wallet created, holding 1 wei
      const { db, env, dev } = await seeded('home-eth-dust')
      const v = await safeView(env, dev, CHAIN, WALLET)
      expect({ toCreate: v.toCreate, balance: v.balance }).toEqual({ toCreate: undefined, balance: 1n })
      expect(await quotesFor(db, CHAIN)).toBeNull()
      expect(posterUnits(v.balance, 18)).toBe('<\u00a00.00001')
    }
    {
      const { db } = await seeded('token-dust')
      const balance = await (await ctxFor(db, CHAIN)).client.getBalance({ address: SAFE })
      expect(formatUnits(balance, 18)).toBe('0.000000000001')
      expect(await quotesFor(db, CHAIN)).toBeNull()
      expect(posterUnits(balance, 18)).toBe('<\u00a00.00001')
    }
    {
      const { db } = await seeded('token-huge')
      const ctx = await ctxFor(db, CHAIN)
      expect(await readLabel(ctx, SHIB)).toEqual({ symbol: 'SHIB', decimals: 18 })
      const balance = await ctx.client.readContract({ address: SHIB, abi: ERC20_ABI, functionName: 'balanceOf', args: [WALLET] })
      expect(posterUnits(balance, 18)).toBe('1,234,567,890')
      // a plain symbol and 18 decimals: Home lists it among its tokens, not under a fold
      expect((await knownHoldings(db, ctx, WALLET, [USDC])).map((h) => h.symbol)).toEqual(['SHIB', 'FROST', 'WETH'])
    }
  })

  it('activity-long: the wallet’s week with long amounts in, 1,234.56 USDC from Carol and 1,234,567,890 SHIB from an exchange (#199)', async () => {
    expect(STATES.find((s) => s.id === 'activity-long')!.route).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
    const { db } = await seeded('activity-long')
    const p = await readActivity(db, CHAIN, WALLET)
    if (p.status !== 'ok') throw new Error(p.status)
    expect(p.entries.slice(0, 2).map((e) => [e.kind, e.party, e.amount ? `${e.amount.value} ${e.amount.symbol}` : null])).toEqual([
      ['received', CAROL, '1234560000 USDC'],
      ['received', EXCHANGE, `${parseEther('1234567890')} SHIB`],
    ])
    // after the week's seven
    expect(p.entries).toHaveLength(9)
  })

  it('phishing: the bundled list names the site', () => {
    const hosts = sortedHosts(readFileSync(new URL('../src/data/phishdestroy.txt', import.meta.url), 'utf8'))
    expect(hosts.has('aave-claim.io')).toBe(true)
  })
})

describe('play states: Send through the catalog’s port (play/catalog-send.tsx)', () => {
  afterEach(() => {
    NETWORKS_STAND_IN.length = 0
  })

  /** The state `id` seeded, and the catalog's port for Send from `safe` on the play page's chain, as
   * the catalog gives it there: the member's own accounts as useJoinedOwn reads them. */
  async function portOf(id: string, safe: Address, chain = CHAIN) {
    const s = await seeded(id)
    const own = joinedOwn(getAddress(s.dev.owner), await joinedSafes(s.db))
    const sent = vi.fn()
    return { ...s, own, sent, port: catalogPort(s.env, { chain, safe, homeChain: CHAIN, owner: getAddress(s.dev.owner), own }, sent) }
  }
  const step = () => {}
  const pick = (safe: Address) => `/safe/${CHAIN}/${safe}/send/pick/native`
  const ROUTES: Record<string, string> = {
    'send-list': `/safe/${CHAIN}/${WALLET}/send`,
    'send-list-team': `/safe/${CHAIN}/${SAFE}/send`,
    'send-amount': pick(WALLET),
    'send-book': pick(WALLET),
    'send-book-naming': pick(WALLET),
    'send-book-saved': pick(WALLET),
    'send-book-contract': pick(WALLET),
    'send-name-ens': pick(WALLET),
    'send-name-offchain': pick(WALLET),
    'send-name-expired': pick(WALLET),
    'send-contract-elsewhere': `/safe/42161/${WALLET}/send/pick/native/home/${CHAIN}`,
    'send-review': pick(WALLET),
    // the review on Ethereum as it opens, "Send when gas is low" unchecked (Q215)
    'send-review-ethereum': pick(WALLET),
    // the same, the box checked: its sentence, the fee's figures marked (Q229)
    'send-review-low-gas': pick(WALLET),
    'send-review-arbitrum': `/safe/42161/${WALLET}/send/pick/native/home/${CHAIN}`,
    'send-review-warning': pick(WALLET),
    'send-review-team': pick(SAFE),
    // the review refused where the ETH doesn't cover the payment and the fee (Q323)
    'send-review-low-eth': pick(WALLET),
    // the same from the team Safe, in the Safe's words (Q329)
    'send-review-team-low-eth': pick(SAFE),
    // Send's fee options, a design option (play/catalog-fees.ts)
    'send-fees': pick(WALLET),
    'send-fees-high-tip': pick(WALLET),
    'send-fees-low-gas': pick(WALLET),
    'send-fees-l2': pick(WALLET),
    // after signing (screens/send-result.tsx): the review held to the end, the stand-in run after it
    'send-paid-blocks': pick(WALLET),
    'send-sending-blocks': pick(WALLET),
    'send-sent': pick(WALLET),
    'send-failed-blocks': pick(WALLET),
    'send-paid-blocks-still': pick(WALLET),
    // after a co-signer's hold on a shared Safe's payment, held behind the Safe's earlier transaction
    'send-sending-behind': STATES.find((x) => x.id === 'team-cosign-review')!.route,
  }

  it('each Send state on its route: the lists with nothing to do, every form with its steps', () => {
    expect(STATES.filter((s) => s.id.startsWith('send')).map((s) => s.id)).toEqual(Object.keys(ROUTES))
    for (const [id, route] of Object.entries(ROUTES)) {
      const s = STATES.find((x) => x.id === id)!
      expect(s.route, id).toBe(route)
      expect(!!s.then, id).toBe(!route.endsWith('/send'))
      // the catalog's route to Send (play/catalog.tsx): the list, or the form on ETH
      if (route.includes('/send')) expect(sendRoute(route.split('/').filter(Boolean).slice(4)).token, id).toBe(route.endsWith('/send') ? undefined : null)
    }
  })

  it('send-list: your wallet’s rows on every network it is on, Ethereum’s first', async () => {
    const { port } = await portOf('send-list', WALLET)
    expect([port.network, port.canOther, port.paths.pick(42161, null)]).toEqual(['Ethereum', true, `/safe/42161/${WALLET}/send/pick/native/home/${CHAIN}`])
    expect((await port.rows()).map((r) => [r.chain, r.symbol, r.balance === null ? null : formatUnits(r.balance, r.decimals)])).toEqual([
      [CHAIN, 'ETH', '0.42'],
      [CHAIN, 'USDC', '320'],
      [CHAIN, 'FROST', '1500'],
      [CHAIN, 'WETH', '0.05'],
      [42161, 'ETH', '0.25'],
      [42161, 'USDC', '1000'],
      [8453, 'ETH', '0.12'],
      [8453, 'WETH', '0.8'],
    ])
  })

  it('send-list-team: the team Safe’s rows on its one network', async () => {
    const { port } = await portOf('send-list-team', SAFE)
    expect(port.network).toBe('Sepolia')
    expect((await port.rows()).map((r) => [r.chain, r.symbol, r.balance === null ? null : formatUnits(r.balance, r.decimals)])).toEqual([
      [CHAIN, 'ETH', '1.42'],
      [CHAIN, 'USDC', '2480'],
      [CHAIN, 'WETH', '0.75'],
    ])
  })

  it('send-amount: the form reads 0.42 ETH, priced, so 0.21 typed reads in dollars', async () => {
    const { port } = await portOf('send-amount', WALLET)
    expect(await port.token(null)).toEqual({ label: { symbol: 'ETH', decimals: 18 }, balance: parseEther('0.42') })
    const quotes = (await port.quotes())!
    expect(usdOf(CHAIN, oneOf(null), quotes)).toBeGreaterThan(0)
  })

  it('send-book and its naming: Treasury among your own accounts; Dave in neither them nor the book until saved', async () => {
    const { own, db } = await portOf('send-book', WALLET)
    expect(own.accounts.find((a) => a.address === SAFE)?.name).toBe('Treasury')
    for (const id of ['send-book-naming', 'send-book-saved']) {
      const s = await portOf(id, WALLET)
      expect((await addressBook(s.db)).some((e) => e.address === DAVE), id).toBe(false)
      expect(s.own.accounts.some((a) => a.address === DAVE), id).toBe(false)
    }
    expect((await addressBook(db)).map((e) => e.address)).toEqual(expect.arrayContaining([BOB, CAROL]))
  })

  it('send-book-contract: the site’s contract in the book, saved as a contract, beside Bob and Carol', async () => {
    const { db } = await portOf('send-book-contract', WALLET)
    const book = await addressBook(db)
    expect(book.find((e) => e.address === SITE_CONTRACT)).toMatchObject({ name: 'Swap site', contract: true })
    expect(book.filter((e) => e.contract).map((e) => e.address)).toEqual([SITE_CONTRACT])
  })

  it('send-review: 0.01 ETH to Bob through the relayer stand-in, its fee to the relayer, no warning; the stand-in signs nothing', async () => {
    const { port, w, sent } = await portOf('send-review', WALLET)
    const r = await port.review({ to: BOB, amount: '0.01', token: null, max: false, balance: parseEther('0.42') }, step)
    expect({ to: r.to, amount: r.amount, unit: r.unit, less: r.less, fee: r.fee, listed: r.listed }).toEqual({ to: BOB, amount: parseEther('0.01'), unit: 'ETH', less: false, fee: { total: 220_000_000_000_000n, coin: 'ETH', receiver: w.relayer.feeAccount }, listed: [] })
    expect(r.check?.known?.kind).toBe('book')
    expect(needsHold(r.check, false)).toBe(false)
    expect(w.relayer.quotes.at(-1)).toMatchObject({ chainId: CHAIN, safe: WALLET, to: BOB, value: parseEther('0.01').toString() })
    // Max: all 0.42 ETH, less the fee
    const all = await port.review({ to: BOB, amount: '0.42', token: null, max: true, balance: parseEther('0.42') }, step)
    expect([all.amount, all.less]).toEqual([parseEther('0.42') - 220_000_000_000_000n, true])
    // the hold's stand-in: nothing handed to the relayer
    vi.useFakeTimers()
    try {
      const signing = port.sign!(r, step)
      await vi.advanceTimersByTimeAsync(SENT_WAIT_MS)
      await signing
    } finally {
      vi.useRealTimers()
    }
    expect([sent.mock.calls.length, w.relayer.handIns.length]).toEqual([1, 0])
  })

  it('send-review-warning: the address looks like Bob’s, so the hold says “anyway”', async () => {
    const { port } = await portOf('send-review-warning', WALLET)
    const r = await port.review({ to: LOOKS_LIKE_BOB, amount: '0.01', token: null, max: false, balance: parseEther('0.42') }, step)
    expect(r.check?.lookAlikes.map((l) => l.address)).toEqual([BOB])
    expect(needsHold(r.check, r.listed.length > 0)).toBe(true)
  })

  it('send-fees: the stand-in options on Ethereum, Normal the relayer’s one quote, sending when gas is low there; send-fees-l2: on Arbitrum One, none', async () => {
    for (const id of ['send-review-ethereum', 'send-review-low-gas', 'send-fees', 'send-fees-high-tip', 'send-fees-low-gas']) {
      const { port } = await portOf(id, WALLET)
      const r = await port.review({ to: BOB, amount: '0.01', token: null, max: false, balance: parseEther('0.42') }, step)
      const fees = (await catalogFees(CHAIN, r))!
      expect(fees.speeds.normal.total, id).toBe(r.fee!.total)
      expect(fees.lowGas, id).not.toBeNull()
    }
    // the play page's chain standing in for Arbitrum One
    const { port } = await portOf('send-fees-l2', WALLET)
    expect(port.network).toBe('Arbitrum One')
    const r = await port.review({ to: BOB, amount: '0.01', token: null, max: false, balance: parseEther('0.42') }, step)
    const fees = (await catalogFees(CHAIN, r))!
    expect([fees.lowGas, fees.speeds.normal.wait]).toEqual([null, 10])
  })

  it('send-review-team: the team Safe’s transfer at the nonce after its two waiting', async () => {
    const { port } = await portOf('send-review-team', SAFE)
    const r = await port.review({ to: BOB, amount: '0.01', token: null, max: false, balance: parseEther('1.42') }, step)
    // 2 of 3: the hold only signs ("Hold to sign"), as the wallet's for a shared Safe (Q248)
    expect([r.nonce, r.fee?.total, r.less, r.sends]).toEqual([5, 220_000_000_000_000n, false, false])
  })

  it('send-review-low-eth: 0.0024 ETH from the wallet’s 0.0025 ETH, the stand-in’s fee over what is left: refused in the wallet’s words (Q323); 0.002 ETH goes', async () => {
    const { port } = await portOf('send-review-low-eth', WALLET)
    const ask = { to: BOB, amount: '0.0024', token: null, max: false, balance: parseEther('0.0025') }
    await expect(port.review(ask, step)).rejects.toThrow(new LowEth(parseEther('0.0025'), parseEther('0.0024'), 220_000_000_000_000n).message)
    expect(new LowEth(parseEther('0.0025'), parseEther('0.0024'), 220_000_000_000_000n).message).toBe('Your wallet needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.0024 ETH; the fee is up to 0.00022 ETH.')
    expect(STATES.find((x) => x.id === 'send-review-low-eth')!.label).toContain(`“${new LowEth(parseEther('0.0025'), parseEther('0.0024'), 220_000_000_000_000n).message}”`)
    expect((await port.review({ ...ask, amount: '0.002' }, step)).amount).toBe(parseEther('0.002'))
  })

  it('send-review-team-low-eth: 0.0024 ETH from the team Safe’s 0.0025 ETH, the stand-in’s fee over what is left: refused in the Safe’s words, as it pays its own fee (Q329); 0.002 ETH goes', async () => {
    const { port } = await portOf('send-review-team-low-eth', SAFE)
    const ask = { to: BOB, amount: '0.0024', token: null, max: false, balance: parseEther('0.0025') }
    const said = 'This Safe needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.0024 ETH; the fee is up to 0.00022 ETH.'
    await expect(port.review(ask, step)).rejects.toThrow(said)
    expect(STATES.find((x) => x.id === 'send-review-team-low-eth')!.label).toContain(`“${said}”`)
    expect((await port.review({ ...ask, amount: '0.002' }, step)).amount).toBe(parseEther('0.002'))
  })

  it('site-low-eth: the wallet’s Home with the sample site’s transaction refused for its fee, the review’s words in the label (Q323)', async () => {
    const { db } = await seeded('site-low-eth')
    const ask = SITE_ASK.ask!
    expect([ask.origin, ask.tx, ask.refused]).toEqual([SITE, undefined, 'Your wallet needs more ETH to pay the fee for this transaction. It holds 0.0025 ETH, and this transaction sends 0.002 ETH; the fee is up to 0.000713 ETH.'])
    expect(STATES.find((x) => x.id === 'site-low-eth')!.label).toContain(`“${ask.refused}”`)
    expect(await (await ctxFor(db, CHAIN)).client.getBalance({ address: WALLET })).toBe(LOW_ETH_SAMPLE.balance)
  })

  it('flat-site-swap: the sample chain runs the Swap, 0.01 ETH out and USDC in; flat-site-tx, no wallet created there, has no estimate, as its label says (#357)', async () => {
    const run = async (id: string) => {
      const { db } = await seeded(id)
      return simulate(await ctxFor(db, CHAIN), WALLET, (SITE_ASK.ask!.tx as SiteTx).tx).catch(() => null)
    }
    const ran = await run('flat-site-swap')
    expect(ran?.kind === 'ran' && ran.success && ran.moves.map((m) => [m.asset.kind === 'eth' ? 'ETH' : m.asset.token.toLowerCase(), m.out, m.in])).toEqual([['ETH', parseEther('0.01'), 0n], [USDC.toLowerCase(), 0n, 365_300_000n]])
    expect(await run('flat-site-tx')).toBeNull()
    expect(STATES.find((x) => x.id === 'flat-site-tx')!.label).toContain('“Could not estimate balance changes.”')
  })

  it('flat-sites and flat-sites-none: the flat wallet’s Connected sites at the wallet’s route, the sample site seeing the wallet in one, none in the other', async () => {
    await seeded('flat-sites')
    expect(SITE_ASK.connected!.map((c) => [c.origin, c.chain, c.safe])).toEqual([[SITE, CHAIN, WALLET]])
    await seeded('flat-sites-none')
    expect(SITE_ASK.connected).toEqual([])
    SITE_ASK.connected = undefined
    for (const id of ['flat-sites', 'flat-sites-none']) expect(STATES.find((x) => x.id === id)!.route).toBe(`/safe/${CHAIN}/${WALLET}/sites`)
  })

  it('team-cosign-review: the proposer’s 0.01 ETH to Bob with the relayer’s refund, 1 of 2, reviewed as Send’s review; the stand-in hold completes it and runs to Paid, signing and sending nothing', async () => {
    const { env, w } = await seeded('team-cosign-review')
    const hash = STATES.find((x) => x.id === 'team-cosign-review')!.route.split('/tx/')[1] as `0x${string}`
    const t = fromService((await transaction(await queuesFor(env.db, CHAIN), hash, listingHash(env.core, CHAIN, SAFE))).value)
    const d = decode(t, SAFE)
    expect(sendable(t, d.decoded, d.warnings, {})).toEqual({ to: BOB, amount: parseEther('0.01'), decimals: 18, unit: 'ETH' })
    expect(mostPaid(t)).toBe(220_000_000_000_000n)
    const acts = standInActs(env, CHAIN, SAFE, undefined)
    expect(acts.refusal(t)).toBeNull()
    expect(await acts.standing(t, hash)).toEqual({ phase: 'signatures', have: 1, of: 2 })
    await acts.sign(hash, () => {})
    expect(await acts.standing(t, hash)).toEqual({ phase: 'sending' })
    const now = Date.now()
    vi.spyOn(Date, 'now').mockReturnValue(now + STEP_MS)
    expect(await acts.standing(t, hash)).toEqual({ phase: 'sending', sent: true })
    vi.mocked(Date.now).mockReturnValue(now + 3 * STEP_MS)
    expect(await acts.standing(t, hash)).toMatchObject({ phase: 'paid' })
    vi.restoreAllMocks()
    expect(w.relayer.handIns.length).toBe(0)
  })

  it('send-sending-behind: after the co-signer’s stand-in hold on the proposer’s 0.01 ETH to Bob (team-cosign-review), it is sending behind the Safe’s transaction at nonce 3', async () => {
    const { env } = await seeded('send-sending-behind')
    const hash = STATES.find((x) => x.id === 'send-sending-behind')!.route.split('/tx/')[1] as `0x${string}`
    const t = fromService((await transaction(await queuesFor(env.db, CHAIN), hash, listingHash(env.core, CHAIN, SAFE))).value)
    const acts = standInActs(env, CHAIN, SAFE, 'sending', 3)
    await acts.sign(hash, () => {})
    expect(await acts.standing(t, hash)).toEqual({ phase: 'sending', behind: 3n })
    expect(STATES.find((x) => x.id === 'send-sending-behind')!.label).toContain(RESULT_TEXTS.sendingBehind(3n))
  })

  it('sign-self-call: the team Safe’s addOwnerWithThreshold at nonce 5, 1 of 2; the stand-in review refuses it as the wallet does', async () => {
    const { env } = await seeded('sign-self-call')
    expect(await setting(env.db, TEAM_STAND_IN_KEY)).toBe(true)
    const t = fromService((await transaction(await queuesFor(env.db, CHAIN), ADD_OWNER_HASH, listingHash(env.core, CHAIN, SAFE))).value)
    const acts = standInActs(env, CHAIN, SAFE, undefined)
    expect(acts.refusal(t)).toMatch(/^Winterlock doesn’t sign this\. It calls the Safe itself \(addOwnerWithThreshold\)\. /)
    expect(await acts.standing(t, ADD_OWNER_HASH)).toEqual({ phase: 'signatures', have: 1, of: 2 })
  })

  it('sign-behind and sign-lost: the review’s own Sign and Send, handed in behind nonce 3; a vote whose answer is lost, in the queue’s words', async () => {
    try {
      await seeded('sign-behind')
      expect(await TX_ACTS.act!.standing({} as never, WAITING_USDC_HASH)).toEqual({ phase: 'sending', behind: 3n })
      expect(STATES.find((x) => x.id === 'sign-behind')!.label).toContain(RESULT_TEXTS.sendingBehind(3n))
      await seeded('sign-lost')
      const err = await TX_ACTS.act!.sign(WAITING_HASH, () => {}).catch((e: unknown) => e)
      expect(err).not.toBeInstanceOf(Refused)
      expect((err as Error).message).toContain(POST_TEXTS.lost)
      expect(STATES.find((x) => x.id === 'sign-lost')!.label).toContain(POST_TEXTS.lost)
      await seeded('team-fee-moved')
      await expect(TX_ACTS.act!.sign(WAITING_HASH, () => {})).rejects.toBeInstanceOf(FeeMovedError)
      expect(STATES.find((x) => x.id === 'team-fee-moved')!.label).toContain(TEAM_TEXTS.again)
    } finally {
      TX_ACTS.act = null
    }
  })

  it('send-review-arbitrum, the same on Base, and send-contract-elsewhere going on: the review through the relayer stand-in on that network, your wallet standing there at nonce 0; the hold’s stand-in hands nothing in', async () => {
    for (const [id, chain, to] of [['send-review-arbitrum', 42161, BOB], ['send-review-arbitrum', 8453, BOB], ['send-contract-elsewhere', 42161, SAFE]] as const) {
      NETWORKS_STAND_IN.length = 0
      const { port, w, sent } = await portOf(id, WALLET, chain)
      const r = await port.review({ to, amount: '0.01', token: null, max: false, balance: parseEther('0.12') }, step)
      expect([r.to, r.amount, r.nonce, r.fee, r.less], `${id} on ${chain}`).toEqual([to, parseEther('0.01'), 0, { total: 220_000_000_000_000n, coin: 'ETH', receiver: w.relayer.feeAccount }, false])
      expect(w.relayer.quotes.at(-1), `${id} on ${chain}`).toMatchObject({ chainId: chain, safe: WALLET, to, value: parseEther('0.01').toString(), nonce: '0' })
      vi.useFakeTimers()
      try {
        const signing = port.sign!(r, step)
        await vi.advanceTimersByTimeAsync(SENT_WAIT_MS)
        await signing
      } finally {
        vi.useRealTimers()
      }
      expect([sent.mock.calls.length, w.relayer.handIns.length], `${id} on ${chain}`).toEqual([1, 0])
    }
  })
})

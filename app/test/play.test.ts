// The play page's states (src/play/states.ts), in Node: each seeds, and the app's reads give what its
// screen is for. The stand-in core (src/play/core.ts) answers in place of the WebAssembly.

import { IDBFactory } from 'fake-indexeddb'
import { readFileSync } from 'node:fs'
import { bytesToHex, formatUnits, getAddress, hexToBytes, parseEther, toHex } from 'viem'
import { afterEach, beforeAll, describe, expect, it, vi } from 'vitest'
import { joinState, joinedSafes } from '../src/lib/admin-join'
import { partyEnsNames, partyName, readActivity } from '../src/lib/activity'
import { readOwner } from '../src/lib/admin-chain'
import { adminSafeView, quoteCall } from '../src/lib/admin-flows'
import { ctxFor } from '../src/lib/chain'
import { sendCallsWant } from '../src/lib/batch'
import { ensName } from '../src/lib/ens'
import { heldTokens, knownHoldings, seenTokens } from '../src/lib/held-tokens'
import { chainOffer } from '../src/lib/relayer'
import { ERC20_ABI } from '../src/lib/safe'
import { currentSafe } from '../src/lib/current'
import { answer, asks, reject } from '../src/lib/dapp-ext'
import { getAdminDevice, openDb, setting } from '../src/lib/db'
import { collect, queue } from '../src/lib/flows'
import { checkSafeSigners } from '../src/lib/safe-check'
import { wordCheck } from '../src/lib/word-check'
import { addressBook } from '../src/lib/recipients'
import { sortedHosts } from '../src/lib/warnlist-bundled'
import { VERIFIER_F, WORDS, ownerOf, standInOps } from '../src/play/core'
import { installPanel } from '../src/play/chrome'
import { readAdminKey } from '../src/lib/admin'
import { againNote } from '../src/lib/again'
import { DIRECT, EVM } from '../src/lib/derivation'
import type { Core } from '../src/lib/keylog'
import { type WalletCheck, browserCandidates, inspectWallets, recoverBrowser, singleHit } from '../src/lib/recover-browser'
import { soloSafe } from '../src/lib/solo'
import * as adminWasm from '../src/wasm/admin.js'
import { LONG_SITE, MAINNETS, PAY_BOB_AND_CAROL, STATES } from '../src/play/states'
// the site bar's states (#181): imported apart, to keep the lines above as they were
import { REAL_ICONS, UNISWAP, activeTabAt } from '../src/play/chrome'
import { sites } from '../src/lib/dapp-ext'
import { activeIcon, activeSite, startSiteHere } from '../src/lib/site-here'
import { connectNetworks } from '../src/lib/site-chains'
import { barAccount } from '../src/screens/site-bar'
import { ALL_SIGN_SAFE, BOB, CAROL, CHAIN, DAVE, EXCHANGE, FIRST_ADMIN, FROST, OWNER, PAYEE, PROPOSER, PROPOSER_SENT, SAFE, SITE, SITE_CONTRACT, THIRD_OWNER, USDC, USDT, WAITING_HASH, WAITING_USDC_HASH, WALLET, WETH, network, standIns } from '../src/play/world'
import { type Asset, HOURS, balanceChangeOf, changeText, coinOf, emptyRows, hourRidgeOf, oneOf, pricedTokens, quotesFor, rangeRidgeOf, ridgeOf, totalOf } from '../src/lib/prices'
import { slotStatus } from '../src/screens/admin'
import { checkWords } from '../src/screens/safe-check'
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

afterEach(() => vi.unstubAllGlobals())

async function seeded(id: string) {
  const w = standIns()
  network(w)
  const db = await openDb(new IDBFactory())
  await STATES.find((s) => s.id === id)!.seed?.(db, w)
  const env = { db, core: w.core }
  return { w, db, env, dev: (await getAdminDevice(db))! }
}

describe('play states', () => {
  it('every state has its own id', () => {
    expect(new Set(STATES.map((s) => s.id)).size).toBe(STATES.length)
  })

  it('home: the team Safe signs here, with its two transfers waiting', async () => {
    const { env, dev } = await seeded('home')
    // the app's check that the owner follows from its first admin key (app.tsx)
    const owner = await env.core.call<Uint8Array>('adminOwnerAddress', { verifier: hexToBytes(dev.firstAdmin.verifier), key: hexToBytes(dev.firstAdmin.key) })
    expect(bytesToHex(owner).toLowerCase()).toBe(dev.owner.toLowerCase())
    const v = await adminSafeView(env, dev, CHAIN, SAFE)
    expect({ owner: v.isOwner, problem: v.problem, tree: !!v.tree, nonce: v.state.nonce }).toEqual({ owner: true, problem: null, tree: true, nonce: 3 })
    const q = await queue(env, dev, CHAIN, SAFE, v.state.nonce)
    expect(q.items.map((i) => [i.hash, i.confirmations, i.hashOk])).toEqual([
      [WAITING_HASH, 1, true],
      [WAITING_USDC_HASH, 1, true],
    ])
  })

  it('slots: this browser’s key active in slot 1, another in slot 2', async () => {
    const { env, dev } = await seeded('slots')
    const st = await readOwner(await ctxFor(env.db, CHAIN), env.core, dev.owner)
    expect(slotStatus(dev, st)).toBe('active')
    expect(st.slots.map((s) => s?.setting ?? null)).toEqual([null, 1, 2, null])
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
    const v = await adminSafeView(env, dev, CHAIN, WALLET)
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

  it('words: the member session’s 12 words, and their check', async () => {
    const ops = standInOps('member')
    const words = ops.newAdminPhrase({}, () => {}) as string[]
    expect(words).toHaveLength(12)
    expect(ops.checkWord({ position: 3, answer: words[2] }, () => {})).toBe(true)
    expect(ops.checkWord({ position: 3, answer: words[3] }, () => {})).toBe(false)
  })

  it('words and words-check: a setup from the welcome’s first choice, its words checked from four each', async () => {
    for (const id of ['words', 'words-check']) {
      const { db } = await seeded(id)
      expect(STATES.find((s) => s.id === id)!.route).toBe('/setup/key')
      expect(await setting(db, 'adminSetup')).toEqual({ adminDevice: 'browser', intent: 'create' })
    }
    const ops = standInOps('member')
    const words = ops.newAdminPhrase({}, () => {}) as string[]
    for (const q of wordCheck(words)) {
      expect(ops.checkWord({ position: q.position, answer: q.answer }, () => {})).toBe(true)
      for (const c of q.choices.filter((c) => c !== q.answer)) expect(ops.checkWord({ position: q.position, answer: c }, () => {})).toBe(false)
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

  it('companion-wallet and companion-enroll: both keys on the phone, the wallet’s payment keys approved at pairing or not yet', async () => {
    for (const [id, prepared] of [['companion-wallet', true], ['companion-enroll', false]] as const) {
      const { env, dev } = await seeded(id)
      expect({ tx: dev.txDevice, seed: dev.seed, keptLeaves: dev.keptLeaves }).toEqual({ tx: 'phone', seed: undefined, keptLeaves: undefined })
      const v = await adminSafeView(env, dev, CHAIN, WALLET)
      expect({ toCreate: v.toCreate, phonePrepared: v.phonePrepared }).toEqual({ toCreate: true, phonePrepared: prepared })
    }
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
    expect((await adminSafeView(env, dev, CHAIN, WALLET)).state.nonce).toBe(2)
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

  it('safe-check-protected: the second team Safe, 3 of 3, read through the check: a Winterlock signer must sign, no way forward', async () => {
    const { db, env, dev } = await seeded('safe-check-protected')
    expect(STATES.find((s) => s.id === 'safe-check-protected')!.route).toBe(`/join/${ALL_SIGN_SAFE}/${CHAIN}`)
    // the join screen shows the check while the Safe is ready to join
    expect((await joinState(env, dev, await ctxFor(db, CHAIN), ALL_SIGN_SAFE)).kind).toBe('ready')
    const r = await checkSafeSigners(CHAIN, ALL_SIGN_SAFE, { db, you: OWNER })
    expect({ threshold: r.threshold, signers: r.signers.map((s) => [s.address, s.kind, 'signed' in s ? s.signed.state : null]) }).toEqual({
      threshold: 3,
      signers: [
        [OWNER, 'winterlock', null],
        [PROPOSER.address, 'key', 'sent'],
        [THIRD_OWNER, 'key', 'not-known'],
      ],
    })
    expect(r.signers[1]).toMatchObject({ signed: { transactions: PROPOSER_SENT } })
    expect(r.verdict.kind).toBe('protected')
    expect(r.wayForward).toBeNull()
    // the third owner sent nothing, so Safe's service was asked, and holds nothing of it
    expect(r.serviceHistory).toEqual({ state: 'read', complete: true })
    const words = checkWords(r, { you: OWNER })
    expect({ title: words.verdict.title, way: words.way }).toEqual({ title: 'A Winterlock signer must sign', way: null })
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
    const v = await adminSafeView(env, dev, CHAIN, WALLET)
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
    const v = await adminSafeView(env, dev, CHAIN, WALLET)
    expect({ toCreate: v.toCreate, owner: v.isOwner, problem: v.problem, tree: !!v.tree, nonce: v.state.nonce, balance: v.balance }).toEqual({ toCreate: undefined, owner: true, problem: null, tree: true, nonce: 1, balance: parseEther('0.42') })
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

  it('home-usdt and send-usdt: USDT paid in from outside, never seen here, which Home values and Send offers (#143)', async () => {
    for (const id of ['home-usdt', 'send-usdt']) {
      const { db } = await seeded(id)
      const ctx = await ctxFor(db, CHAIN)
      expect(await seenTokens(db, CHAIN, WALLET)).not.toContain(USDT)
      // Send's tokens beside ETH and the relayer's USDC (send.tsx), as Home lists them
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
    expect(STATES.find((s) => s.id === 'send-usdt')!.route).toBe(`/safe/${CHAIN}/${WALLET}/send`)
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
    await queue(env, dev, CHAIN, SAFE, (await adminSafeView(env, dev, CHAIN, SAFE)).state.nonce)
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
      const v = await adminSafeView(env, dev, CHAIN, WALLET)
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

describe('play states: setup and recovery with the stand-in member session', () => {
  beforeAll(() => adminWasm.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) }))

  /** A member session of the stand-in core, called as the app calls one (core/client.ts). */
  const member = (): Core => {
    const ops = standInOps('member')
    return { call: async (op, args = {}) => ops[op](args, () => {}) as any }
  }

  /** The play page's stand-in `chrome` (src/play/chrome.ts), in a page of the extension's. */
  function onPlay() {
    for (const g of ['chrome', 'browser', '__WINTERLOCK_PLAY_PANEL__']) vi.stubGlobal(g, undefined)
    vi.stubGlobal('location', { protocol: 'chrome-extension:', host: '127.0.0.1:5191', href: 'http://127.0.0.1:5191/?state=previous-wallet', hash: '#/setup/key' })
    installPanel(null)
  }

  it('the owner a key gives is the real core’s: the admin WebAssembly’s, and the vectors’ for both key versions', () => {
    const vectors = JSON.parse(readFileSync(new URL('../../core/tests/vectors/erc8499_versions.json', import.meta.url), 'utf8'))
    for (const v of [vectors.direct, vectors.subroot]) expect(ownerOf(VERIFIER_F, v.winterlock.key)).toBe(getAddress(v.winterlock.owner))
    expect(ownerOf(FIRST_ADMIN.verifier, FIRST_ADMIN.key)).toBe(getAddress(adminWasm.ownerOf(FIRST_ADMIN.verifier, FIRST_ADMIN.key)))
    expect(OWNER).toBe(ownerOf(FIRST_ADMIN.verifier, FIRST_ADMIN.key))
  })

  it('words-check: the words made give the sample signer under the EVM path, and their seed gives it again', async () => {
    const s = member()
    await s.call('newAdminPhrase', { derivation: EVM })
    const k = await readAdminKey(await s.call<Uint8Array>('adminInfo'))
    expect([k.ownerMatches, getAddress(k.owner), k.key]).toEqual([true, OWNER, FIRST_ADMIN.key])
    const seed = await s.call<Uint8Array>('adminSeed')
    await s.call('forget')
    await expect(s.call('adminInfo')).rejects.toThrow('no 12-word phrase')
    // the browser's admin key signs the pairing from its kept seed (screens/admin-sign.tsx)
    await s.call('fromAdminSeed', { seed, derivation: EVM })
    expect(getAddress((await readAdminKey(await s.call<Uint8Array>('adminInfo'))).owner)).toBe(OWNER)
    await s.call('fromAdminSeed', { seed, derivation: DIRECT })
    expect(getAddress((await readAdminKey(await s.call<Uint8Array>('adminInfo'))).owner)).not.toBe(OWNER)
  })

  it('recovery-choices: the sample words typed in, both key versions read, the EVM one’s wallet the funded sample wallet', async () => {
    const state = STATES.find((s) => s.id === 'recovery-choices')!
    expect([state.route, !!state.then]).toEqual(['/setup/words', true])
    const { env, db } = await seeded('recovery-choices')
    expect(await setting(db, 'adminSetup')).toBeUndefined()
    const s = member()
    await s.call('fromAdminPhrase', { text: ` 1. ${WORDS.slice(0, 6).join(' ')},\n${WORDS.slice(6).join('  ')} ` })
    const candidates = await browserCandidates(s)
    expect(candidates.map((c) => c.derivation)).toEqual([DIRECT, EVM])
    const [legacy, evm] = candidates
    expect([getAddress(evm.owner), soloSafe(evm.owner), evm.key]).toEqual([OWNER, WALLET, FIRST_ADMIN.key])
    expect(legacy.owner.toLowerCase()).not.toBe(OWNER.toLowerCase())
    const checks = await inspectWallets(env, candidates)
    const amounts = (c: WalletCheck) => c.balances.map((b) => `${formatUnits(b.amount, b.decimals)} ${b.symbol}`)
    expect(checks.map((c) => [c.key.derivation, c.deployed, c.incomplete, amounts(c)])).toEqual([
      [DIRECT, false, false, []],
      [EVM, true, false, ['0.3 ETH', '120 USDC', '0.05 WETH']],
    ])
    expect(singleHit(checks)).toBe(checks[1])
    // an address from the member's records picks a version: the legacy one's personal wallet here
    expect(recoverBrowser(candidates, undefined, soloSafe(legacy.owner))).toBe(legacy)
    expect(() => recoverBrowser(candidates, undefined, SAFE)).toThrow('Neither version')
  })

  it('other 12 words give two signers with nothing on the chain; not 12 words, the real core’s refusal', async () => {
    const s = member()
    await expect(s.call('fromAdminPhrase', { text: WORDS.slice(1).join(' ') })).rejects.toThrow('this phrase has 12 words; this has 11')
    await s.call('fromAdminPhrase', { text: [...WORDS].reverse().join(' ') })
    const candidates = await browserCandidates(s)
    expect(candidates.every((c) => c.owner.toLowerCase() !== OWNER.toLowerCase())).toBe(true)
    const { env } = await seeded('recovery-choices')
    const checks = await inspectWallets(env, candidates)
    expect(checks.map((c) => [c.deployed, c.incomplete, c.balances.length])).toEqual([
      [false, false, 0],
      [false, false, 0],
    ])
    expect(singleHit(checks)).toBeUndefined()
  })

  it('previous-wallet and previous-checking: after a reset, the session’s note of the sample signer, Create chosen; the second never reads it', async () => {
    for (const id of ['previous-wallet', 'previous-checking']) expect(STATES.find((s) => s.id === id)!.route).toBe('/setup/key')
    onPlay()
    const { db } = await seeded('previous-wallet')
    expect(await setting(db, 'adminSetup')).toEqual({ adminDevice: 'browser', intent: 'create' })
    expect(await againNote(db, true)).toMatchObject({ owner: OWNER, slot: 1 })
    onPlay()
    const reset = await seeded('previous-checking')
    const read = await Promise.race([againNote(reset.db, true), new Promise((r) => setTimeout(() => r('still reading'), 200))])
    expect(read).toBe('still reading')
    // the session's other reads answer: the unlocked key's
    expect(await (globalThis as any).chrome.storage.session.get(null)).toBeTypeOf('object')
  })
})

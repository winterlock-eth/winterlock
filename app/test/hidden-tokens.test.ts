// Tokens kept out of Home's list (#171; lib/hidden-tokens.ts): hiding a token, per account and
// chain, in this browser's settings; the signs that a token the app knows only from the account's
// dealings looks like spam, on real and spam examples; Home's list, its two folds and its total;
// Send's list, Home's. Nothing here renders preact: TokenList is called as a function and its tree
// walked.

import { IDBFactory } from 'fake-indexeddb'
import { type Address, type PublicClient, createPublicClient, custom, decodeFunctionData, encodeFunctionResult, getAddress, toHex } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import type { Ctx } from '../src/lib/chain'
import { chainById } from '../src/lib/chains'
import { openDb, setting } from '../src/lib/db'
import type { Registry } from '../src/lib/erc7730'
import { type Held, knownHoldings, knownOn, knownTokens, knownTokensIn, noteTokens, registryTickers, sortedHoldings } from '../src/lib/held-tokens'
import { NO_CHOICE, countedAssets, hideToken, namedTokens, originals, placeOf, showToken, sortHeld, spamSigns, tokenChoice } from '../src/lib/hidden-tokens'
import MAINNETS from '../src/data/erc7730-mainnets.json'
import TESTNETS from '../src/data/erc7730.json'
import { PRICED, type Quotes, WETH, rangeChangeOf, totalOf } from '../src/lib/prices'
import { chainOffer, putRelayerUrl } from '../src/lib/relayer'
import { ERC20_ABI } from '../src/lib/safe'
import { TEXTS, TokenList } from '../src/screens/safe-shared'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useId: () => 'tip-id',
}))

const SAFE = getAddress('0x68521c87Cb9B4F5F59316568a0A8b6B14fF46c0B')
const OTHER_SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const token = (i: number) => getAddress(`0x${i.toString(16).padStart(40, '0')}`)
/** Ethereum's priced tokens (lib/prices.ts), by symbol. */
const ON_1 = Object.fromEntries(PRICED[1].flatMap((t) => (t.token ? [[t.symbol, t.token]] : []))) as Record<'USDT' | 'USDC' | 'WETH' | 'DAI' | 'WBTC', Address>

/** The examples: real tokens and spam, as their contracts answer. */
const VISIT = token(0x51)
const CLAIM = token(0x52)
const LOOKALIKE = token(0x53)
const DUST = token(0x54)
const ZERO = token(0x55)
const FROST = token(0x56)
const BYTES32 = token(0x57)
const PLUS = token(0x58)
const BRIDGED = token(0x59)

type Answer = { symbol?: string; decimals?: number; balance: bigint }
const EXAMPLES: Record<string, Answer> = {
  [ON_1.USDC]: { symbol: 'USDC', decimals: 6, balance: 1_500_000000n },
  [ON_1.DAI]: { symbol: 'DAI', decimals: 18, balance: 20n * 10n ** 18n },
  [ON_1.USDT]: { symbol: 'USDT', decimals: 6, balance: 250_000000n },
  // a symbol that sends people to a site: 19 characters, so not plain text either
  [VISIT]: { symbol: 'Visit claim-xyz.com', decimals: 18, balance: 10n ** 21n },
  // the same, short enough to be shown
  [CLAIM]: { symbol: 'claim-xyz.com', decimals: 18, balance: 10n ** 20n },
  // "USDT" with a Cyrillic Т (U+0422)
  [LOOKALIKE]: { symbol: 'USDТ', decimals: 6, balance: 9_999_000000n },
  // an airdrop by the thousand, no decimals
  [DUST]: { symbol: 'AIRDROP', decimals: 0, balance: 1000n },
  // a transfer of nothing, as address poisoning sends: nothing held
  [ZERO]: { symbol: 'USDC', decimals: 6, balance: 0n },
  // real tokens with no price here: a plain symbol, one that answers none (bytes32, as MKR's), one with a sign, a bridged one
  [FROST]: { symbol: 'FROST', decimals: 18, balance: 1500n * 10n ** 18n },
  [BYTES32]: { decimals: 18, balance: 3n * 10n ** 18n },
  [PLUS]: { symbol: 'USD+', decimals: 6, balance: 5_000000n },
  [BRIDGED]: { symbol: 'USDC.e', decimals: 6, balance: 7_000000n },
}

/** A ctx on `chain` whose tokens answer as `tokens` gives them (anything else reverts), and the calls asked of them. */
function chainOf(chain: number, tokens: Record<string, Answer>) {
  const by = Object.fromEntries(Object.entries(tokens).map(([k, v]) => [k.toLowerCase(), v]))
  const asked: { to: string; fn: string }[] = []
  const request = async ({ method, params }: { method: string; params?: any }) => {
    if (method === 'eth_chainId') return toHex(chain)
    if (method !== 'eth_call') throw new Error(`no ${method}`)
    const { to, data } = params[0] as { to: Address; data: `0x${string}` }
    const t = by[to.toLowerCase()]
    const d = decodeFunctionData({ abi: ERC20_ABI, data })
    asked.push({ to: to.toLowerCase(), fn: d.functionName })
    const v = t && { symbol: t.symbol, decimals: t.decimals, balanceOf: t.balance }[d.functionName as 'symbol']
    if (v === undefined) throw Object.assign(new Error('execution reverted'), { code: 3, data: '0x' })
    return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName as 'symbol', result: v as never })
  }
  const ctx: Ctx = { chain: chainById(chain), rpcUrl: 'https://rpc.example', client: createPublicClient({ transport: custom({ request }, { retryCount: 0 }) }) as PublicClient }
  return { ctx, asked }
}

/** A browser that saw SAFE deal with every example token on Ethereum. */
async function seen() {
  const db = await openDb(new IDBFactory())
  await noteTokens(db, 1, SAFE, [VISIT, CLAIM, LOOKALIKE, DUST, ZERO, FROST, BYTES32, PLUS, BRIDGED])
  return db
}

describe('hiding a token: per account and chain, in this browser’s settings', () => {
  it('keeps the token under hiddenTokens:<chain>:<account>, once, and nowhere else', async () => {
    const db = await openDb(new IDBFactory())
    expect(await tokenChoice(db, 1, SAFE)).toEqual(NO_CHOICE)
    await hideToken(db, 1, SAFE, ON_1.USDT.toLowerCase() as Address)
    await hideToken(db, 1, SAFE.toLowerCase(), ON_1.USDT)
    expect(await setting(db, `hiddenTokens:1:${SAFE.toLowerCase()}`)).toEqual({ hidden: [ON_1.USDT], shown: [] })
    expect(await tokenChoice(db, 1, SAFE)).toEqual({ hidden: [ON_1.USDT], shown: [] })
    // another chain, another account: nothing hidden
    expect(await tokenChoice(db, 10, SAFE)).toEqual(NO_CHOICE)
    expect(await tokenChoice(db, 1, OTHER_SAFE)).toEqual(NO_CHOICE)
  })

  it('shows it again: out of the hidden ones, among those shown; hidden again, out of those', async () => {
    const db = await openDb(new IDBFactory())
    await hideToken(db, 1, SAFE, ON_1.USDT)
    await hideToken(db, 1, SAFE, ON_1.DAI)
    expect(await showToken(db, 1, SAFE, ON_1.USDT)).toEqual({ hidden: [ON_1.DAI], shown: [ON_1.USDT] })
    expect(await hideToken(db, 1, SAFE, ON_1.USDT)).toEqual({ hidden: [ON_1.DAI, ON_1.USDT], shown: [] })
    expect(await tokenChoice(db, 1, SAFE)).toEqual({ hidden: [ON_1.DAI, ON_1.USDT], shown: [] })
  })
})

describe('the signs of spam, on real and spam tokens', () => {
  it('reads only what the list reads anyway: each token’s balance, and the symbol and decimals of one held', async () => {
    const db = await seen()
    const { ctx, asked } = chainOf(1, EXAMPLES)
    await sortedHoldings(db, ctx, SAFE)
    expect(new Set(asked.map((a) => a.fn))).toEqual(new Set(['balanceOf', 'symbol', 'decimals']))
    // the token held at 0 is asked nothing more
    expect(asked.filter((a) => a.to === ZERO.toLowerCase()).map((a) => a.fn)).toEqual(['balanceOf'])
  })

  it('USDC and DAI stay; a link or "claim"/"visit", a Cyrillic look-alike and an airdrop without decimals go under the fold; a transfer of nothing isn’t listed', async () => {
    const db = await seen()
    const { ctx } = chainOf(1, EXAMPLES)
    const s = await sortedHoldings(db, ctx, SAFE)
    const by = (l: Held[]) => l.map((h) => h.token)
    expect(by(s.main)).toEqual([FROST, BYTES32, PLUS, BRIDGED, ON_1.USDT, ON_1.USDC, ON_1.DAI])
    expect(by(s.other)).toEqual([VISIT, CLAIM, LOOKALIKE, DUST])
    expect(s.hidden).toEqual([])
    expect([...s.main, ...s.other].map((h) => h.token)).not.toContain(ZERO)
    // the signs, each
    const signs = Object.fromEntries([...s.main, ...s.other].map((h) => [h.token, spamSigns(1, h)]))
    expect(signs[VISIT]).toEqual(['symbol', 'link'])
    expect(signs[CLAIM]).toEqual(['link'])
    expect(signs[LOOKALIKE]).toEqual(['symbol'])
    expect(signs[DUST]).toEqual(['decimals'])
    for (const t of [FROST, BYTES32, PLUS, BRIDGED, ON_1.USDT, ON_1.USDC, ON_1.DAI]) expect(signs[t], t).toEqual([])
    // shown as every screen shows them: a symbol that isn't plain text as "tokens", kept for the signs
    expect(s.other.find((h) => h.token === VISIT)).toMatchObject({ symbol: 'tokens', own: 'Visit claim-xyz.com' })
    expect(s.other.find((h) => h.token === LOOKALIKE)).toMatchObject({ symbol: 'tokens', own: 'USDТ' })
    expect(s.other.find((h) => h.token === CLAIM)).toEqual({ token: CLAIM, symbol: 'claim-xyz.com', decimals: 18, balance: 10n ** 20n })
    expect(s.main.find((h) => h.token === BYTES32)).toEqual({ token: BYTES32, symbol: 'tokens', decimals: 18, balance: 3n * 10n ** 18n })
  })

  it('the words, each: a link, a domain, "claim", "visit", in any case; not a bridged token’s suffix or a sign', () => {
    const sym = (symbol: string) => spamSigns(1, { token: VISIT, symbol, decimals: 18 })
    for (const s of ['https://x', 'www.x', 't.me/x', 'eth-gift.com', 'X.IO', 'Claim', 'VISIT', 'reward.xyz', 'uni.finance', 'vitalik.eth']) expect(sym(s), s).toEqual(['link'])
    for (const s of ['USDC.e', 'BTC.b', 'USD+', 'stETH', 'cbBTC', 'tokens', 'COMP', 'IO']) expect(sym(s), s).toEqual([])
    // a symbol that isn't plain text, by its contract's own word
    expect(spamSigns(1, { token: VISIT, symbol: 'tokens', own: 'ETH​', decimals: 18 })).toEqual(['symbol'])
    expect(spamSigns(1, { token: VISIT, symbol: 'tokens', own: '', decimals: 18 })).toEqual(['symbol'])
  })

  it('a copy: the symbol of the chain’s ETH or of a token the app names there, at another address, in any case and with any sign that isn’t a letter or a digit; not a bridged token’s own letters, not the token itself', () => {
    const on = (chain: number, symbol: string, t: Address = VISIT) => spamSigns(chain, { token: t, symbol, decimals: 18 })
    for (const s of ['USDC', 'usdc', 'Usdt', 'U.S.D.C', 'USDC ', ' DAI', 'W-ETH', 'wbtc_', 'ETH', 'eth', 'E.T.H', 'USDC/', 'USDC:', "USDC'", 'USDC,', '$USDC', '(USDT)', 'W*ETH', 'DAI!']) expect(on(1, s), s).toEqual(['copy'])
    for (const s of ['USDC.e', 'USDCe', 'USDT0', 'USD+', 'USD', 'stETH', 'WETH9', 'cbBTC', 'DAI2', 'tokens']) expect(on(1, s), s).toEqual([])
    for (const t of PRICED[1]) if (t.token) expect(on(1, t.symbol, t.token), t.symbol).toEqual([])
    // with the other signs
    expect(spamSigns(1, { token: VISIT, symbol: 'USDC', decimals: 0 })).toEqual(['decimals', 'copy'])
    // a test network names its ETH and its WETH
    expect(on(11155111, 'WETH')).toEqual(['copy'])
    expect(on(11155111, 'eth')).toEqual(['copy'])
    expect(on(11155111, 'WETH', WETH[11155111])).toEqual([])
    // Arbitrum One's bridged USDC answers "USDC": under the fold till the member shows it
    expect(on(42161, 'USDC', getAddress('0xFF970A61A04b1cA14834A43f5dE4533eBDDB5CC8'))).toEqual(['copy'])
    // the tokens named: those priced, the WETH and the relayer's USDC, each once
    expect(namedTokens(1, ON_1.USDC).map((t) => t.symbol)).toEqual(['USDT', 'USDC', 'WETH', 'DAI', 'WBTC'])
    expect(namedTokens(11155111, OTHER_SAFE)).toEqual([
      { token: WETH[11155111], symbol: 'WETH', decimals: 18 },
      { token: OTHER_SAFE, symbol: 'USDC', decimals: 6 },
    ])
  })

  it('a site’s own "USDC" holding 1,000,000 goes under the fold with what it holds, and its page says so; Send doesn’t offer it; the real USDC and USDC.e stay; shown by the member, in the list', async () => {
    // contracts a site's request named (dapp-ask.tsx notes them as it renders, even one rejected)
    const COPY = token(0x61)
    const ETH_COPY = token(0x62)
    const LOWER = token(0x63)
    const DOTTED = token(0x64)
    const SPACED = token(0x65)
    const answers: Record<string, Answer> = {
      [ON_1.USDC]: EXAMPLES[ON_1.USDC],
      [COPY]: { symbol: 'USDC', decimals: 6, balance: 1_000_000_000000n },
      [ETH_COPY]: { symbol: 'ETH', decimals: 18, balance: 500n * 10n ** 18n },
      [LOWER]: { symbol: 'usdt', decimals: 6, balance: 10n ** 12n },
      [DOTTED]: { symbol: 'U.S.D.T', decimals: 6, balance: 10n ** 12n },
      [SPACED]: { symbol: 'DAI ', decimals: 18, balance: 10n ** 21n },
      [BRIDGED]: EXAMPLES[BRIDGED],
      [PLUS]: EXAMPLES[PLUS],
    }
    const db = await openDb(new IDBFactory())
    await noteTokens(db, 1, SAFE, [COPY, ETH_COPY, LOWER, DOTTED, SPACED, BRIDGED, PLUS])
    const { ctx } = chainOf(1, answers)
    const s = await sortedHoldings(db, ctx, SAFE)
    expect(s.other.map((h) => h.token)).toEqual([COPY, ETH_COPY, LOWER, DOTTED, SPACED])
    expect(s.main.map((h) => h.token)).toEqual([BRIDGED, PLUS, ON_1.USDC])
    for (const h of s.other) expect(spamSigns(1, h), h.symbol).toEqual(['copy'])
    expect(s.other[0]).toEqual({ token: COPY, symbol: 'USDC', decimals: 6, balance: 1_000_000_000000n })
    expect(placeOf(1, s.other[0], await knownTokens(1), s.choice)).toBe('other')
    expect((await knownHoldings(db, ctx, SAFE)).map((h) => h.token)).toEqual([BRIDGED, PLUS, ON_1.USDC])
    await showToken(db, 1, SAFE, COPY)
    expect((await sortedHoldings(db, ctx, SAFE)).main.map((h) => h.token)).toEqual([COPY, BRIDGED, PLUS, ON_1.USDC])
  })

  it('a copy of the relayer’s USDC: on Sepolia, where USDC is the relayer’s and isn’t priced, a site’s own "USDC" goes under the fold, out of Send’s list, and its page says so; the relayer’s own and a bridged one stay', async () => {
    const SEPOLIA = 11155111
    const RELAYER_USDC = token(0x71)
    const COPY = token(0x72)
    const DOTTED = token(0x73)
    const answers: Record<string, Answer> = {
      [RELAYER_USDC]: { symbol: 'USDC', decimals: 6, balance: 25_000000n },
      [COPY]: { symbol: 'USDC', decimals: 6, balance: 1_000_000_000000n },
      [DOTTED]: { symbol: 'u.s.d.c', decimals: 6, balance: 10n ** 12n },
      [BRIDGED]: EXAMPLES[BRIDGED],
    }
    const db = await openDb(new IDBFactory())
    await noteTokens(db, SEPOLIA, SAFE, [COPY, DOTTED, BRIDGED, RELAYER_USDC])
    const { ctx } = chainOf(SEPOLIA, answers)
    // Home: the relayer's USDC on its own, read with the rest
    const s = await sortedHoldings(db, ctx, SAFE, [], RELAYER_USDC)
    expect(s.other.map((h) => h.token)).toEqual([COPY, DOTTED])
    expect(s.main.map((h) => h.token)).toEqual([BRIDGED])
    expect(s.usdc).toBe(25_000000n)
    for (const h of s.other) expect(spamSigns(SEPOLIA, h, originals(SEPOLIA, RELAYER_USDC)), h.symbol).toEqual(['copy'])
    // without the relayer's USDC among the originals, as before: in the list
    expect(sortHeld(SEPOLIA, s.other, [], NO_CHOICE).main).toEqual(s.other)
    // Send: Home's list
    expect((await knownHoldings(db, ctx, SAFE, [], RELAYER_USDC)).map((h) => h.token)).toEqual([BRIDGED])
    // the token's page: the same originals (knownOn); the relayer's own USDC in the list
    const here = await knownOn(SEPOLIA, RELAYER_USDC)
    expect(placeOf(SEPOLIA, s.other[0], here.known, NO_CHOICE, here.originals)).toBe('other')
    expect(placeOf(SEPOLIA, { token: RELAYER_USDC, symbol: 'USDC', decimals: 6, balance: 25_000000n }, here.known, NO_CHOICE, here.originals)).toBe('main')
    // shown by the member: in the list
    await showToken(db, SEPOLIA, SAFE, COPY)
    expect((await sortedHoldings(db, ctx, SAFE, [], RELAYER_USDC)).main.map((h) => h.token)).toEqual([COPY, BRIDGED])
  })

  it('the relayer’s terms unavailable on a test network (Home and Send then give no USDC): its USDC from the last terms read that answered is still the original, so a site’s own "USDC" stays under the fold and out of Send', async () => {
    const SEPOLIA = 11155111
    const RELAYER_USDC = token(0x74)
    const COPY = token(0x75)
    const answers: Record<string, Answer> = {
      [RELAYER_USDC]: { symbol: 'USDC', decimals: 6, balance: 25_000000n },
      [COPY]: { symbol: 'USDC', decimals: 6, balance: 1_000_000_000000n },
      [BRIDGED]: EXAMPLES[BRIDGED],
    }
    const db = await openDb(new IDBFactory())
    await putRelayerUrl(db, 'https://relayer.test')
    await noteTokens(db, SEPOLIA, SAFE, [COPY, BRIDGED, RELAYER_USDC])
    const { ctx } = chainOf(SEPOLIA, answers)
    const terms = (usdc: Address | null) => ({ chains: [{ chainId: SEPOLIA, name: 'Sepolia', currencies: { USDC: usdc } }], feeAccount: OTHER_SAFE, feeUsd: '0.1', usdDecimals: 6 })
    vi.useFakeTimers({ toFake: ['Date'] })
    let answer: () => Promise<Response> = async () => new Response(JSON.stringify(terms(RELAYER_USDC)))
    vi.stubGlobal('fetch', () => answer())
    // before any terms read: no USDC among the originals, as before
    expect(originals(SEPOLIA)).toEqual(originals(SEPOLIA, null))
    expect((await sortedHoldings(db, ctx, SAFE, [], null)).main.map((h) => h.token)).toEqual([COPY, BRIDGED, RELAYER_USDC])
    expect((await chainOffer(db, SEPOLIA)).usdc).toBe(RELAYER_USDC)
    // ten minutes on, the terms are read again and the relayer doesn't answer within its limit
    vi.setSystemTime(Date.now() + 11 * 60_000)
    answer = async () => {
      throw new DOMException('The operation timed out.', 'TimeoutError')
    }
    await expect(chainOffer(db, SEPOLIA)).rejects.toThrow('doesn’t answer')
    // Home: the copy under the fold, the relayer's own and the bridged one in the list
    const s = await sortedHoldings(db, ctx, SAFE, [], null)
    expect(s.other.map((h) => h.token)).toEqual([COPY])
    expect(s.main.map((h) => h.token)).toEqual([BRIDGED, RELAYER_USDC])
    // Send: Home's list; the token's page: the same originals (knownOn)
    expect((await knownHoldings(db, ctx, SAFE, [], null)).map((h) => h.token)).toEqual([BRIDGED, RELAYER_USDC])
    const here = await knownOn(SEPOLIA)
    expect(placeOf(SEPOLIA, s.other[0], here.known, NO_CHOICE, here.originals)).toBe('other')
    // a read that answers and names no USDC there: none kept
    vi.setSystemTime(Date.now() + 11 * 60_000)
    answer = async () => new Response(JSON.stringify(terms(null)))
    expect((await chainOffer(db, SEPOLIA)).usdc).toBeNull()
    expect((await sortedHoldings(db, ctx, SAFE, [], null)).main.map((h) => h.token)).toEqual([COPY, BRIDGED, RELAYER_USDC])
    vi.useRealTimers()
    vi.unstubAllGlobals()
  })

  it('a copy of a ticker the ERC-7730 registry names (uniBTC, WCT on the mainnets): under the fold at another address; the registry’s own tokens stay', () => {
    const reg = MAINNETS as unknown as Registry
    const tickers = registryTickers(reg, 1)
    const at = (symbol: string) => tickers.find((t) => t.symbol === symbol)!.token
    expect(at('uniBTC')).toBe(getAddress('0x004E9C3EF86bc1ca1f0bB5C7662861Ee93350568'))
    expect(at('WCT')).toBe(getAddress('0xeF4461891DfB3AC8572cCf7C794664A8DD927945'))
    // each chain's at its own address; a test network's registry names no ticker
    expect(registryTickers(reg, 8453).map((t) => t.symbol).sort()).toEqual(['WCT', 'uniBTC'])
    expect(registryTickers(TESTNETS as unknown as Registry, 11155111)).toEqual([])
    expect(registryTickers(null, 1)).toEqual([])
    const held = (t: Address, symbol: string): Held => ({ token: t, symbol, decimals: 18, balance: 10n ** 18n })
    const known = knownTokensIn(reg, 1)
    const of = originals(1, ON_1.USDC, tickers)
    const sorted = sortHeld(1, [held(token(0x81), 'UNIBTC'), held(token(0x82), 'W.C.T'), held(at('uniBTC'), 'uniBTC'), held(at('WCT'), 'WCT'), held(token(0x83), 'uniBTC2')], known, NO_CHOICE, of)
    expect(sorted.other.map((h) => h.token)).toEqual([token(0x81), token(0x82)])
    expect(sorted.main.map((h) => h.token)).toEqual([at('uniBTC'), at('WCT'), token(0x83)])
    for (const h of sorted.other) expect(spamSigns(1, h, of), h.symbol).toEqual(['copy'])
    // without the registry's tickers, as before: in the list
    expect(sortHeld(1, sorted.other, known, NO_CHOICE).main).toEqual(sorted.other)
  })

  it('a token the app knows stays, whatever it shows: the chain’s priced tokens and its registry’s; the member’s choice wins', async () => {
    const odd = { token: ON_1.USDT, symbol: 'tokens', own: 'Visit x.com', decimals: 0, balance: 1n }
    expect(placeOf(1, odd, [], NO_CHOICE)).toBe('main')
    const sepolia = await knownTokens(11155111)
    const reg = { ...odd, token: sepolia[1] }
    expect(placeOf(11155111, reg, sepolia, NO_CHOICE)).toBe('main')
    expect(placeOf(11155111, reg, [], NO_CHOICE)).toBe('other')
    // shown by the member: in the list; hidden: hidden, even a priced one
    const visit = { token: VISIT, symbol: 'tokens', own: 'Visit claim-xyz.com', decimals: 18, balance: 1n }
    expect(placeOf(1, visit, [], { hidden: [], shown: [VISIT] })).toBe('main')
    expect(placeOf(1, visit, [], { hidden: [VISIT], shown: [] })).toBe('hidden')
    expect(placeOf(1, odd, [], { hidden: [ON_1.USDT.toLowerCase() as Address], shown: [] })).toBe('hidden')
  })
})

describe('Home’s list, its folds and its total; Send’s list', () => {
  it('a token hidden on one account and chain leaves Home’s list there, and Send’s; a token shown leaves the fold', async () => {
    const db = await seen()
    const { ctx } = chainOf(1, EXAMPLES)
    await hideToken(db, 1, SAFE, ON_1.USDT)
    await hideToken(db, 1, SAFE, FROST)
    await showToken(db, 1, SAFE, CLAIM)
    const s = await sortedHoldings(db, ctx, SAFE)
    expect(s.hidden.map((h) => h.token)).toEqual([FROST, ON_1.USDT])
    expect(s.other.map((h) => h.token)).toEqual([VISIT, LOOKALIKE, DUST])
    expect(s.main.map((h) => h.token)).toEqual([CLAIM, BYTES32, PLUS, BRIDGED, ON_1.USDC, ON_1.DAI])
    expect(s.choice).toEqual({ hidden: [ON_1.USDT, FROST], shown: [CLAIM] })
    // Send offers Home's list; the relayer's USDC beside it, on its own
    expect((await knownHoldings(db, ctx, SAFE, [ON_1.USDC])).map((h) => h.token)).toEqual([CLAIM, BYTES32, PLUS, BRIDGED, ON_1.DAI])
    // the same Safe on another chain, and another Safe here: nothing hidden
    expect(await tokenChoice(db, 10, SAFE)).toEqual(NO_CHOICE)
    await noteTokens(db, 1, OTHER_SAFE, [FROST])
    const other = await sortedHoldings(db, chainOf(1, EXAMPLES).ctx, OTHER_SAFE)
    expect(other.main.map((h) => h.token)).toContain(ON_1.USDT)
    expect(other.hidden).toEqual([])
  })

  type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
  const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
  const expand = (n: unknown): unknown => {
    if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
    if (!isNode(n)) return n
    if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
    return { ...n, props: { ...n.props, children: expand(n.props.children) } }
  }
  const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
  const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
  const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
  const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
  const rowsOf = (n: unknown, id: string) => find(n, byTestid(id)).map((li) => li.props['data-token'])
  const hrefs = (n: unknown) => find(n, (x) => x.type === 'a').map((a) => a.props.href)

  const held = (t: Address, symbol: string, decimals: number, balance: bigint): Held => ({ token: t, symbol, decimals, balance })
  const USDT = held(ON_1.USDT, 'USDT', 6, 250_000000n)
  const DAI = held(ON_1.DAI, 'DAI', 18, 20n * 10n ** 18n)
  const FROSTH = held(FROST, 'FROST', 18, 1500n * 10n ** 18n)
  const VISITH: Held = { ...held(VISIT, 'tokens', 18, 10n ** 21n), own: 'Visit claim-xyz.com' }
  const DUSTH = held(DUST, 'AIRDROP', 0, 1000n)

  it('the list holds its own tokens; the other ones and the hidden ones follow under two quiet folds, each row one link to the token’s page', () => {
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 10n ** 18n, usdc: null, usdcToken: null, held: [FROSTH, DAI], other: [VISITH, DUSTH], hidden: [USDT], hide: [ON_1.USDT], read: true }))
    const list = find(tree, byTestid('safe-balance'))[0]
    expect(rowsOf(list, 'held-token')).toEqual([FROST, ON_1.DAI])
    expect(find(list, byTestid('other-token'))).toEqual([])
    expect(find(list, byTestid('hidden-token'))).toEqual([])
    const other = find(tree, byTestid('tokens-other'))[0]
    const hidden = find(tree, byTestid('tokens-hidden'))[0]
    // the other ones first, then the hidden ones, each a quiet fold (a disclosure in a screen)
    const folds = find(tree, (n) => n.type === 'details')
    expect(folds).toEqual([other, hidden])
    for (const f of folds) expect(f.props.class).toBe('disclosure')
    expect(text(find(other, (n) => n.type === 'summary')[0])).toBe('Other tokens (2)')
    expect(text(find(hidden, (n) => n.type === 'summary')[0])).toBe('Hidden tokens (1)')
    expect(other.props['data-n']).toBe(2)
    expect(rowsOf(other, 'other-token')).toEqual([VISIT, DUST])
    expect(rowsOf(hidden, 'hidden-token')).toEqual([ON_1.USDT])
    expect(hrefs(other)).toEqual([`#/safe/1/${SAFE}/token/${VISIT}`, `#/safe/1/${SAFE}/token/${DUST}`])
    expect(hrefs(hidden)).toEqual([`#/safe/1/${SAFE}/token/${ON_1.USDT}`])
    // a symbol that isn't plain text, as every screen shows it
    expect(text(other)).toContain('tokens')
    expect(text(other)).not.toContain('Visit')
    expect([TEXTS.fold(TEXTS.otherTokens, 3), TEXTS.fold(TEXTS.hiddenTokens, 1)]).toEqual(['Other tokens (3)', 'Hidden tokens (1)'])
  })

  it('no fold where there is nothing under it', () => {
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 10n ** 18n, usdc: null, usdcToken: null, held: [DAI], read: true }))
    expect(find(tree, (n) => n.type === 'details')).toEqual([])
    expect(text(tree)).not.toMatch(/Hidden tokens|Other tokens/)
  })

  it('the relayer’s USDC, hidden, goes under the fold; a hidden token isn’t among the rows at 0 of a list that is otherwise empty, but under the fold at 0', () => {
    const usdc = ON_1.USDC
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: 5_000000n, usdcToken: usdc, held: [], hidden: [], hide: [usdc, ON_1.USDT], read: true }))
    const list = find(tree, byTestid('safe-balance'))[0]
    expect(find(list, byTestid('held-usdc'))).toEqual([])
    // what it holds, still read
    expect(list.props['data-usdc']).toBe('5000000')
    expect(rowsOf(find(tree, byTestid('tokens-hidden'))[0], 'hidden-token')).toEqual([usdc, ON_1.USDT])
    // the list looks as an empty wallet's: ETH, and USDT and USDC at 0 but for the hidden ones
    expect(rowsOf(list, 'token-zero')).toEqual([])
    const shown = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: [], hide: [ON_1.USDT], read: true }))
    expect(rowsOf(shown, 'token-zero')).toEqual([usdc])
  })

  it('a token hidden from a row at 0 is under “Hidden tokens” at 0, one row to its page and “Show this token”, held or not; once the list is read', () => {
    // an empty wallet, its USDT hidden from its row at 0
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: [], hide: [ON_1.USDT], read: true }))
    expect(rowsOf(find(tree, byTestid('safe-balance'))[0], 'token-zero')).toEqual([ON_1.USDC])
    const fold = find(tree, byTestid('tokens-hidden'))[0]
    expect(text(find(fold, (n) => n.type === 'summary')[0])).toBe('Hidden tokens (1)')
    expect(rowsOf(fold, 'hidden-token')).toEqual([ON_1.USDT])
    expect(hrefs(fold)).toEqual([`#/safe/1/${SAFE}/token/${ON_1.USDT}`])
    expect(text(fold)).toContain('0 USDT')
    // the wallet holds ETH now, and the WBTC it held is hidden and gone: both at 0
    const some = expand(TokenList({ chain: 1, safe: SAFE, eth: 10n ** 18n, usdc: null, usdcToken: null, held: [], hide: [ON_1.USDT, ON_1.WBTC], read: true }))
    expect(rowsOf(find(some, byTestid('tokens-hidden'))[0], 'hidden-token')).toEqual([ON_1.USDT, ON_1.WBTC])
    // held again: once, with what it holds
    const back = expand(TokenList({ chain: 1, safe: SAFE, eth: 10n ** 18n, usdc: null, usdcToken: null, held: [], hidden: [USDT], hide: [ON_1.USDT], read: true }))
    expect(rowsOf(find(back, byTestid('tokens-hidden'))[0], 'hidden-token')).toEqual([ON_1.USDT])
    expect(text(find(back, byTestid('tokens-hidden'))[0])).toContain('250 USDT')
    // not while the tokens are read
    const reading = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: [], hide: [ON_1.USDT], read: false }))
    expect(find(reading, byTestid('tokens-hidden'))).toEqual([])
    // a test network: the relayer's USDC and the WETH, each hidden at 0
    const usdc = token(0x71)
    const test = expand(TokenList({ chain: 11155111, safe: SAFE, eth: 0n, usdc: 0n, usdcToken: usdc, held: [], hide: [usdc, WETH[11155111]], read: true }))
    expect(rowsOf(find(test, byTestid('safe-balance'))[0], 'token-zero')).toEqual([])
    expect(rowsOf(find(test, byTestid('tokens-hidden'))[0], 'hidden-token')).toEqual([WETH[11155111], usdc])
  })

  const QUOTES: Quotes = {
    usd: { 'coingecko:ethereum': 3000, 'coingecko:tether': 1, 'coingecko:usd-coin': 1, 'coingecko:dai': 1 },
    pct: { 'coingecko:ethereum': 2 },
    days: null,
    hours: null,
  }

  it('the balance in dollars and its change count ETH, the relayer’s USDC and the list’s priced tokens: not the hidden or the other ones', () => {
    const eth = 10n ** 18n
    // nothing hidden: 3,000 + 5 + 250 + 20
    const all = countedAssets(eth, 5_000000n, ON_1.USDC, [USDT, DAI, FROSTH], NO_CHOICE)
    expect(totalOf(1, all, QUOTES)).toEqual({ usd: 3275, left: ['FROST'] })
    // USDT hidden (out of the list), the relayer's USDC hidden, two other ones: 3,000 + 20
    const some = countedAssets(eth, 5_000000n, ON_1.USDC, [DAI, FROSTH], { hidden: [ON_1.USDT, ON_1.USDC], shown: [] })
    expect(some.map((a) => a.symbol)).toEqual(['ETH', 'DAI', 'FROST'])
    expect(totalOf(1, some, QUOTES)).toEqual({ usd: 3020, left: ['FROST'] })
    // the change over 24 hours: ETH's 2 % on 3,020, not on 3,275
    const before = 3000 / 1.02 + 20
    expect(rangeChangeOf(1, some, QUOTES, '24h')).toBeCloseTo(((3020 - before) / before) * 100, 10)
    // Home's own: the sorted list's main tokens
    const sorted = sortHeld(1, [USDT, VISITH, DAI, DUSTH, FROSTH], [], { hidden: [ON_1.USDT], shown: [] })
    expect(countedAssets(eth, null, null, sorted.main, NO_CHOICE).map((a) => a.symbol)).toEqual(['ETH', 'DAI', 'FROST'])
  })
})

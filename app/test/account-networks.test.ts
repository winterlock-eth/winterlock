// All networks to see, one network to act (#195): the networks an account is on, a team Safe's on
// each read with Home's balances in one read a network and kept for the switcher, where its signers
// differ; Home's total over every network; its rows a token on a network, the network's logo on the
// token's, its name in the logo's tip and for a screen reader, never under the symbol (Max's Q61,
// Q62, Q121); and the reads a refresh makes.

import { readFileSync } from 'node:fs'
import { type Address, decodeFunctionData, encodeFunctionResult, getAddress, multicall3Abi, parseEther, parseUnits } from 'viem'
import { afterEach, describe, expect, it } from 'vitest'
import { NETWORKS_STAND_IN, type SafeOn, accountNetworks, buildNetworks, byStanding, keepSafeNetworks, keptSafeNetworks, namesOf, readCtx, safeOn, safeReads, shownAs, shownName, signersDiffer } from '../src/lib/account-networks'
import { ctxFor } from '../src/lib/chain'
import { MULTICALL3 } from '../src/lib/chains'
import { sortedHoldings } from '../src/lib/held-tokens'
import { PRICED, type Quotes, rangeChangeOf, totalOf } from '../src/lib/prices'
import { soloSafe } from '../src/lib/solo'
import { HeldApart, type Holdings, TokenList, holdsApart } from '../src/screens/safe-shared'
import { ERC20_ABI } from '../src/lib/safe'
import { type CallHandler, ChainStandIn, revert } from './chain-stand-in'
import { freshDb, randAddress } from './helpers'

const SEPOLIA = 11155111
const owner = randAddress()
const wallet = soloSafe(owner)

afterEach(() => {
  NETWORKS_STAND_IN.length = 0
})

/** A build of mainnets, as the play page stands one in: Sepolia's chain read as Ethereum. */
const mainnets = () => NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })

describe('the networks an account is on', () => {
  it('the build’s: here Sepolia alone; the play page’s stand-in in its place', () => {
    expect(buildNetworks()).toEqual([SEPOLIA])
    mainnets()
    expect(buildNetworks()).toEqual([SEPOLIA, 42161, 8453])
    // shown as the networks they stand in for
    expect([SEPOLIA, 42161, 8453].map(shownAs)).toEqual([1, 42161, 8453])
    expect(namesOf(buildNetworks())).toBe('Ethereum, Arbitrum One and Base')
  })

  it('the wallet is on every network of the build; a team Safe on those the member has it on and those it stands on, in the build’s order', () => {
    mainnets()
    expect(accountNetworks(wallet, owner, [SEPOLIA])).toEqual([SEPOLIA, 42161, 8453])
    const team = randAddress()
    expect(accountNetworks(team, owner, [SEPOLIA])).toEqual([SEPOLIA])
    expect(accountNetworks(team, owner, [42161], [SEPOLIA])).toEqual([SEPOLIA, 42161])
    // a network the build doesn't use never shows
    expect(accountNetworks(team, owner, [SEPOLIA], [421614])).toEqual([SEPOLIA])
  })

  it('names in one phrase', () => {
    expect([namesOf([1]), namesOf([1, 42161]), namesOf([1, 42161, 8453]), namesOf([])]).toEqual(['Ethereum', 'Ethereum and Arbitrum One', 'Ethereum, Arbitrum One and Base', ''])
    // where none of them has something (#200)
    expect([namesOf([42161], 'or'), namesOf([42161, 8453], 'or')]).toEqual(['Arbitrum One', 'Arbitrum One or Base'])
    expect(shownName(SEPOLIA)).toBe('Sepolia')
  })
})

describe('a team Safe on each network', () => {
  const A = randAddress()
  const B = randAddress()
  const C = randAddress()

  it('stands where its threshold and signers answer; nowhere where neither does', () => {
    expect(safeOn(1, [2n, [A, B, C]])).toEqual({ chain: 1, threshold: 2, owners: [A, B, C] })
    for (const none of [[undefined, undefined], [0n, [A]], [1n, []], [undefined, [A]]]) expect(safeOn(1, none)).toBeNull()
  })

  it('its signers differ where the threshold or the set of signers does, never for their order', () => {
    const on = (chain: number, threshold: number, owners: Address[]): SafeOn => ({ chain, threshold, owners })
    expect(signersDiffer([on(1, 2, [A, B, C])])).toBe(false)
    expect(signersDiffer([on(1, 2, [A, B, C]), on(8453, 2, [C, B, A])])).toBe(false)
    expect(signersDiffer([on(1, 2, [A, B, C]), on(8453, 1, [A, B, C])])).toBe(true)
    expect(signersDiffer([on(1, 2, [A, B, C]), on(8453, 2, [A, B])])).toBe(true)
    expect(signersDiffer([on(1, 2, [A, B]), on(8453, 2, [A, C])])).toBe(true)
  })

  it('what Home read is kept for the switcher: a network read anew replaced, one not read kept', async () => {
    mainnets()
    const { db } = await freshDb()
    const safe = randAddress()
    expect(await keptSafeNetworks(db, safe)).toEqual([])
    await keepSafeNetworks(db, safe, [SEPOLIA, 42161, 8453], [{ chain: 42161, threshold: 1, owners: [A] }, { chain: SEPOLIA, threshold: 2, owners: [A, B] }])
    expect((await keptSafeNetworks(db, safe)).map((s) => s.chain)).toEqual([SEPOLIA, 42161])
    // Arbitrum One's endpoint didn't answer this time: what was kept of it stays
    await keepSafeNetworks(db, safe.toLowerCase(), [SEPOLIA, 8453], [{ chain: SEPOLIA, threshold: 2, owners: [A, B] }, { chain: 8453, threshold: 2, owners: [A, B] }])
    expect((await keptSafeNetworks(db, safe)).map((s) => s.chain)).toEqual([SEPOLIA, 42161, 8453])
  })
})

/** An ERC-20 token's reads, with its balance; any other call reverts. */
const erc20 =
  (balance: bigint, symbol: string, decimals: number): CallHandler =>
  (data) => {
    const d = decodeFunctionData({ abi: ERC20_ABI, data })
    const result = ({ balanceOf: balance, symbol, decimals } as Record<string, unknown>)[d.functionName]
    if (result === undefined) throw revert()
    return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result } as never)
  }
const usdcOn = (chain: number) => PRICED[chain].find((t) => t.symbol === 'USDC')!.token!
/** Each eth_call a chain answered, by whom it went to; and the calls each aggregate3 made. */
const calls = (chain: ChainStandIn) => chain.asked.filter((a) => a.method === 'eth_call').map((a) => getAddress(a.params[0].to))
const batches = (chain: ChainStandIn) =>
  chain.asked
    .filter((a) => a.method === 'eth_call' && getAddress(a.params[0].to) === MULTICALL3)
    .map((a) => decodeFunctionData({ abi: multicall3Abi, data: a.params[0].data ?? a.params[0].input }))
    .flatMap((d) => (d.functionName === 'aggregate3' ? [d.args[0].map((c) => getAddress(c.target))] : []))

describe('one read a network a refresh (#195)', () => {
  it('the wallet on another network: its ETH and the tokens the app knows there in one call, as on the network it acts on', async () => {
    const { db } = await freshDb()
    const arb = new ChainStandIn({ chainId: 42161 })
    arb.setBalance(wallet, parseEther('0.25'))
    arb.setContract(usdcOn(42161), erc20(parseUnits('1000', 6), 'USDC', 6))
    const ctx = arb.ctx()
    arb.asked.length = 0
    const h = await sortedHoldings(db, ctx, wallet)
    expect([h.eth, h.main.map((t) => [t.symbol, t.balance])]).toEqual([parseEther('0.25'), [['USDC', parseUnits('1000', 6)]]])
    // one eth_call: ETH, WETH, the priced tokens and the registry's, together
    expect(calls(arb)).toEqual([MULTICALL3])
  })

  it('a team Safe on another network: its threshold and signers in the same read, in a call of their own as a contract the app doesn’t know; two calls', async () => {
    const { db } = await freshDb()
    const arb = new ChainStandIn({ chainId: 42161 })
    const [a, b] = [randAddress(), randAddress()]
    const team = arb.addSafe({ owners: [a, b], threshold: 1, balance: parseEther('0.1') }).address
    const ctx = arb.ctx()
    arb.asked.length = 0
    const h = await sortedHoldings(db, ctx, team, [], null, safeReads(ctx, team))
    expect(safeOn(42161, h.also ?? [])).toEqual({ chain: 42161, threshold: 1, owners: [a, b] })
    expect(h.eth).toBe(parseEther('0.1'))
    expect(calls(arb)).toEqual([MULTICALL3, MULTICALL3])
    // the Safe's two reads never share the call of the contracts the app knows
    const [one, two] = batches(arb)
    const safeCall = [one, two].find((t) => t.includes(team))!
    expect(safeCall).toEqual([team, team])
    expect([one, two].find((t) => t !== safeCall)).not.toContain(team)
    // where no Safe stands at the address: none
    const base = new ChainStandIn({ chainId: 8453 })
    const baseCtx = base.ctx()
    expect(safeOn(8453, (await sortedHoldings(db, baseCtx, team, [], null, safeReads(baseCtx, team))).also ?? [])).toBeNull()
  })

  it('the play page’s stand-in reads a network the build doesn’t use through its own ctx, wherever the app reads it (ctxFor)', async () => {
    const { db } = await freshDb()
    const base = new ChainStandIn({ chainId: 8453 })
    const ctx = base.ctx()
    NETWORKS_STAND_IN.push({ chain: 8453, as: 8453, ctx: async () => ctx })
    expect((await readCtx(db, 8453)).chain.id).toBe(8453)
    // the one way every screen reads a network: a review, a Safe's view, a token's facts
    expect(await ctxFor(db, 8453)).toBe(ctx)
    await expect(readCtx(db, 42161)).rejects.toThrow('Arbitrum One is disabled in this build.')
    await expect(ctxFor(db, 42161)).rejects.toThrow('Arbitrum One is disabled in this build.')
    // outside the play page: the build's networks alone
    NETWORKS_STAND_IN.length = 0
    await expect(ctxFor(db, 8453)).rejects.toThrow('Base is disabled in this build.')
  })
})

describe('Home’s total over every network', () => {
  const quotes: Quotes = { usd: { 'coingecko:ethereum': 3000, 'coingecko:usd-coin': 1 }, pct: { 'coingecko:ethereum': 2, 'coingecko:usd-coin': 0 }, days: null, hours: null }

  it('each asset valued on its own network, a token a network doesn’t price left out', () => {
    const t = totalOf(1, [
      { token: null, symbol: 'ETH', decimals: 18, balance: parseEther('1') },
      { token: usdcOn(42161), symbol: 'USDC', decimals: 6, balance: parseUnits('1000', 6), chain: 42161 },
      // Ethereum's USDC address on Arbitrum One prices nothing there
      { token: usdcOn(1), symbol: 'USDX', decimals: 6, balance: parseUnits('5', 6), chain: 42161 },
    ], quotes)
    expect(t).toEqual({ usd: 4000, left: ['USDX'] })
    // the change over 24 hours: ETH's 2 % on its 3,000, USDC's none on its 1,000 on Arbitrum One
    expect(rangeChangeOf(1, [{ token: null, symbol: 'ETH', decimals: 18, balance: parseEther('1') }, { token: usdcOn(42161), symbol: 'USDC', decimals: 6, balance: parseUnits('1000', 6), chain: 42161 }], quotes, '24h')).toBeCloseTo(((4000 - (3000 / 1.02 + 1000)) / (3000 / 1.02 + 1000)) * 100, 6)
  })
})

/** A component's tree with every function component called; the elements whose class list has
 * `c`, or with test id `id`; an element's children; its text. */
type Node = { type: unknown; props: Record<string, unknown> & { children?: unknown; class?: string } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const byId = (id: string) => (n: Node) => n.props['data-testid'] === id
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))

describe('Home’s rows, a token on a network', () => {
  const SAFE = randAddress()
  const quotes: Quotes = { usd: { 'coingecko:ethereum': 3000, 'coingecko:usd-coin': 1 }, pct: { 'coingecko:ethereum': 1.24, 'coingecko:usd-coin': 0 }, days: null, hours: null }
  const usdc = (chain: number, n: string) => ({ token: usdcOn(chain), symbol: 'USDC', decimals: 6, balance: parseUnits(n, 6) })

  it('the same token on two networks is two rows (Q62), each with its network’s logo on the token’s, its name in the logo’s tip and for a screen reader alone (Q121)', () => {
    const tree = expand(
      TokenList({
        chain: 1,
        safe: SAFE,
        eth: parseEther('1'),
        usdc: null,
        usdcToken: null,
        held: [usdc(1, '320')],
        read: true,
        quotes,
        others: [
          { chain: 8453, eth: 0n, usdc: null, usdcToken: null, held: [] },
          { chain: 42161, eth: parseEther('0.25'), usdc: null, usdcToken: null, held: [usdc(42161, '1000')] },
        ],
      }),
    )
    const rows = find(tree, (n) => n.type === 'li')
    // Base's ETH at 0 has no row; Ethereum's, the network Home acts on, has
    expect(rows.map((r) => [r.props['data-chain'], text(find(r, classed('list-row__title'))[0])])).toEqual([
      [1, 'ETH'],
      [1, 'USDC'],
      [42161, 'ETH'],
      [42161, 'USDC'],
    ])
    expect(rows.map((r) => text(find(r, byId('row-network'))[0]))).toEqual(['Ethereum', 'Ethereum', 'Arbitrum One', 'Arbitrum One'])
    // the badge: the network's logo in the logo's box, decoration
    const [art] = find(rows[3], classed('token-row__art'))
    const badge = kids(art)[1] as Node
    expect([badge.type, badge.props.class, badge.props['data-chain'], badge.props['aria-hidden'], badge.props.title]).toEqual(['img', 'net-logo token-row__net', '42161', 'true', 'Arbitrum One'])
    // no name in sight: the symbol, the name for a screen reader after it, the change under them
    const [main] = find(rows[3], classed('list-row__main'))
    expect((kids(main) as Node[]).map((k) => [k.props.class, text(k)])).toEqual([
      ['list-row__title', 'USDC'],
      ['sr-only', 'Arbitrum One'],
      ['list-row__meta', '+0.00%'],
    ])
    expect(text(find(rows[0], classed('list-row__main'))[0])).toMatch(/^ETHEthereum\s*\+1\.24%$/)
    expect(find(tree, classed('token-row__head'))).toEqual([])
    // each row opens the token's page on its own network, the page on the Home that lists it (#195)
    expect(find(rows[3], classed('token-row'))[0].props.href).toBe(`#/safe/1/${SAFE}/token/${usdcOn(42161)}/42161`)
    expect(find(rows[1], classed('token-row'))[0].props.href).toBe(`#/safe/1/${SAFE}/token/${usdcOn(1)}`)
    // the list's figures stay the network Home acts on
    const [list] = find(tree, byId('safe-balance'))
    expect(list.props['data-wei']).toBe(parseEther('1').toString())
    expect(find(tree, byId('held-eth'))).toHaveLength(1)
  })

  it('held nowhere: the rows at 0 once, on the network Home acts on', () => {
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: [], read: true, others: [{ chain: 42161, eth: 0n, usdc: null, usdcToken: null, held: [] }] }))
    expect(find(tree, (n) => n.type === 'li').map((r) => [r.props['data-chain'], text(find(r, classed('list-row__title'))[0])])).toEqual([
      [1, 'ETH'],
      [1, 'USDT'],
      [1, 'USDC'],
    ])
    // held on another network: none at 0
    const some = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: [], read: true, others: [{ chain: 42161, eth: 1n, usdc: null, usdcToken: null, held: [] }] }))
    expect(find(some, byId('token-zero'))).toHaveLength(0)
  })

  it('hidden and other tokens of each network under the folds, on their networks', () => {
    const dust = { token: randAddress(), symbol: 'VISIT', decimals: 18, balance: 1n }
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 1n, usdc: null, usdcToken: null, held: [], read: true, others: [{ chain: 42161, eth: 0n, usdc: null, usdcToken: null, held: [], other: [dust] }] }))
    const [fold] = find(tree, byId('tokens-other'))
    expect(find(fold, (n) => n.type === 'li').map((r) => r.props['data-chain'])).toEqual([42161])
  })

  it('the design copy: the logo’s box, the badge on the coin’s rim; no line for the symbol and its change, as no name stands under them (Q121)', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const rule = (selector: string) => {
      const at = css.indexOf(`\n${selector} {`)
      expect(at, selector).toBeGreaterThan(-1)
      return css.slice(at, css.indexOf('}', at))
    }
    expect(rule('.token-row__art')).toContain('width: var(--logo-size);')
    expect(rule('.token-row__net')).toContain('position: absolute;')
    expect(css).not.toContain('\n.token-row__head {')
    // the letter-disc marks of the mainnets are gone; a test network keeps its own
    expect(css).not.toContain('.net-mark--ethereum')
    expect(rule('.net-mark--sepolia::before')).toContain('content: "S";')
  })
})

describe('funds where a team Safe doesn’t stand (#200)', () => {
  const SAFE = randAddress()
  const quotes: Quotes = { usd: { 'coingecko:ethereum': 3000, 'coingecko:usd-coin': 1 }, pct: { 'coingecko:ethereum': 1.24, 'coingecko:usd-coin': 0 }, days: null, hours: null }
  const net = (chain: number, h: Partial<Holdings> = {}): Holdings => ({ chain, eth: 0n, usdc: null, usdcToken: null, held: [], ...h })
  const usdc = (chain: number, n: string) => ({ token: usdcOn(chain), symbol: 'USDC', decimals: 6, balance: parseUnits(n, 6) })
  const stands: SafeOn = { chain: 1, threshold: 1, owners: [randAddress()] }

  it('by standing: a team Safe’s networks where it stands with its tokens; where it doesn’t and its address holds something, apart; the wallet’s every one, none apart', () => {
    const read = [
      { chain: 1, on: stands, n: net(1, { eth: 1n }) },
      { chain: 42161, on: null, n: net(42161, { held: [usdc(42161, '250')] }) },
      null,
      { chain: 8453, on: null, n: net(8453) },
    ]
    const team = byStanding(read, false, (r) => holdsApart(r.n))
    expect([team.on.map((r) => r.chain), team.apart.map((r) => r.chain)]).toEqual([[1], [42161]])
    // the Winterlock Wallet can be created at its address on any network: every one it answered on is its own
    const wallet = byStanding(read, true, (r) => holdsApart(r.n))
    expect([wallet.on.map((r) => r.chain), wallet.apart]).toEqual([[1, 42161, 8453], []])
  })

  it('holds something to list apart: ETH, the relayer’s USDC unless hidden, a token in the list; never a token hidden or one that looks like spam alone', () => {
    const relayerUsdc = randAddress()
    expect(holdsApart(net(42161))).toBe(false)
    expect(holdsApart(net(42161, { eth: 1n }))).toBe(true)
    expect(holdsApart(net(42161, { usdc: 5n, usdcToken: relayerUsdc }))).toBe(true)
    expect(holdsApart(net(42161, { usdc: 5n, usdcToken: relayerUsdc, hide: [relayerUsdc] }))).toBe(false)
    expect(holdsApart(net(42161, { held: [usdc(42161, '1')] }))).toBe(true)
    expect(holdsApart(net(42161, { other: [{ token: randAddress(), symbol: 'VISIT', decimals: 18, balance: 1n }], hidden: [usdc(42161, '1')] }))).toBe(false)
  })

  it('the group: its heading, a row a token on its network, each opening nothing, valued where it has a price; one note naming the networks', () => {
    const tree = expand(HeldApart({ apart: [net(42161, { held: [usdc(42161, '250')] }), net(8453, { eth: parseEther('0.1') })], quotes }))
    const [group] = find(tree, byId('held-apart'))
    expect([group.type, group.props.class, group.props['aria-labelledby']]).toEqual(['section', 'held-apart', 'held-apart-head'])
    const [head] = find(group, classed('held-apart__head'))
    expect([head.type, head.props.id, text(head)]).toEqual(['h2', 'held-apart-head', 'Not in the balance'])
    const rows = find(group, byId('held-apart-token'))
    expect(rows.map((r) => [r.props['data-chain'], text(find(r, classed('list-row__title'))[0]), text(find(r, byId('row-network'))[0])])).toEqual([
      [42161, 'USDC', 'Arbitrum One'],
      [8453, 'ETH', 'Base'],
    ])
    // no link, no button, no href anywhere: nothing acts where no Safe stands
    expect(find(group, (n) => n.type === 'a' || n.type === 'button' || 'href' in n.props || 'onClick' in n.props)).toEqual([])
    expect(rows.map((r) => (kids(r)[0] as Node).props.class)).toEqual(['list-row token-row', 'list-row token-row'])
    // the network's logo on the token's, and the value where it has a price
    expect(find(rows[1], classed('token-row__net'))).toHaveLength(1)
    expect(rows.flatMap((r) => find(r, byId('token-value'))).map((v) => v.props['data-usd'])).toEqual(['250.00', '300.00'])
    const [note] = find(group, classed('held-apart__note'))
    expect(text(note)).toBe('No Safe is set up at this address on Arbitrum One or Base, so these funds can’t be moved yet.')
    expect(text(expand(HeldApart({ apart: [net(42161, { held: [usdc(42161, '250')] })] })))).toMatch(/on Arbitrum One, so these funds can’t be moved yet\.$/)
    // without prices: the amounts alone
    expect(find(expand(HeldApart({ apart: [net(42161, { held: [usdc(42161, '250')] })], quotes: null })), byId('token-value'))).toEqual([])
  })

  it('nothing where nothing is held apart', () => {
    expect(HeldApart({ apart: [] })).toBeNull()
    expect(HeldApart({ apart: [net(42161), net(8453, { other: [{ token: randAddress(), symbol: 'VISIT', decimals: 18, balance: 1n }] })] })).toBeNull()
  })

  it('Home’s token rows still open their pages: a row without a link only where no href is given', () => {
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 1n, usdc: null, usdcToken: null, held: [], read: true }))
    expect(find(tree, classed('token-row')).map((r) => [r.type, r.props.class])).toEqual([['a', 'list-row list-row--link token-row']])
  })

  it('the design copy: the group’s heading at the label size, muted; its note at the small size, muted', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const rule = (selector: string) => {
      const at = css.indexOf(`\n${selector} {`)
      expect(at, selector).toBeGreaterThan(-1)
      return css.slice(at, css.indexOf('}', at))
    }
    expect(rule('.held-apart')).toContain('gap: var(--space-1);')
    expect(rule('.held-apart__head')).toContain('font-size: var(--text-label);')
    expect(rule('.held-apart__head')).toContain('color: var(--text-muted);')
    expect(rule('.held-apart__note')).toContain('font-size: var(--text-small);')
    expect(rule('.held-apart__note')).toContain('color: var(--text-muted);')
  })
})

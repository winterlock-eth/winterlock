// A token's contract, where a screen names a token by its symbol: in a transaction's details a
// described amount names its token by a link beside it (readable.tsx, CallReading), and a token's
// page shows it whole (token.tsx); Home's token rows have no tip since 14 Dec, each row one link to
// the token's page (safe-shared.tsx, TokenList). The address stands whole with its copy icon, the
// link to the explorer under it (ui.tsx, ExplorerAddr) says it whole in its name and opens a new tab. Nothing here renders preact: the components are called as functions
// and their trees walked.

import { readFileSync } from 'node:fs'
import { h } from 'preact'
import { encodeFunctionData, getAddress, parseAbi } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { chainById } from '../src/lib/chains'
import { type Registry, registry } from '../src/lib/erc7730'
import { type Part, callKey, parts } from '../src/lib/readable'
import { bundledSelectors } from '../src/lib/selectors'
import { safeTx } from '../src/lib/safe'
import { CallReading, type Reads } from '../src/screens/readable'
import { TEXTS, TokenList, tokenPage } from '../src/screens/safe-shared'
import { ExplorerAddr } from '../src/ui'
import { randAddress } from './helpers'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useId: () => 'tip-id',
  useState: (v: unknown) => [v, () => {}],
}))

const SEPOLIA = 11155111
const CHAINS = [
  { id: SEPOLIA, base: 'https://sepolia.etherscan.io' },
  { id: 1, base: 'https://etherscan.io' },
  { id: 42161, base: 'https://arbiscan.io' },
  { id: 8453, base: 'https://basescan.org' },
  { id: 84532, base: 'https://sepolia.basescan.org' },
]
const WETH = getAddress('0xfff9976782d46cc05630d1f6ebab18b2324d6b14')
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OLD = /own symbol/

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
/** A component's tree with every function component called. */
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const links = (n: unknown) => find(n, (x) => x.type === 'a')

/** The link to `token` on `base`'s explorer, as ExplorerAddr draws it. */
function expectLink(a: Node, base: string, token: string) {
  expect(a.props.href).toBe(`${base}/address/${token}`)
  expect(a.props.target).toBe('_blank')
  expect(String(a.props.rel).split(' ').sort()).toEqual(['noopener', 'noreferrer'])
  // the whole address in its name, the new tab's mark after its words
  expect(a.props['aria-label']).toBe(`${token} on the explorer (opens in a new tab)`)
  expect(text(a)).toBe('View on the explorer')
  const [mark] = find(a, (x) => x.type === 'svg')
  expect(mark.props['aria-hidden']).toBe('true')
  expect(String((find(mark, (x) => x.type === 'use')[0].props as { href: string }).href)).toMatch(/#nav-external$/)
}

describe('the link to a token’s contract', () => {
  it('opens the address on the explorer of the chain it is on: Sepolia, Ethereum, Arbitrum One, Base and Base Sepolia', () => {
    for (const c of CHAINS) {
      const token = randAddress()
      expect(chainById(c.id).explorer).toBe(c.base)
      const tree = expand(h(ExplorerAddr, { chain: c.id, address: token }))
      // whole over the link
      expect(find(tree, classed('addr-blocks')).map(text)).toEqual([token])
      expectLink(links(tree)[0], c.base, token)
    }
  })
})

describe('Home’s token rows', () => {
  const held = (token: `0x${string}`) => [{ token, symbol: 'WETH', decimals: 18, balance: 10n ** 17n }]

  it('each row is one link to the token’s page, ETH’s at “native”; no tip on a symbol (the contract is on the page)', () => {
    for (const c of CHAINS) {
      const usdc = randAddress()
      const weth = randAddress()
      const tree = expand(TokenList({ chain: c.id, safe: SAFE, eth: 10n ** 18n, usdc: 5n, usdcToken: usdc, held: held(weth), read: true }))
      expect(find(tree, classed('term__tip'))).toEqual([])
      expect(find(tree, classed('term'))).toEqual([])
      const rows = find(tree, (n) => n.type === 'li')
      expect(rows).toHaveLength(3)
      // the whole row the link, inside its list item, which keeps the row's test id and token
      const linksIn = rows.map((li) => links(li))
      expect(linksIn.map((l) => l.length)).toEqual([1, 1, 1])
      expect(linksIn.map(([a]) => a.props.href)).toEqual([`#/safe/${c.id}/${SAFE}/token/native`, `#/safe/${c.id}/${SAFE}/token/${usdc}`, `#/safe/${c.id}/${SAFE}/token/${weth}`])
      expect(linksIn.map(([a]) => a.props.class)).toEqual(Array(3).fill('list-row list-row--link token-row'))
      expect(rows[2].props).toMatchObject({ 'data-testid': 'held-token', 'data-token': weth })
      // no link inside a link: the explorer's is on the page
      expect(linksIn.flat().flatMap((a) => links(kids(a)))).toEqual([])
      expect(find(tree, (n) => n.props['data-testid'] === 'explorer-addr')).toEqual([])
      // the symbol plain words
      expect(find(tree, classed('list-row__title')).map(text)).toEqual(['ETH', 'USDC', 'WETH'])
    }
    // tokenPage, the route the rows link to
    expect(tokenPage(1, SAFE, null)).toBe(`/safe/1/${SAFE}/token/native`)
    expect(tokenPage(1, SAFE, WETH)).toBe(`/safe/1/${SAFE}/token/${WETH}`)
  })

  it('a token at 0 on an empty wallet links to its page too', () => {
    const tree = expand(TokenList({ chain: 1, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: [], read: true }))
    const zero = find(tree, (n) => n.props['data-testid'] === 'token-zero')
    expect(zero).toHaveLength(2)
    expect(zero.map((li) => links(li)[0].props.href)).toEqual([`#/safe/1/${SAFE}/token/0xdAC17F958D2ee523a2206206994597C13D831ec7`, `#/safe/1/${SAFE}/token/0xA0b86991c6218b36c1d19D4a2e9Eb0cE3606eB48`])
  })

  it('the amount’s title: the exact amount and the token’s address; the old words gone', () => {
    const tree = expand(TokenList({ chain: SEPOLIA, safe: SAFE, eth: 0n, usdc: null, usdcToken: null, held: held(WETH), read: true }))
    expect(text(tree)).not.toMatch(OLD)
    expect(JSON.stringify(TEXTS)).not.toMatch(OLD)
    expect(JSON.stringify(TEXTS)).not.toMatch(/The token’s contract:/)
    expect(TEXTS.heldTitle('0.1', 'WETH', WETH)).toBe(`0.1 WETH, the token at ${WETH}`)
    expect(find(tree, (n) => n.props.title === `0.1 WETH, the token at ${WETH}`)).toHaveLength(1)
  })
})

describe('a transaction’s details', () => {
  const unwrap = encodeFunctionData({ abi: parseAbi(['function withdraw(uint256 wad)']), functionName: 'withdraw', args: [10n ** 16n] })

  /** What a screen reads of WETH's withdraw on `chain`, the token's symbol and decimals from the chain. */
  function reads(chain: number, reg: Registry, part: Part): Reads {
    return {
      found: { parts: [part], typed: null, addresses: [], inline: { ens: new Set(), registry: new Set() }, tokens: [WETH] },
      ctx: { safe: SAFE, wallet: false, chain, reg, tokens: { [WETH.toLowerCase()]: { symbol: 'WETH', decimals: 18 } }, names: {} },
      looked: {},
      names: new Map(),
      byKey: new Map([[callKey(part.to, part.value, part.data), part]]),
    }
  }

  it('a described amount names its token by a link to the contract on the chain’s explorer, without “the token’s own symbol”', async () => {
    const [reg, list] = await Promise.all([registry(), bundledSelectors()])
    const [part] = parts(reg, list, SEPOLIA, SAFE, safeTx({ to: WETH, value: 0n, data: unwrap, nonce: 0n }))
    expect(part.result).toMatchObject({ reading: { intent: 'Unwrap' } })
    // Sepolia's, as the registry reads it; the others with the same reading, each on its own explorer
    for (const c of CHAINS) {
      const tree = expand(CallReading({ reads: reads(c.id, reg, part), k: callKey(part.to, part.value, part.data) }))
      const [own] = find(tree, (n) => n.props['data-testid'] === 'readable-token-own')
      // whole, as a signing screen shows what is signed
      expect(text(find(own, (n) => n.type === 'strong')[0])).toBe('0.01 WETH')
      expect(find(own, classed('addr-blocks')).map(text)).toEqual([WETH])
      expect(text(tree)).not.toMatch(OLD)
      const [a] = links(own)
      expectLink(a, c.base, WETH)
    }
  })
})

describe('the old words', () => {
  it('are gone from the screens that named a token by its symbol', () => {
    for (const f of ['../src/screens/safe-shared.tsx', '../src/screens/readable.tsx'])
      expect(readFileSync(new URL(f, import.meta.url), 'utf8')).not.toMatch(/own symbol/)
  })
})

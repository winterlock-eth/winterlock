// Token logos (lib/token-logos.ts, #177): every token PRICED prices has its logo on its chain, a file
// in the design copy's token-logos/ named by chain and address; one is picked by chain and address,
// never by symbol, and a token with no file has none; the logos with no coin of their own stand on a
// disc, as token-logos/NOTICE lists them. Home's token rows show the logo, or else the letter disc.
// Nothing here renders preact: TokenList is called as a function and its tree walked.

import { readFileSync, readdirSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { getAddress } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { PRICED } from '../src/lib/prices'
import { ON_DISC, tokenLogo } from '../src/lib/token-logos'
import { TokenList } from '../src/screens/safe-shared'
import { randAddress } from './helpers'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useId: () => 'tip-id',
}))

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const DIR = fileURLToPath(new URL('../../design/token-logos/', import.meta.url))
const NOTICE = readFileSync(`${DIR}NOTICE`, 'utf8')
const FILES = readdirSync(DIR).filter((f) => f.endsWith('.svg'))
const nameOf = (chain: number, token: string | null) => `${chain}-${token ? token.toLowerCase() : 'native'}`
const byChain = (chain: number, symbol: string) => PRICED[chain].find((t) => t.symbol === symbol)!.token
const prices = (chain: number, symbol: string) => PRICED[chain].some((t) => t.symbol === symbol)

describe('token logos', () => {
  it('every token PRICED prices has its logo on its chain: Ethereum, Arbitrum One and Base', () => {
    expect(Object.keys(PRICED).map(Number).sort((a, b) => a - b)).toEqual([1, 8453, 42161])
    const symbols: Record<number, string[]> = { 1: ['ETH', 'USDT', 'USDC', 'WETH', 'DAI', 'WBTC'], 42161: ['ETH', 'USDT', 'USDC', 'WETH', 'DAI', 'WBTC'], 8453: ['ETH', 'USDC', 'WETH'] }
    for (const [chain, tokens] of Object.entries(PRICED)) {
      expect(tokens.map((t) => t.symbol)).toEqual(symbols[Number(chain)])
      for (const t of tokens) {
        const name = nameOf(Number(chain), t.token)
        expect(FILES, `${t.symbol} on ${chain}`).toContain(`${name}.svg`)
        expect(tokenLogo(Number(chain), t.token)?.src, `${t.symbol} on ${chain}`).toMatch(new RegExp(`${name}\\.svg$`))
      }
    }
  })

  it('picks a logo by chain and address, whatever the address’s case; none for a token without a file', () => {
    const usdt = byChain(1, 'USDT')!
    expect(tokenLogo(1, usdt)).toEqual(tokenLogo(1, usdt.toLowerCase() as `0x${string}`))
    // the same address on a chain with no file for it, a test network's coin, a token no file names
    expect(tokenLogo(11155111, usdt)).toBeNull()
    expect(tokenLogo(11155111, null)).toBeNull()
    expect(tokenLogo(1, randAddress())).toBeNull()
    // WETH has one address on Base and Base Sepolia, and a file on Base only
    expect(byChain(8453, 'WETH')).toBe('0x4200000000000000000000000000000000000006')
    expect(tokenLogo(8453, byChain(8453, 'WETH'))!.src).toMatch(/\/8453-0x4200000000000000000000000000000000000006\.svg$/)
    expect(tokenLogo(84532, byChain(8453, 'WETH'))).toBeNull()
  })

  it('a token on several chains has the same drawing on each', () => {
    for (const t of PRICED[1]) {
      const drawing = readFileSync(`${DIR}${nameOf(1, t.token)}.svg`, 'utf8')
      for (const chain of [42161, 8453]) if (prices(chain, t.symbol)) expect(readFileSync(`${DIR}${nameOf(chain, byChain(chain, t.symbol))}.svg`, 'utf8'), `${t.symbol} on ${chain}`).toBe(drawing)
    }
  })

  it('the logos with no coin of their own stand on a disc, ETH, USDT and DAI, as NOTICE lists them; USDC, WETH and WBTC draw their own', () => {
    const start = NOTICE.indexOf('never recoloured:\n')
    const list = NOTICE.slice(start, NOTICE.indexOf('\n\n', start))
    const listed = [...list.matchAll(/^ {2}(\d+-(?:native|0x[0-9a-f]{40}))\.svg /gm)].map((m) => m[1])
    expect(listed).toHaveLength(7)
    expect(new Set(listed)).toEqual(ON_DISC)
    for (const chain of [1, 42161, 8453]) {
      const has = (symbol: string) => prices(chain, symbol)
      for (const symbol of ['ETH', 'USDT', 'DAI'].filter(has)) expect(tokenLogo(chain, byChain(chain, symbol))!.disc, `${symbol} on ${chain}`).toBe(true)
      for (const symbol of ['USDC', 'WETH', 'WBTC'].filter(has)) expect(tokenLogo(chain, byChain(chain, symbol))!.disc, `${symbol} on ${chain}`).toBe(false)
    }
  })

  it('NOTICE names every file, from web3icons at a pinned commit or SmolDapp’s tokenAssets', () => {
    for (const f of FILES) expect(NOTICE, f).toMatch(new RegExp(`^ {4}${f.replace('.', '\\.')}$`, 'm'))
    expect(NOTICE).toContain('packages/core/src/svgs/tokens/branded/<name> at the tag @web3icons/core@4.0.62 (commit\nfa69d7cacf4c819f988523b3190c255c422acbb5)')
  })
})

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
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
/** Each token row's mark: its logo's file and whether it stands on a disc, or its letter; on
 * Home, in the box that holds the network's logo on it (.token-row__art). */
const marks = (tree: unknown) =>
  find(tree, classed('token-row')).map((row) => {
    const first = kids(row)[0] as Node
    const mark = classed('token-row__art')(first) ? (kids(first)[0] as Node) : first
    if (mark.type === 'img') return { file: String(mark.props.src).split('/').pop(), disc: classed('token-row__logo--disc')(mark), alt: mark.props.alt }
    expect(classed('token-row__mark')(mark)).toBe(true)
    return { letter: kids(mark).join('') }
  })

describe('Home’s token rows', () => {
  const held = (chain: number, ...symbols: string[]) => symbols.map((s) => ({ token: getAddress(byChain(chain, s)!), symbol: s, decimals: 6, balance: 5n }))

  it('show each priced token’s logo, ETH’s, USDT’s and DAI’s on a disc; a token with none its letter', () => {
    for (const chain of [1, 42161, 8453]) {
      const usdc = byChain(chain, 'USDC')!
      const others = ['USDT', 'WETH', 'DAI', 'WBTC'].filter((s) => prices(chain, s))
      const other = { token: randAddress(), symbol: 'FROST', decimals: 18, balance: 1n }
      const tree = expand(TokenList({ safe: SAFE, chain, eth: 10n ** 18n, usdc: 5n, usdcToken: usdc, held: [...held(chain, ...others), other], read: true }))
      expect(marks(tree)).toEqual([
        { file: `${nameOf(chain, null)}.svg`, disc: true, alt: '' },
        { file: `${nameOf(chain, usdc)}.svg`, disc: false, alt: '' },
        ...others.map((s) => ({ file: `${nameOf(chain, byChain(chain, s))}.svg`, disc: ['USDT', 'DAI'].includes(s), alt: '' })),
        { letter: 'F' },
      ])
    }
  })

  it('a wallet that holds nothing on Ethereum: ETH, USDT and USDC at 0, each with its logo; on Base, which prices no USDT, ETH and USDC', () => {
    const tree = expand(TokenList({ safe: SAFE, chain: 1, eth: 0n, usdc: null, usdcToken: null, held: [], read: true }))
    expect(marks(tree).map((m) => m.file)).toEqual(['1-native.svg', '1-0xdac17f958d2ee523a2206206994597c13d831ec7.svg', '1-0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48.svg'])
    const base = expand(TokenList({ safe: SAFE, chain: 8453, eth: 0n, usdc: null, usdcToken: null, held: [], read: true }))
    expect(marks(base).map((m) => m.file)).toEqual(['8453-native.svg', '8453-0x833589fcd6edb6e08f4c7c32d4f71b54bda02913.svg'])
  })

  it('on a test network, where no file names its tokens, every row keeps its letter', () => {
    const tree = expand(TokenList({ safe: SAFE, chain: 11155111, eth: 1n, usdc: 5n, usdcToken: randAddress(), held: [{ token: byChain(1, 'USDT')!, symbol: 'USDT', decimals: 6, balance: 1n }], read: true }))
    expect(marks(tree)).toEqual([{ letter: 'E' }, { letter: 'U' }, { letter: 'U' }])
  })
})

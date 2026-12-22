// A token's page (#170; screens/token.tsx; design/components.css, 47): its route from Home's rows,
// and what it shows for a priced token, for ETH, and for a token without a price: the amount held,
// its value, the price with its change over the range and C's control, the price over the range on
// the token's band, last in the head, scaled in steps of 0.01 % and its range in words, Send and
// Receive, the network and the contract; Send off where Home's is, with Home's reason (#192); what
// it reads, in one call (#195). Nothing here renders preact: the components are called as
// functions and their trees walked, the screen's frame left out and its children kept.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import type { VNode } from 'preact'
import { type Address, type Hex, decodeFunctionData, encodeFunctionResult, getAddress, multicall3Abi } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { page } from '../src/play/catalog'
import { CatalogSend } from '../src/play/catalog-send'
import type { Ctx } from '../src/lib/chain'
import { MULTICALL3, chainById } from '../src/lib/chains'
import { networkLogo } from '../src/lib/site-chains'
import { ERC20_ABI } from '../src/lib/safe'
import { type SafeAccount, openDb } from '../src/lib/db'
import type { Place } from '../src/lib/hidden-tokens'
import { DAYS, HOURS, PRICED, type Quotes, type Range, TOKEN_BAND, nearestPoint, oneOf, pointTimeText, quotesFor, rangeRidgeOf, rangeSetting, ridgeShape } from '../src/lib/prices'
import { FLAT_TOKEN, STATES } from '../src/play/states'
import { CHAIN, FROST, USDC as PLAY_USDC, WALLET, network, standIns } from '../src/play/world'
import { TokenScreen, TokenView, knownLabel, readToken, routeToken, stepPoint } from '../src/screens/token'
import { flatTokenPage } from '../src/screens/wallet-shell'
import { Screen } from '../src/ui'
import { type CallHandler, ChainStandIn, revert } from './chain-stand-in'
import { freshDb } from './helpers'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
  // the app's state, for TokenScreen: this signer
  useContext: () => ({ safeAccount: { owner: '0x00000000000000000000000000000000000000a1' }, env: {} }),
}))

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const USDC_1 = PRICED[1][2].token!
const OTHER: Address = getAddress('0x00000000000000000000000000000000000c0ffe')
const SEPOLIA = 11155111

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
/** A component's tree with every function component called; the screen as a <main> of its children. */
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (n.type === Screen) return { type: 'main', props: { ...n.props, children: expand(n.props.children) } }
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
const one = (tree: unknown, id: string) => find(tree, byTestid(id))[0]
/** The words a sighted person reads, the thin space after the change's arrow left out. */
const seen = (n: unknown): string => (isNode(n) && classed('sr-only')(n) ? '' : typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(seen).join('') : kids(n).map(seen).join(''))
const shown = (n: unknown) => seen(n).replace(' ', '')

const ramp = (from: number, step: number, n: number) => Array.from({ length: n }, (_, i) => from + i * step)
const QUOTES: Quotes = {
  usd: { 'coingecko:ethereum': 3214.37, 'coingecko:usd-coin': 0.9999 },
  pct: { 'coingecko:ethereum': 1.24, 'coingecko:usd-coin': -0.01 },
  days: { 'coingecko:ethereum': ramp(2900, 10, DAYS), 'coingecko:usd-coin': ramp(1, 0, DAYS) },
  hours: { 'coingecko:ethereum': ramp(3180, 1, HOURS), 'coingecko:usd-coin': ramp(0.9999, 0, HOURS) },
}

function view(p: { chain?: number; token: Address | null; balance?: bigint | null; quotes?: Quotes | null; range?: Range; label?: { symbol: string; decimals: number } | null; choose?: (r: Range) => void; noSend?: string | null; activity?: string; place?: Place | null; toggle?: () => void; at?: number | null; point?: (i: number | null) => void; now?: number; error?: string }) {
  const chain = p.chain ?? 1
  const label = p.label === undefined ? knownLabel(chain, p.token) : p.label
  return expand(
    TokenView({ chain, safe: SAFE, token: p.token, label, balance: p.balance === undefined ? 0n : p.balance, quotes: 'quotes' in p ? p.quotes : QUOTES, range: p.range ?? '24h', choose: p.choose ?? (() => {}), noSend: 'noSend' in p ? p.noSend : null, activity: p.activity, place: p.place, toggle: p.toggle, at: p.at, point: p.point ?? (() => {}), now: p.now, error: p.error }),
  ) as Node
}

describe('the route', () => {
  const dev = {} as SafeAccount
  it('/safe/<chain>/<safe>/token/<address or native> opens the token’s page, back to the Safe’s home', () => {
    const at = page(`/safe/1/${SAFE}/token/${USDC_1}`, dev) as VNode<Record<string, unknown>>
    expect(at.type).toBe(TokenScreen)
    expect(at.props).toMatchObject({ chain: 1, safe: SAFE, token: USDC_1 })
    expect((page(`/safe/1/${SAFE}/token/native`, dev) as VNode<Record<string, unknown>>).props.token).toBe('native')
    expect(routeToken('native')).toBeNull()
    expect(routeToken(USDC_1.toLowerCase())).toBe(USDC_1)
    expect(routeToken('0x12')).toBeUndefined()
    const screen = view({ token: USDC_1 })
    expect(screen.props).toMatchObject({ title: 'USDC', back: `/safe/1/${SAFE}`, testid: 'token' })
  })

  it('the flat wallet’s page on the play page, where a state sets it (play/states.ts, FLAT_TOKEN): the wallet’s own, keyed by the network and the token', () => {
    FLAT_TOKEN.on = true
    try {
      const usdc = page(`/safe/${CHAIN}/${WALLET}/token/${PLAY_USDC}/${CHAIN}`, dev) as VNode<Record<string, unknown>>
      expect([usdc.type, usdc.key, usdc.props.token, usdc.props.noSend, usdc.props.activity]).toEqual([TokenScreen, `${CHAIN}/${WALLET}/token/${PLAY_USDC}`, PLAY_USDC, null, undefined])
      const frost = page(`/safe/${CHAIN}/${WALLET}/token/${FROST}/${CHAIN}`, dev) as VNode<Record<string, unknown>>
      expect([frost.key, frost.props.noSend]).toEqual([`${CHAIN}/${WALLET}/token/${FROST}`, 'This wallet sends ETH and its listed tokens only.'])
    } finally {
      FLAT_TOKEN.on = false
    }
    expect((page(`/safe/${CHAIN}/${WALLET}/token/${PLAY_USDC}`, dev) as VNode<Record<string, unknown>>).props.noSend).toBeUndefined()
  })

  it('opens Send through the catalog’s port on its routes: the list, and the form a token’s page opens', () => {
    for (const route of ['send', 'send/token/native', 'send/token/' + USDC_1]) {
      const at = page(`/safe/1/${SAFE}/${route}`, dev) as VNode<Record<string, unknown>>
      expect(at.type).toBe(CatalogSend)
      expect(at.props).toMatchObject({ chain: 1, safe: SAFE, rest: route.split('/').slice(1) })
    }
  })
})

describe('a priced token: USDC on Ethereum', () => {
  const tree = view({ token: USDC_1, balance: 320_000000n })

  it('the head: its logo, the amount held as the poster, its value, the price with its change and C’s range', () => {
    const head = one(tree, 'token-head')
    expect(head.props['aria-label']).toBe('Your USDC')
    expect(String((find(head, (n) => n.type === 'img')[0].props as { src: string }).src)).toMatch(/1-0xa0b86991c6218b36c1d19d4a2e9eb0ce3606eb48\.svg$/)
    expect(shown(one(head, 'token-amount'))).toBe('320 USDC')
    expect(one(head, 'token-amount').props.title).toBe('320 USDC')
    expect(shown(one(head, 'token-usd'))).toBe('$319.97')
    const price = one(head, 'token-price')
    // a stablecoin's 24 hours: +0.00%, as on Home's rows
    expect(shown(price)).toBe('$1.00 per USDC · +0.00% · 24h')
    expect(text(one(price, 'range-cycle'))).toBe('24h, change over 24 hours; show 7 days')
    expect(one(price, 'range-now').props['aria-live']).toBe('polite')
    expect(find(tree, byTestid('no-price'))).toEqual([])
  })

  it('a click on the range steps it on, as Home’s does', () => {
    const chosen: Range[] = []
    const t = view({ token: USDC_1, range: '1m', choose: (r) => chosen.push(r) })
    ;(one(t, 'range-cycle').props.onClick as () => void)()
    expect(chosen).toEqual(['24h'])
  })

  it('the chart last in the head, on the token’s band; no time under it (Q121, Q124)', () => {
    const head = one(tree, 'token-head')
    const horizon = one(head, 'horizon')
    expect(kids(head).at(-1)).toBe(horizon)
    expect(horizon.props.class).toBe('horizon horizon--token stratum--bleed')
    expect(horizon.props['data-ridge']).toBe('drawn')
    expect(horizon.props['data-points']).toBe(HOURS + 1)
    expect(seen(tree)).not.toMatch(/Price as of|DefiLlama/)
  })

  it('with no signing access, Send has no target and Receive still works', () => {
    const locked = view({ token: null, noSend: 'Payment keys exhausted' })
    expect(one(locked, 'token-send').props.disabled).toBe(true)
    expect(one(locked, 'token-send').props.href).toBeUndefined()
    expect(shown(one(locked, 'token-send-why'))).toBe('Payment keys exhausted')
    expect(one(locked, 'token-receive').props.href).toBe(`#/safe/1/${SAFE}/receive`)
  })

  it('a stablecoin’s flat price lies on the band’s foot, never a stripe at its middle (Q124)', () => {
    const line = find(one(tree, 'horizon'), classed('horizon__ridge'))[0]
    const ys = String(line.props.points)
      .split(' ')
      .map((p) => Number(p.split(',')[1]))
    expect(ys).toHaveLength(HOURS + 1)
    for (const y of ys) expect(y).toBe(100)
  })

  // Max, 15 Dec: "on the stable coin -> maybe show a more sensetive line to cover like 0.01% drops"
  it('a stablecoin’s week of tiny moves: each 0.01 % a step on the band, its range said for a screen reader and in its tip (Max, 15 Dec)', () => {
    const week = [1.0001, 0.9999, 0.9997, 0.9999, 1.0001, 0.9998, 0.9997]
    const quotes: Quotes = { ...QUOTES, days: { ...QUOTES.days, 'coingecko:usd-coin': [...ramp(1, 0, DAYS - week.length), ...week] } }
    const band = one(view({ token: USDC_1, range: '1w', quotes }), 'horizon')
    const ys = String(find(band, classed('horizon__ridge'))[0].props.points)
      .split(' ')
      .map((p) => Number(p.split(',')[1]))
    expect(ys).toEqual([73.2, 86.6, 100, 86.6, 73.2, 93.3, 100, 86.6])
    // a slider over its points since 16 Dec (Q142), named by its range
    expect([band.props.role, band.props['aria-label'], band.props.title]).toEqual(['slider', 'Range $0.9997 to $1.0001', 'Range $0.9997 to $1.0001'])
    // its parts stay decoration
    for (const k of kids(band) as Node[]) expect(k.props['aria-hidden']).toBe('true')
    // a flat price says so; ETH's range in cents; no words while the band is flat
    expect(one(tree, 'horizon').props['aria-label']).toBe('Steady at $1.00')
    expect(one(view({ token: null, range: '1m' }), 'horizon').props.title).toBe('Range $2,900.00 to $3,214.37')
    const flat = one(view({ token: USDC_1, balance: null, quotes: undefined }), 'horizon')
    expect([flat.props.role, flat.props['aria-label'], flat.props.title]).toEqual([undefined, undefined, undefined])
  })

  it('Send with the token chosen, Receive; the network and the contract whole as the explorer link; Activity at the foot', () => {
    expect(one(tree, 'token-send').props).toMatchObject({ href: `#/safe/1/${SAFE}/send/token/${USDC_1}`, class: 'wallet-action wallet-action--primary' })
    expect(one(tree, 'token-receive').props.href).toBe(`#/safe/1/${SAFE}/receive`)
    const net = one(tree, 'token-network')
    expect(text(net)).toBe('Ethereum')
    // the network's logo, its name in its tip (Q112)
    expect([one(net, 'net-logo').props.src, one(net, 'net-logo').props.title]).toEqual([networkLogo(1), 'Ethereum'])
    const contract = one(tree, 'token-contract')
    const [a] = find(contract, (n) => n.type === 'a')
    expect(a.props.href).toBe(`https://etherscan.io/address/${USDC_1}`)
    expect(a.props.target).toBe('_blank')
    expect(text(a)).toBe(USDC_1)
    expect(find(tree, (n) => n.type === 'dt').map(text)).toEqual(['Network', 'Contract'])
    // Activity filtered to the token on its network (#195)
    expect(one(tree, 'token-activity').props.href).toBe(`#/safe/1/${SAFE}/activity/${USDC_1}`)
    expect(text(one(tree, 'token-activity'))).toBe('Activity')
  })
})

describe('Send off where this browser can’t sign, as on Home (#192)', () => {
  it('off with Home’s reason under the actions; Receive still on', () => {
    const tree = view({ token: USDC_1, noSend: 'No one-time keys here yet' })
    const send = one(tree, 'token-send')
    expect(send.type).toBe('button')
    expect(send.props.disabled).toBe(true)
    expect(send.props.href).toBeUndefined()
    expect(text(one(tree, 'token-send-why'))).toBe('No one-time keys here yet')
    expect(one(tree, 'token-send-why').props.class).toBe('t-small t-muted')
    expect(one(tree, 'token-receive').props.href).toBe(`#/safe/1/${SAFE}/receive`)
  })

  it('off while it is read, with no line; on, with no line, where this browser can sign', () => {
    const reading = view({ token: USDC_1, noSend: undefined })
    expect(one(reading, 'token-send').props.disabled).toBe(true)
    expect(find(reading, byTestid('token-send-why'))).toEqual([])
    const on = view({ token: USDC_1 })
    expect(one(on, 'token-send').type).toBe('a')
    expect(find(on, byTestid('token-send-why'))).toEqual([])
  })

  it('the page is a read-only preview: Send off with why, for every Safe (payments use the local flat wallet)', () => {
    for (const safe of [SAFE, OTHER]) {
      const page = TokenScreen({ chain: 1, safe, token: USDC_1 }) as VNode<{ noSend?: string | null }>
      expect(page.type).toBe(TokenView)
      expect(page.props.noSend).toBe('Signing unavailable here')
    }
  })

  it('in the flat wallet, which pays from the page (screens/wallet-shell.tsx): Send as it says, on or off with why; the foot’s Activity its own route', () => {
    const own = `/safe/1/${SAFE}/activity`
    const on = TokenScreen({ chain: 1, safe: SAFE, token: USDC_1, noSend: null, activity: own }) as VNode<{ noSend?: string | null; activity?: string }>
    expect([on.type, on.props.noSend, on.props.activity]).toEqual([TokenView, null, own])
    const off = TokenScreen({ chain: 1, safe: SAFE, token: USDC_1, noSend: 'This wallet sends ETH and its listed tokens only.' }) as VNode<{ noSend?: string | null }>
    expect(off.props.noSend).toBe('This wallet sends ETH and its listed tokens only.')
    const tree = view({ token: USDC_1, activity: own })
    expect(one(tree, 'token-send').props.href).toBe(`#/safe/1/${SAFE}/send/token/${USDC_1}`)
    expect(find(tree, byTestid('token-send-why'))).toEqual([])
    expect(one(tree, 'token-activity').props.href).toBe(`#${own}`)
    // the band and the price line as anywhere else
    expect(one(tree, 'horizon').props.role).toBe('slider')
    expect(one(tree, 'token-price')).toBeDefined()
  })
})

describe('Activity at the foot', () => {
  it('the flat wallet’s on Arbitrum Sepolia too, where Safe’s Transaction Service doesn’t run; elsewhere only where it runs', () => {
    const ARB = 421614
    expect(chainById(ARB).service).toBeNull()
    const host = flatTokenPage(ARB, SAFE, 'native')
    const page = TokenScreen(host.props) as VNode<Parameters<typeof TokenView>[0]>
    expect(page.type).toBe(TokenView)
    const label = { symbol: 'ETH', decimals: 18 }
    expect(one(expand(TokenView({ ...page.props, label, balance: 1n })) as Node, 'token-activity').props.href).toBe(`#/safe/${ARB}/${SAFE}/activity/native`)
    expect(find(view({ chain: ARB, token: null, label }), byTestid('token-activity'))).toEqual([])
  })
})

describe('hiding a token (#171): a quiet action at the foot', () => {
  /** the sprite's icon a button shows before its words */
  const iconOf = (n: Node) => {
    const [svg] = kids(n) as Node[]
    expect(svg.type).toBe('svg')
    expect(svg.props).toMatchObject({ class: 'btn__icon', 'aria-hidden': 'true', focusable: 'false' })
    return String((kids(svg)[0] as Node).props.href).split('#')[1]
  }

  // Max, 15 Dec (Q66): the hide action with an icon, beside Activity, two buttons, neither primary
  it('“Hide this token” where Home lists it, beside Activity: two quiet buttons with their icons, last on the page; a click hides it', () => {
    const toggle = vi.fn()
    const tree = view({ token: USDC_1, place: 'main', toggle })
    const hide = one(tree, 'token-hide')
    expect(hide.type).toBe('button')
    expect(hide.props.class).toBe('btn btn--quiet')
    expect(hide.props.disabled).toBe(false)
    expect(text(hide)).toBe('Hide this token')
    expect(iconOf(hide)).toBe('token-hide')
    const activity = one(tree, 'token-activity')
    expect(activity.type).toBe('a')
    expect(activity.props.class).toBe('btn btn--quiet')
    expect(iconOf(activity)).toBe('activity-call')
    expect(find(tree, byTestid('token-place'))).toEqual([])
    // side by side in the foot's row, the last thing on the page
    const [row] = find(tree, classed('token-foot__actions'))
    expect(kids(row)).toEqual([activity, hide])
    expect(find(tree, classed('token-foot'))).toHaveLength(1)
    const ids = find(tree, (n) => typeof n.props['data-testid'] === 'string').map((n) => n.props['data-testid'])
    expect(ids.slice(ids.indexOf('token-activity'))).toEqual(['token-activity', 'token-hide'])
    expect(find(tree, classed('more-link'))).toEqual([])
    ;(hide.props.onClick as () => void)()
    expect(toggle).toHaveBeenCalledOnce()
  })

  it('in the design copy: the foot a centred column, its buttons one row 8 px apart; both icons in the sprite', () => {
    const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
    const rule = (sel: string) => new RegExp(`\\n${sel.replace(/[.*]/g, '\\$&')} \\{([^}]*)\\}`).exec(css)?.[1] ?? ''
    expect(rule('.token-foot')).toMatch(/align-items: center/)
    expect(rule('.token-foot__actions')).toMatch(/display: flex[\s\S]*gap: var\(--space-2\)/)
    const sprite = readFileSync(new URL('../../design/icons.svg', import.meta.url), 'utf8')
    for (const id of ['token-hide', 'token-show', 'activity-call']) expect(sprite).toContain(`<symbol id="${id}"`)
  })

  it('“Show this token” where it is hidden, or under “Other tokens”, with a short muted line that says where', () => {
    const hidden = view({ token: USDC_1, place: 'hidden' })
    expect(text(one(hidden, 'token-hide'))).toBe('Show this token')
    expect(iconOf(one(hidden, 'token-hide'))).toBe('token-show')
    expect(text(one(hidden, 'token-place'))).toBe('Hidden from Home and your balance.')
    expect(one(hidden, 'token-place').props.class).toBe('t-small t-muted')
    const other = view({ token: OTHER, place: 'other', label: { symbol: 'tokens', decimals: 18 } })
    expect(text(one(other, 'token-hide'))).toBe('Show this token')
    expect(text(one(other, 'token-place'))).toBe('Under “Other tokens” on Home, as it looks like spam.')
  })

  it('none for ETH, nor where the token can’t be read; off while the choice is read, in its place', () => {
    for (const tree of [view({ token: null, place: null }), view({ token: USDC_1, place: null, error: 'no answer' })]) expect(find(tree, byTestid('token-hide'))).toEqual([])
    const reading = view({ token: USDC_1, place: null })
    expect(one(reading, 'token-hide').props.disabled).toBe(true)
    expect(text(one(reading, 'token-hide'))).toBe('Hide this token')
    expect(find(reading, byTestid('token-place'))).toEqual([])
    // the screen reads the choice first: not known at its first render
    expect((TokenScreen({ chain: 1, safe: SAFE, token: USDC_1 }) as VNode<{ place?: Place | null }>).props.place).toBeNull()
    expect((TokenScreen({ chain: 1, safe: SAFE, token: 'native' }) as VNode<{ place?: Place | null }>).props.place).toBeNull()
  })
})

describe('ETH', () => {
  const tree = view({ token: null, balance: 420_000000000000000n, range: '1m' })

  it('its amount, value, price and change over 30 days; no contract, the network’s own coin', () => {
    expect(tree.props.title).toBe('ETH')
    expect(shown(one(tree, 'token-amount'))).toBe('0.42 ETH')
    expect(shown(one(tree, 'token-usd'))).toBe('$1,350.04')
    // 3214.37 against the first of the 30 days, 2900
    expect(shown(one(tree, 'token-price'))).toBe('$3,214.37 per ETH · +10.84% · 1M')
    expect(one(tree, 'price-change').props['data-sign']).toBe('up')
    expect(text(one(tree, 'token-contract'))).toBe('None: ETH is the network’s own coin')
    expect(find(one(tree, 'token-contract'), (n) => n.type === 'a')).toEqual([])
    expect(one(tree, 'token-send').props.href).toBe(`#/safe/1/${SAFE}/send/token/native`)
    expect(one(tree, 'token-contract').props['data-token']).toBeUndefined()
  })

  it('a dust amount as "< 0.00001", the exact amount in its title and for a screen reader (#199)', () => {
    const amount = one(view({ token: null, balance: 1_000_000n }), 'token-amount')
    expect(shown(amount)).toBe('<\u00a00.00001 ETH')
    expect(amount.props.title).toBe('0.000000000001 ETH')
    expect(text(find(amount, classed('sr-only'))[0])).toBe('0.000000000001 ETH')
  })

  // Max, 15 Dec (Q65): the exact amount "in the details"
  it('where the figure isn’t the amount held, the facts list it last, so its arrival moves neither, every digit in DM Mono, as a transaction’s Details do', () => {
    const facts = (balance: bigint, label?: { symbol: string; decimals: number }) => one(view({ token: label ? OTHER : null, balance, ...(label ? { label } : {}) }), 'token-facts')
    const exactOf = (f: Node) => find(f, byTestid('token-exact-amount'))
    // dust, rounded, compact: listed
    for (const [balance, label, whole] of [
      [1_000_000n, undefined, '0.000000000001 ETH'],
      [123_456_789_000_000_000n, undefined, '0.123456789 ETH'],
      [1_234_567_890_120_000_000_000_000_000n, { symbol: 'BABYDOGECOIN', decimals: 18 }, '1,234,567,890.12 BABYDOGECOIN'],
    ] as const) {
      const f = facts(balance, label)
      const [row] = exactOf(f)
      expect(text(row), whole).toBe(whole)
      expect(row.props['data-value']).toBe(balance.toString())
      expect(text(find(row, (n) => n.type === 'code')[0])).toBe(whole.split(' ')[0])
      expect(find(f, (n) => n.type === 'dt').map(text)).toEqual(['Network', 'Contract', 'Exact amount'])
    }
    // the figure is the amount: no row
    expect(exactOf(facts(420_000_000_000_000_000n))).toEqual([])
    expect(exactOf(facts(1_234_567_890n * 10n ** 18n, { symbol: 'SHIB', decimals: 18 }))).toEqual([])
    expect(exactOf(one(view({ token: null, balance: null }), 'token-facts'))).toEqual([])
  })

  it('the chart’s points are the price’s over the range: the 30 days, then now', () => {
    const series = rangeRidgeOf(1, [oneOf(null)], QUOTES, '1m')!
    expect(series).toEqual([...ramp(2900, 10, DAYS), 3214.37])
    const pts = ridgeShape(series, TOKEN_BAND)!
    const line = find(one(tree, 'horizon'), classed('horizon__ridge'))[0]
    expect(line.props.points).toBe(pts.map((p) => `${p.x},${p.y}`).join(' '))
    expect(one(tree, 'horizon').props['data-points']).toBe(DAYS + 1)
    // the highest price, now, at the band's 33 %; the lowest, the first day, on its foot
    expect([pts[0].y, pts.at(-1)!.y]).toEqual([100, 33])
    // over a week, 8 points
    expect(one(view({ token: null, range: '1w' }), 'horizon').props['data-points']).toBe(8)
  })
})

// Max, 16 Dec (Q142): hover the line and see the price then; on a token's page the line is the
// token's price, so a point read is that price at that time
describe('the line read at a point: hover, drag or the arrow keys (Q142)', () => {
  const NOW = Date.UTC(2026, 11, 16, 9, 30)
  // ETH over 1W: the last 7 of the 30 days, 3130 to 3190, then now
  const week = [3130, 3140, 3150, 3160, 3170, 3180, 3190, 3214.37]
  const read = (at: number | null, range: Range = '1w', token: Address | null = null, quotes: Quotes = QUOTES) => view({ token, balance: 420_000000000000000n, range, quotes, at, now: NOW })
  /** A pointer event at `x` px over a line box 296 px wide from 12 px. */
  const pointer = (x: number, pointerType = 'mouse') => {
    const capture = vi.fn()
    const line = { getBoundingClientRect: () => ({ left: 12, width: 296 }) }
    return { e: { clientX: 12 + x, pointerType, pointerId: 7, currentTarget: { querySelector: (s: string) => (s === '.horizon__line' ? line : null), setPointerCapture: capture } }, capture }
  }

  it('at rest: now, the band a slider over its points named by its range, its value now’s price; no hairline', () => {
    const tree = read(null)
    expect(rangeRidgeOf(1, [oneOf(null)], QUOTES, '1w')).toEqual(week)
    const band = one(tree, 'horizon')
    expect(band.props).toMatchObject({ role: 'slider', tabIndex: 0, 'aria-valuemin': 0, 'aria-valuemax': 7, 'aria-valuenow': 7, 'aria-valuetext': 'Now: $3,214.37', 'aria-label': 'Range $3,130.00 to $3,214.37' })
    expect(find(tree, byTestid('horizon-read'))).toEqual([])
    // 3214.37 against the first of the 7 days, 3130
    expect(shown(one(tree, 'token-price'))).toBe('$3,214.37 per ETH · +2.70% · 1W')
    expect(one(tree, 'token-price').props['data-at']).toBeUndefined()
  })

  it('a point read: its price and its change from the range’s start on the price line, its day under it on the band, a hairline and a dot on the line', () => {
    const tree = read(3)
    const price = one(tree, 'token-price')
    expect(shown(price)).toBe('$3,160.00 per ETH · +0.96% · 1W')
    expect([price.props['data-usd'], price.props['data-at']]).toEqual(['3160', 3])
    // the dollar value held stays today's: today's amount at a past price isn't what was held
    expect(shown(one(tree, 'token-usd'))).toBe('$1,350.04')
    // 1W's fourth point: 12 Dec, the day of its 00:00 UTC price, in the browser's locale
    const day = pointTimeText(Date.UTC(2026, 11, 12), '1w')
    expect(day).toMatch(/12/)
    const band = one(tree, 'horizon')
    expect(band.props['aria-valuenow']).toBe(3)
    expect(band.props['aria-valuetext']).toBe(`${day}: $3,160.00`)
    const at = one(band, 'horizon-read')
    expect(kids(band).at(-1)).toBe(at)
    const pts = ridgeShape(week, TOKEN_BAND)!
    expect(at.props.style).toEqual({ '--read-x': `${pts[3].x}%`, '--read-y': `${pts[3].y}%` })
    expect(pts[3].x).toBe(42.86)
    expect(at.props['aria-hidden']).toBe('true')
    expect(text(one(at, 'point-time'))).toBe(day)
    expect(one(at, 'point-time').props.class).toBe('horizon__time')
    expect(find(at, classed('horizon__hair'))).toHaveLength(1)
    expect(find(find(at, classed('horizon__point'))[0], (n) => n.type === 'circle').map((c) => c.props.class)).toEqual(['horizon__ring', 'horizon__dot'])
    // the line and its scale don't move
    expect(find(band, classed('horizon__ridge'))[0].props.points).toBe(pts.map((p) => `${p.x},${p.y}`).join(' '))
    // past the line's middle, the time stands before the hairline
    expect(one(read(5), 'point-time').props.class).toBe('horizon__time horizon__time--before')
  })

  it('24h: the hour as well as the day, “3 Dec, 14:00”, in the browser’s time zone', () => {
    const tree = read(12, '24h')
    // the 13th of the 24 hourly points: 15 Dec, 21:00 UTC, 3192
    const hour = pointTimeText(Date.UTC(2026, 11, 15, 21), '24h')
    expect(hour).toMatch(/\d:00/)
    expect(text(one(tree, 'point-time'))).toBe(hour)
    expect(shown(one(tree, 'token-price'))).toBe('$3,192.00 per ETH · +0.38% · 24h')
    expect(one(tree, 'horizon').props['aria-valuetext']).toBe(`${hour}: $3,192.00`)
  })

  it('the last point is now: now’s price and the change shown at rest, its time “Now”', () => {
    const tree = read(7)
    expect(shown(one(tree, 'token-price'))).toBe('$3,214.37 per ETH · +2.70% · 1W')
    expect(text(one(tree, 'point-time'))).toBe('Now')
    expect(one(tree, 'horizon').props['aria-valuetext']).toBe('Now: $3,214.37')
    // 24h's last point keeps the 24-hour change, as at rest
    expect(shown(one(read(HOURS, '24h'), 'token-price'))).toBe('$3,214.37 per ETH · +1.24% · 24h')
  })

  it('a pointer reads the point nearest it along the line’s box; leaving returns to now', () => {
    const calls: (number | null)[] = []
    const on = one(view({ token: null, range: '1w', point: (i) => calls.push(i), now: NOW }), 'horizon').props as Record<string, (e: unknown) => void>
    // 296 px over 7 gaps: 42.3 px a gap; 3 gaps and a bit, then 4 past the half
    on.onPointerMove(pointer(3 * 42.3 + 20).e)
    on.onPointerMove(pointer(3 * 42.3 + 22).e)
    // past either end, that end's
    on.onPointerMove(pointer(-30).e)
    on.onPointerMove(pointer(400).e)
    on.onPointerLeave({})
    expect(calls).toEqual([3, 4, 0, 7, null])
  })

  it('touch: a press reads at once and keeps the finger’s drag; lifting it returns to now; a mouse’s button up doesn’t', () => {
    const calls: (number | null)[] = []
    const on = one(view({ token: null, range: '1w', point: (i) => calls.push(i), now: NOW }), 'horizon').props as Record<string, (e: unknown) => void>
    const touch = pointer(148, 'touch')
    on.onPointerDown(touch.e)
    expect(touch.capture).toHaveBeenCalledWith(7)
    on.onPointerMove(pointer(296, 'touch').e)
    on.onPointerUp(pointer(296, 'touch').e)
    const mouse = pointer(0)
    on.onPointerDown(mouse.e)
    expect(mouse.capture).not.toHaveBeenCalled()
    on.onPointerUp(pointer(0).e)
    on.onPointerCancel({})
    expect(calls).toEqual([4, 7, null, 0, null])
  })

  it('the keys: Left and Down one back, Right and Up one on, Home the first, End now; leaving the focus returns to now', () => {
    expect([stepPoint(7, 'ArrowLeft', 8), stepPoint(3, 'ArrowDown', 8), stepPoint(3, 'ArrowRight', 8), stepPoint(3, 'ArrowUp', 8), stepPoint(3, 'Home', 8), stepPoint(3, 'End', 8)]).toEqual([6, 2, 4, 4, 0, 7])
    expect([stepPoint(0, 'ArrowLeft', 8), stepPoint(7, 'ArrowRight', 8), stepPoint(3, 'Enter', 8), stepPoint(3, 'a', 8)]).toEqual([0, 7, undefined, undefined])
    const calls: (number | null)[] = []
    const key = (at: number | null, k: string) => {
      const e = { key: k, preventDefault: vi.fn() }
      ;(one(view({ token: null, range: '1w', at, point: (i) => calls.push(i), now: NOW }), 'horizon').props.onKeyDown as (e: unknown) => void)(e)
      return e.preventDefault.mock.calls.length
    }
    // from now, Left reads the last day; from a point, the next and the ends; Tab leaves
    expect([key(null, 'ArrowLeft'), key(3, 'ArrowRight'), key(3, 'Home'), key(3, 'End'), key(3, 'Tab')]).toEqual([1, 1, 1, 1, 0])
    ;(one(view({ token: null, range: '1w', at: 3, point: (i) => calls.push(i), now: NOW }), 'horizon').props.onBlur as () => void)()
    expect(calls).toEqual([6, 4, 0, 7, null])
  })

  it('a stablecoin’s scaled band, read: the line in steps of 0.01 % as before, the point’s price with the band’s decimals, its change none', () => {
    const days = [1.0001, 0.9999, 0.9997, 0.9999, 1.0001, 0.9998, 0.9997]
    const quotes: Quotes = { ...QUOTES, days: { ...QUOTES.days, 'coingecko:usd-coin': [...ramp(1, 0, DAYS - days.length), ...days] } }
    const tree = read(2, '1w', USDC_1, quotes)
    const band = one(tree, 'horizon')
    const ys = String(find(band, classed('horizon__ridge'))[0].props.points)
      .split(' ')
      .map((p) => Number(p.split(',')[1]))
    expect(ys).toEqual([73.2, 86.6, 100, 86.6, 73.2, 93.3, 100, 86.6])
    expect(band.props['aria-label']).toBe('Range $0.9997 to $1.0001')
    // the 0.01 % low on the band's foot, where the dot stands
    expect(one(band, 'horizon-read').props.style).toMatchObject({ '--read-y': '100%' })
    expect(shown(one(tree, 'token-price'))).toBe('$0.9997 per USDC · +0.00% · 1W')
    expect(String(band.props['aria-valuetext'])).toMatch(/: \$0\.9997$/)
    expect(one(read(null, '1w', USDC_1, quotes), 'horizon').props['aria-valuetext']).toBe('Now: $0.9999')
  })

  it('a flat band, while the prices are read: no slider, nothing to read', () => {
    const flat = one(view({ token: null, quotes: undefined, at: 3 }), 'horizon')
    expect([flat.props.role, flat.props.tabIndex, flat.props.onPointerMove]).toEqual([undefined, undefined, undefined])
    expect(find(flat, byTestid('horizon-read'))).toEqual([])
  })
})

describe('a token without a price', () => {
  it('on a main network: its amount and a line that says it has no price; no price line, no chart, no time', () => {
    const tree = view({ token: OTHER, balance: 1500n * 10n ** 18n, label: { symbol: 'FROST', decimals: 18 } })
    expect(tree.props.title).toBe('FROST')
    expect(shown(one(tree, 'token-amount'))).toBe('1,500 FROST')
    // both facts in a few words (Q116): no price, and so not in the balance in dollars
    expect(text(one(tree, 'no-price'))).toBe('No price, so not in your dollar balance.')
    for (const id of ['token-usd', 'token-price', 'horizon', 'range-cycle']) expect(find(tree, byTestid(id)), id).toEqual([])
    // its letter disc, the actions, the contract
    expect(text(find(tree, classed('token-row__mark'))[0])).toBe('F')
    expect(one(tree, 'token-send').props.href).toBe(`#/safe/1/${SAFE}/send/token/${OTHER}`)
    expect(text(find(one(tree, 'token-contract'), (n) => n.type === 'a')[0])).toBe(OTHER)
  })

  it('on a test network: “Test tokens have no price.”, the network named', () => {
    const weth = getAddress('0xfff9976782d46cc05630d1f6ebab18b2324d6b14')
    const tree = view({ chain: SEPOLIA, token: weth, balance: 10n ** 16n, quotes: null, label: { symbol: 'WETH', decimals: 18 } })
    expect(text(one(tree, 'no-price'))).toBe('Test tokens have no price.')
    expect(text(one(tree, 'token-network'))).toBe('Sepolia')
    expect(find(tree, byTestid('horizon'))).toEqual([])
    expect(find(one(tree, 'token-contract'), (n) => n.type === 'a')[0].props.href).toBe(`https://sepolia.etherscan.io/address/${weth}`)
  })
})

describe('while it reads, and with the price service off', () => {
  it('reading (design/components.css, 59): the logo the route names, the figure, its value line, its price line and the band each held in place, the head busy and “Reading…” said once', () => {
    const tree = view({ token: USDC_1, balance: null, quotes: undefined })
    const head = one(tree, 'token-head')
    expect(head.props['aria-busy']).toBe('true')
    expect(find(head, classed('token-row__logo')).length).toBe(1)
    const figure = one(tree, 'figure-reading')
    expect(figure.props.class).toBe('poster__figure poster__figure--loading')
    expect(figure.props['aria-hidden']).toBe('true')
    expect(find(figure, classed('placeholder')).map((p) => p.props.class)).toEqual(['placeholder', 'placeholder placeholder--muted poster__unit'])
    const lines = find(tree, byTestid('sub-reading'))
    expect(lines.map((l) => [l.props.class, l.props['aria-hidden']])).toEqual([
      ['poster__sub', 'true'],
      ['poster__sub', 'true'],
    ])
    expect(find(lines[1], classed('placeholder'))[0].props.style).toEqual({ '--placeholder-w': '26ch' })
    const band = one(tree, 'horizon')
    expect([band.props['data-ridge'], band.props.class, band.props['aria-hidden']]).toEqual(['loading', 'horizon horizon--token stratum--bleed horizon--loading', 'true'])
    expect(find(head, byTestid('horizon'))).toHaveLength(1)
    const status = one(tree, 'token-status')
    expect([status.props.class, status.props.role, text(status)]).toEqual(['sr-only', 'status', 'Reading…'])
    // Receive needs no read; Send waits only for its own (noSend)
    for (const id of ['token-send', 'token-receive']) expect(one(tree, id).props['aria-disabled'], id).toBeUndefined()
    for (const id of ['token-amount', 'token-usd', 'token-price']) expect(find(tree, byTestid(id)), id).toEqual([])
  })

  it('reading a token the app doesn’t know: a disc in the mark’s place until its symbol is read; once read, nothing busy and no placeholder', () => {
    const reading = view({ chain: SEPOLIA, token: OTHER, label: null, balance: null, quotes: null })
    expect(find(find(one(reading, 'token-head'), classed('token-head__mark'))[0], classed('placeholder')).map((p) => p.props.class)).toEqual(['placeholder placeholder--disc'])
    expect(one(reading, 'token-head').props['aria-busy']).toBe('true')
    // a test network's words known from the first frame, no lines held for a price
    expect(text(one(reading, 'no-price'))).toBe('Test tokens have no price.')
    expect(find(reading, byTestid('sub-reading'))).toEqual([])
    const read = view({ token: USDC_1, balance: 5_000_000n })
    expect(one(read, 'token-head').props['aria-busy']).toBeUndefined()
    expect(find(read, classed('placeholder'))).toEqual([])
    for (const id of ['figure-reading', 'sub-reading', 'token-status']) expect(find(read, byTestid(id)), id).toEqual([])
    expect(one(read, 'horizon').props['data-ridge']).toBe('drawn')
    for (const id of ['token-send', 'token-receive']) expect(one(read, id).props['aria-disabled'], id).toBeUndefined()
  })

  it('the prices not read (switched off, or no answer): the amount alone, no chart, and no “no price” line', () => {
    const tree = view({ token: USDC_1, balance: 5n, quotes: null })
    for (const id of ['token-usd', 'token-price', 'horizon', 'no-price']) expect(find(tree, byTestid(id)), id).toEqual([])
  })
})

describe('in the design system (design/components.css, 47; tokens.css)', () => {
  const css = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8')
  const tokens = readFileSync(new URL('../../design/tokens.css', import.meta.url), 'utf8')
  const rule = (selector: string) => {
    const at = css.indexOf(`\n${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return css.slice(at, css.indexOf('}', at))
  }
  it('the band in the alpenglow’s duotone, a gradient of its own: sky, dusk over sky, dusk at its foot; Home’s alpenglow kept (Q124)', () => {
    expect(rule('.horizon--token .horizon__sky')).toContain('background: var(--horizon-token)')
    // its glow down to the foot, where the lowest price stands, flat too
    expect(rule('.horizon--token .horizon__sky')).toContain('clip-path: none')
    const band = tokens.slice(tokens.indexOf('--horizon-token:'), tokens.indexOf(';', tokens.indexOf('--horizon-token:')))
    expect(band).toMatch(/var\(--stratum-night\), var\(--stratum-sky\) 40%, var\(--scene-duo-mid\) 76%, var\(--stratum-dusk\)\)$/)
    expect(band).not.toMatch(/violet|amber|snow/)
    expect(rule('.horizon__sky')).toContain('background: var(--horizon)')
    // last in the head, edge to edge, 48 px where Home's is 72
    expect(rule('.token-head > .horizon--token')).toContain('align-self: stretch')
    expect(rule('.token-head > .horizon--token')).toContain('height: var(--space-9)')
    expect(css).not.toContain('.token-chart')
  })

  it('a point read (Q142): the hairline, the dot and the time from tokens, in the line’s box; moving only where motion is welcome; the band a slider a vertical drag still scrolls, its ring over the glow', () => {
    // every class the page draws a point read with
    for (const c of ['horizon__read', 'horizon__hair', 'horizon__point', 'horizon__time', 'horizon__time--before']) expect(css, c).toContain(`\n.${c} {`)
    expect(rule('.horizon__read')).toContain('inset: 0 var(--space-6) 0 0')
    expect(rule('.horizon__read')).toContain('pointer-events: none')
    expect(rule('.horizon__hair')).toContain('left: var(--read-x)')
    expect(rule('.horizon__hair')).toContain('width: var(--rule-w)')
    expect(rule('.horizon__hair')).toContain('background: var(--ink-muted-night)')
    expect(rule('.horizon__point')).toContain('left: var(--read-x)')
    expect(rule('.horizon__point')).toContain('top: var(--read-y)')
    expect(rule('.horizon__time')).toContain('left: var(--read-x)')
    expect(rule('.horizon__time')).toContain('font-size: var(--text-small)')
    expect(rule('.horizon__time')).toContain('line-height: var(--leading-tight)')
    expect(rule('.horizon__time')).toContain('color: var(--ink-on-dark)')
    expect(rule('.horizon__time--before')).toContain('right: calc(100% - var(--read-x))')
    // no colour, size or time of their own
    for (const s of ['.horizon__read', '.horizon__hair', '.horizon__point', '.horizon__time', '.horizon__time--before']) expect(rule(s), s).not.toMatch(/#[0-9a-f]{3,8}\b|\d(px|ms|s)\b|rgb/i)
    // the transition only where motion is welcome
    for (const s of ['.horizon__hair', '.horizon__point', '.horizon__time']) expect(rule(s), s).not.toContain('transition')
    expect(css).toContain('@media (prefers-reduced-motion: no-preference) {\n  .horizon__hair,\n  .horizon__point,\n  .horizon__time {\n    transition: left var(--duration) var(--ease), right var(--duration) var(--ease), top var(--duration) var(--ease);')
    expect(rule('.horizon--token[role="slider"]')).toContain('touch-action: pan-y')
    expect(rule('.horizon--token[role="slider"]:focus-visible')).toContain('outline: none')
    expect(rule('.horizon--token[role="slider"]:focus-visible::after')).toContain('outline: var(--focus-w) solid var(--focus-ring)')
    expect(rule('.horizon--token[role="slider"]:focus-visible::after')).toContain('outline-offset: calc(-1 * var(--focus-w))')
  })

  it('less dead space (Q124): the logo the poster’s gap over the figure; each fact one line, its label beside its value', () => {
    expect(rule('.token-head__mark')).not.toContain('margin')
    expect(rule('.token-facts')).toContain('grid-template-columns: max-content minmax(0, 1fr)')
    expect(rule('.token-facts')).toContain('column-gap: var(--space-4)')
    expect(rule('.token-facts > .kv__row')).toContain('grid-template-columns: subgrid')
    expect(rule('.token-facts dd')).toContain('align-items: baseline')
    expect(rule('.token-facts dd > :is(.net-logo, .net-mark)')).toContain('align-self: center')
  })

  it('the token rows on Home one link each, no rule, the logo at 48 px', () => {
    expect(rule('.token-list .token-row')).toContain('--logo-size: var(--space-9)')
    expect(rule('.token-list .token-row')).toContain('border-bottom: 0')
    expect(rule('.token-head')).toContain('--logo-size: var(--space-9)')
  })
})

describe('what the page reads: the amount, with the label where it isn’t known or kept, in one call (#195)', () => {
  /** An ERC-20 token's reads: what SAFE holds, its symbol and decimals (each where given). */
  const tokenAt =
    (balance: bigint | undefined, symbol: string, decimals: number | undefined): CallHandler =>
    (data) => {
      const d = decodeFunctionData({ abi: ERC20_ABI, data })
      const result = ({ balanceOf: balance, symbol, decimals } as Record<string, unknown>)[d.functionName]
      if (result === undefined) throw revert()
      return encodeFunctionResult({ abi: ERC20_ABI, functionName: d.functionName, result } as never)
    }
  /** The chain's reads, each as `<function>`, `aggregate3(<functions>)` or eth_getBalance. */
  const reads = (chain: ChainStandIn) =>
    chain.asked.flatMap((a) => {
      if (a.method === 'eth_getBalance') return ['eth_getBalance']
      if (a.method !== 'eth_call') return []
      const data = a.params[0].data as Hex
      if (getAddress(a.params[0].to) !== MULTICALL3) return [decodeFunctionData({ abi: ERC20_ABI, data }).functionName]
      const calls = decodeFunctionData({ abi: multicall3Abi, data }).args[0] as readonly { callData: Hex }[]
      return [`aggregate3(${calls.map((c) => decodeFunctionData({ abi: ERC20_ABI, data: c.callData }).functionName).join(', ')})`]
    })
  const without = (ctx: Ctx): Ctx => ({ ...ctx, chain: { ...ctx.chain, multicall3: undefined } })

  it('a token without a price: 1 read the first time, where there were 2, its label kept; 1 after, as before', async () => {
    const chain = new ChainStandIn()
    chain.setContract(OTHER, tokenAt(1_500_000n, 'OTH', 6))
    const { db } = await freshDb()
    expect(await readToken(db, chain.ctx(), SAFE, OTHER, null)).toEqual({ balance: 1_500_000n, label: { symbol: 'OTH', decimals: 6 } })
    expect(reads(chain)).toEqual(['aggregate3(symbol, decimals, balanceOf)'])
    chain.asked.length = 0
    expect(await readToken(db, chain.ctx(), SAFE, OTHER, null)).toEqual({ balance: 1_500_000n, label: { symbol: 'OTH', decimals: 6 } })
    expect(reads(chain)).toEqual(['balanceOf'])
    // a symbol that isn't shown: the page names it "tokens", and keeps the contract's for the signs of spam
    const odd = new ChainStandIn()
    odd.setContract(OTHER, tokenAt(1n, 'USD₮0', 6))
    expect((await readToken(null, odd.ctx(), SAFE, OTHER, null)).label).toEqual({ symbol: undefined, decimals: 6, own: 'USD₮0' })
  })

  it('ETH and a priced token, whose labels the app knows: the amount alone, 1 read as before', async () => {
    const sepolia = new ChainStandIn()
    sepolia.setBalance(SAFE, 7n)
    expect(await readToken(null, sepolia.ctx(), SAFE, null, knownLabel(SEPOLIA, null))).toEqual({ balance: 7n, label: { symbol: 'ETH', decimals: 18 } })
    expect(reads(sepolia)).toEqual(['eth_getBalance'])
    const mainnet = new ChainStandIn({ chainId: 1 })
    mainnet.setContract(USDC_1, tokenAt(25n, 'USDC', 6))
    const { db } = await freshDb()
    expect(await readToken(db, mainnet.ctx(), SAFE, USDC_1, knownLabel(1, USDC_1))).toEqual({ balance: 25n, label: { symbol: 'USDC', decimals: 6 } })
    expect(reads(mainnet)).toEqual(['balanceOf'])
  })

  it('without Multicall3, or where its call fails: one by one, as before', async () => {
    const chain = new ChainStandIn()
    chain.setContract(OTHER, tokenAt(3n, 'OTH', 6))
    expect(await readToken(null, without(chain.ctx()), SAFE, OTHER, null)).toEqual({ balance: 3n, label: { symbol: 'OTH', decimals: 6 } })
    expect(reads(chain).sort()).toEqual(['balanceOf', 'decimals', 'symbol'])
    const failing = new ChainStandIn()
    failing.setContract(OTHER, tokenAt(3n, 'OTH', 6))
    failing.fail('eth_call', 'too much', (p) => getAddress(p[0].to) === MULTICALL3)
    expect(await readToken(null, failing.ctx(), SAFE, OTHER, null)).toEqual({ balance: 3n, label: { symbol: 'OTH', decimals: 6 } })
  })

  it('an amount that can’t be read fails the read, with its own error, as before; a contract without decimals is no token', async () => {
    const chain = new ChainStandIn()
    chain.setContract(OTHER, tokenAt(undefined, 'OTH', 6))
    await expect(readToken(null, chain.ctx(), SAFE, OTHER, null)).rejects.toThrow(/balanceOf/)
    const nft = new ChainStandIn()
    nft.setContract(OTHER, tokenAt(2n, 'NFT', undefined))
    expect((await readToken(null, nft.ctx(), SAFE, OTHER, null)).label.decimals).toBeUndefined()
  })
})

// last: the play state prices the play page's test network as mainnet, until standIns undoes it
describe('the play state token-hover (Q142)', () => {
  it('ETH over 1W on the week’s wallet, on a route of its own; once the band is a slider, the pointer parked mid-line, on the 5th of its 8 points', async () => {
    const s = STATES.find((x) => x.id === 'token-hover')!
    // token-eth's page, naming its network, Home's own: its own route, so the play page's list
    // follows the frame to token-eth from Home's row
    expect(s.route).toBe(`/safe/${CHAIN}/${WALLET}/token/native/${CHAIN}`)
    expect(STATES.filter((x) => x.route === s.route)).toHaveLength(1)
    expect(page(s.route, {} as SafeAccount)).toMatchObject({ type: TokenScreen, props: { chain: CHAIN, safe: WALLET, token: 'native', on: CHAIN } })
    expect(typeof s.then).toBe('function')
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await s.seed!(db, w)
    expect(await rangeSetting(db)).toBe('1w')
    expect(rangeRidgeOf(CHAIN, [oneOf(null)], (await quotesFor(db, CHAIN))!, '1w')).toHaveLength(8)
    expect(nearestPoint(0.5, 8)).toBe(4)
    standIns()
  })
})

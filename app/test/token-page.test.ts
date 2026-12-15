// A token's page (#170; screens/token.tsx; design/components.css, 47): its route from Home's rows,
// and what it shows for a priced token, for ETH, and for a token without a price: the amount held,
// its value, the price with its change over the range and C's control, the price over the range on
// the token's band, last in the head, scaled in steps of 0.01 % and its range in words, Send and
// Receive, the network and the contract; Send off where Home's is, with Home's reason (#192); what
// it reads, in one call (#195). Nothing here renders preact: the components are called as
// functions and their trees walked, the screen's frame left out and its children kept.

import { readFileSync } from 'node:fs'
import type { VNode } from 'preact'
import { type Address, type Hex, decodeFunctionData, encodeFunctionResult, getAddress, multicall3Abi } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { page } from '../src/app'
import type { Ctx } from '../src/lib/chain'
import { MULTICALL3 } from '../src/lib/chains'
import { networkLogo } from '../src/lib/site-chains'
import { ERC20_ABI } from '../src/lib/safe'
import type { AdminDeviceRecord } from '../src/lib/db'
import type { AdminSafeView } from '../src/lib/admin-flows'
import type { Place } from '../src/lib/hidden-tokens'
import { DAYS, HOURS, PRICED, type Quotes, type Range, TOKEN_BAND, oneOf, rangeRidgeOf, ridgeShape } from '../src/lib/prices'
import { noteSend } from '../src/lib/send-state'
import { Send } from '../src/screens/send'
import { TokenScreen, TokenView, knownLabel, readToken, routeToken } from '../src/screens/token'
import { Screen } from '../src/ui'
import { type CallHandler, ChainStandIn, revert } from './chain-stand-in'
import { freshDb } from './helpers'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
  // the app's state, for TokenScreen: this signer
  useContext: () => ({ adminDevice: { owner: '0x00000000000000000000000000000000000000a1', publicKey: '0x01' }, env: {} }),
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
const AT = 1797179775
const QUOTES: Quotes = {
  usd: { 'coingecko:ethereum': 3214.37, 'coingecko:usd-coin': 0.9999 },
  pct: { 'coingecko:ethereum': 1.24, 'coingecko:usd-coin': -0.01 },
  days: { 'coingecko:ethereum': ramp(2900, 10, DAYS), 'coingecko:usd-coin': ramp(1, 0, DAYS) },
  hours: { 'coingecko:ethereum': ramp(3180, 1, HOURS), 'coingecko:usd-coin': ramp(0.9999, 0, HOURS) },
  at: { 'coingecko:ethereum': AT, 'coingecko:usd-coin': AT },
}

function view(p: { chain?: number; token: Address | null; balance?: bigint | null; quotes?: Quotes | null; range?: Range; label?: { symbol: string; decimals: number } | null; choose?: (r: Range) => void; noSend?: string | null; place?: Place | null; toggle?: () => void }) {
  const chain = p.chain ?? 1
  const label = p.label === undefined ? knownLabel(chain, p.token) : p.label
  return expand(
    TokenView({ chain, safe: SAFE, token: p.token, label, balance: p.balance === undefined ? 0n : p.balance, quotes: 'quotes' in p ? p.quotes : QUOTES, range: p.range ?? '24h', choose: p.choose ?? (() => {}), noSend: 'noSend' in p ? p.noSend : null, place: p.place, toggle: p.toggle }),
  ) as Node
}

describe('the route', () => {
  const dev = {} as AdminDeviceRecord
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

  it('Send from the page starts on the token: /send/token/<address or native>', () => {
    const usdc = page(`/safe/1/${SAFE}/send/token/${USDC_1.toLowerCase()}`, dev) as VNode<Record<string, unknown>>
    expect(usdc.type).toBe(Send)
    expect(usdc.props).toMatchObject({ chain: 1, safe: SAFE, token: USDC_1, nonce: undefined, replaces: undefined })
    expect((page(`/safe/1/${SAFE}/send/token/native`, dev) as VNode<Record<string, unknown>>).props.token).toBeNull()
    // a plain Send, and one at a nonce, as before
    expect((page(`/safe/1/${SAFE}/send`, dev) as VNode<Record<string, unknown>>).props.token).toBeUndefined()
    expect((page(`/safe/1/${SAFE}/send/5`, dev) as VNode<Record<string, unknown>>).props).toMatchObject({ nonce: 5, token: undefined })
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
    expect([band.props.role, band.props['aria-label'], band.props.title]).toEqual(['img', 'Range $0.9997 to $1.0001', 'Range $0.9997 to $1.0001'])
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

  it('the page shows Home’s decision kept for this Safe at once (it reads the Safe too: test/send-kept.test.ts); none kept: off while it reads', () => {
    const exhausted = { state: { nonce: 8, threshold: 1, owners: [], version: '1.4.1' }, isOwner: true, problem: null, tree: { start: 0, height: 4 }, left: 0, capacity: 8, balance: 0n } as unknown as AdminSafeView
    noteSend({ owner: '0x00000000000000000000000000000000000000a1', publicKey: '0x01' } as unknown as AdminDeviceRecord, 1, SAFE, exhausted)
    const kept = TokenScreen({ chain: 1, safe: SAFE, token: USDC_1 }) as VNode<{ noSend?: string | null }>
    expect(kept.type).toBe(TokenView)
    expect(kept.props.noSend).toBe('Payment keys exhausted')
    // another Safe, nothing kept for it: off while the page reads it
    expect((TokenScreen({ chain: 1, safe: OTHER, token: USDC_1 }) as VNode<{ noSend?: string | null }>).props.noSend).toBeUndefined()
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

  it('none for ETH, nor while the choice is read', () => {
    for (const tree of [view({ token: null, place: null }), view({ token: USDC_1 }), view({ token: USDC_1, place: null })]) {
      expect(find(tree, byTestid('token-hide'))).toEqual([])
      expect(find(tree, byTestid('token-place'))).toEqual([])
    }
    // the screen reads the choice first: none at its first render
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
  it('where the figure isn’t the amount held, the facts list it first, every digit in DM Mono, as a transaction’s Details do', () => {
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
      expect(find(f, (n) => n.type === 'dt').map(text)).toEqual(['Exact amount', 'Network', 'Contract'])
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
  it('reading: the poster says so; a priced token’s band stands flat until the prices come', () => {
    const tree = view({ token: USDC_1, balance: null, quotes: undefined })
    expect(text(find(tree, classed('poster__loading'))[0])).toBe('Reading…')
    expect(one(tree, 'horizon').props['data-ridge']).toBe('flat')
    expect(find(tree, byTestid('token-price'))).toEqual([])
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

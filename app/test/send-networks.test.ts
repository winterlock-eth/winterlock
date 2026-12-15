// Send and a token's page on the network of the token row picked (#195, the second half): a row on
// another network than the one Home acts on opens the token's page on that Home, its way back too;
// only Send acts on the token's network, from the page and from Send's list, which holds every
// network's rows; the form and its review name the network they act on. The tests follow a token
// from its row to the transfer and check that every step that acts names the token's network and
// no other, and that every way back names the Home's. Replace… on a transaction on another network
// opens its replacement there, the Home's network after it (#278). Nothing here renders preact: the
// components are called as functions and their trees walked, the screen's frame left out.

import { readFileSync } from 'node:fs'
import type { VNode } from 'preact'
import { type Address, getAddress, parseEther } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { page } from '../src/app'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import type { AdminDeviceRecord } from '../src/lib/db'
import { NO_CHOICE } from '../src/lib/hidden-tokens'
import { PRICED, type Quotes } from '../src/lib/prices'
import { sendList, sendPick, sendReplace, sendToken } from '../src/lib/send-routes'
import { type NonceKeys, ReplaceAction } from '../src/screens/replace-cancel'
import { TokenList, tokenPage } from '../src/screens/safe-shared'
import { ReviewNetwork, Send, SendNetwork, SendRows, listHref, listRows, rowUsd, sendBack, sendRoute } from '../src/screens/send'
import { TokenScreen, TokenView, knownLabel, routeNetwork } from '../src/screens/token'
import { Screen } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
  useContext: () => ({ adminDevice: { owner: '0x00000000000000000000000000000000000000a1', publicKey: '0x01' }, env: {} }),
}))

afterEach(() => {
  NETWORKS_STAND_IN.length = 0
})

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const ETH = 1
const ARB = 42161
const OP = 10
const USDC = (chain: number) => PRICED[chain].find((t) => t.symbol === 'USDC')!.token!
const dev = {} as AdminDeviceRecord

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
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
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
const one = (tree: unknown, id: string) => find(tree, byTestid(id))[0]
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
/** The route a hash link opens, as app.tsx reads it. */
const open = (href: string) => page(href.replace(/^#/, ''), dev) as VNode<Record<string, unknown>>
/** What follows /safe/{chain}/{safe}/send in a route. */
const rest = (route: string) => route.split('/').slice(5)

describe('a row on another network than the one Home acts on', () => {
  // Home acts on Ethereum; the account holds USDC there and on Arbitrum One
  const usdcRow = (chain: number) => ({ token: USDC(chain), symbol: 'USDC', decimals: 6, balance: 1_000_000000n })
  const home = expand(
    TokenList({
      chain: ETH,
      safe: SAFE,
      eth: parseEther('1'),
      usdc: null,
      usdcToken: null,
      held: [usdcRow(ETH)],
      read: true,
      others: [{ chain: ARB, eth: 0n, usdc: null, usdcToken: null, held: [usdcRow(ARB)] }],
    }),
  )
  const href = (chain: number) => find(home, (n) => n.type === 'li' && n.props['data-chain'] === chain && n.props['data-token'] === USDC(chain)).flatMap((li) => find(li, classed('token-row')))[0].props.href as string

  it('opens the token’s page on that Home, the token’s network after the token; on the Home’s network as before', () => {
    expect(href(ETH)).toBe(`#/safe/1/${SAFE}/token/${USDC(ETH)}`)
    expect(href(ARB)).toBe(`#/safe/1/${SAFE}/token/${USDC(ARB)}/42161`)
    expect(tokenPage(ETH, SAFE, null, ETH)).toBe(`/safe/1/${SAFE}/token/native`)
    expect(tokenPage(ETH, SAFE, null, OP)).toBe(`/safe/1/${SAFE}/token/native/10`)
    const at = open(href(ARB))
    expect(at.type).toBe(TokenScreen)
    expect(at.props).toMatchObject({ chain: ETH, safe: SAFE, token: USDC(ARB), on: ARB })
    expect(open(href(ETH)).props.on).toBeUndefined()
  })

  it('the route’s network: a chain ID, nothing else', () => {
    expect(routeNetwork('42161')).toBe(ARB)
    expect(routeNetwork(undefined)).toBeUndefined()
    for (const bad of ['', '0', 'arbitrum', '-1', '1.5', '0x1']) expect(routeNetwork(bad), bad).toBeUndefined()
  })

  it('the page: back to the Home on Ethereum, the token and its facts of Arbitrum One, Send acting on Arbitrum One alone', () => {
    const tree = expand(TokenView({ chain: ETH, on: ARB, safe: SAFE, token: USDC(ARB), label: knownLabel(ARB, USDC(ARB)), balance: 1_000_000000n, quotes: null, range: '24h', choose: () => {}, noSend: null, place: 'main' })) as Node
    // the way back, Receive and Activity: the account's Home, where it acts; Activity filtered to
    // the token on its network (test/networks-nav.test.ts)
    expect(tree.props).toMatchObject({ back: `/safe/1/${SAFE}`, testid: 'token', data: { chain: '42161' } })
    expect(one(tree, 'token-receive').props.href).toBe(`#/safe/1/${SAFE}/receive`)
    expect(one(tree, 'token-activity').props.href).toBe(`#/safe/1/${SAFE}/activity/${USDC(ARB)}/42161`)
    // the token: its network, its logo, its contract on Arbitrum One's explorer
    expect(one(tree, 'token-network').props['data-chain']).toBe(ARB)
    expect(text(one(tree, 'token-network'))).toBe('Arbitrum One')
    expect(String(find(one(tree, 'token-head'), (n) => n.type === 'img')[0].props.src)).toMatch(/42161-0xaf88d065e77c8cc2239327c5edb3a432268e5831\.svg$/)
    expect(find(one(tree, 'token-contract'), (n) => n.type === 'a')[0].props.href).toBe(`https://arbiscan.io/address/${USDC(ARB)}`)
    // Send: the form on Arbitrum One, the Home's network named for the way back
    const send = one(tree, 'token-send').props.href as string
    expect(send).toBe(`#/safe/42161/${SAFE}/send/token/${USDC(ARB)}/home/1`)
    const form = open(send)
    expect(form.type).toBe(Send)
    expect(form.props).toMatchObject({ chain: ARB, safe: SAFE, token: USDC(ARB), from: 'token', home: ETH })
  })

  it('Send from the page: the form acts on Arbitrum One, its way back the page on the Home, its way home the Home', () => {
    const form = (Send as (p: unknown) => VNode<Record<string, unknown>>)(open(sendToken(ARB, SAFE, USDC(ARB), ETH)).props)
    expect(form.props).toMatchObject({ chain: ARB, safe: SAFE, token: USDC(ARB), back: `/safe/1/${SAFE}/token/${USDC(ARB)}/42161`, home: `/safe/1/${SAFE}` })
    // and the way back leads to the page it came from, on the Home
    expect(open(form.props.back as string).props).toMatchObject({ chain: ETH, on: ARB, token: USDC(ARB) })
  })

  it('a page on the Home’s network keeps its routes as before, with no network after them', () => {
    const tree = expand(TokenView({ chain: ETH, safe: SAFE, token: USDC(ETH), label: knownLabel(ETH, USDC(ETH)), balance: 1n, quotes: null, range: '24h', choose: () => {}, noSend: null })) as Node
    expect(one(tree, 'token-send').props.href).toBe(`#/safe/1/${SAFE}/send/token/${USDC(ETH)}`)
    expect(sendToken(ETH, SAFE, null, ETH)).toBe(`/safe/1/${SAFE}/send/token/native`)
    const form = (Send as (p: unknown) => VNode<Record<string, unknown>>)(open(`#/safe/1/${SAFE}/send/token/${USDC(ETH)}`).props)
    expect(form.props).toMatchObject({ chain: ETH, back: `/safe/1/${SAFE}/token/${USDC(ETH)}`, home: `/safe/1/${SAFE}` })
  })
})

describe('Send’s list across networks', () => {
  const sorted = (eth: bigint, main: { token: Address; symbol: string; decimals: number; balance: bigint }[], usdc?: bigint) => ({ eth, main, usdc, choice: NO_CHOICE })

  it('a network’s rows as Home lists them: the Home’s ETH always, another network’s only where it holds some; the relayer’s USDC unless hidden', () => {
    const weth = getAddress('0x4200000000000000000000000000000000000006')
    expect(listRows(ETH, ETH, sorted(0n, [], 320_000000n), USDC(ETH))).toEqual([
      { chain: ETH, token: null, symbol: 'ETH', decimals: 18, balance: 0n },
      { chain: ETH, token: USDC(ETH), symbol: 'USDC', decimals: 6, balance: 320_000000n },
    ])
    expect(listRows(OP, ETH, sorted(0n, [{ token: weth, symbol: 'WETH', decimals: 18, balance: 1n }]), null)).toEqual([{ chain: OP, token: weth, symbol: 'WETH', decimals: 18, balance: 1n }])
    expect(listRows(ARB, ETH, sorted(5n, []), null).map((r) => [r.chain, r.symbol])).toEqual([[ARB, 'ETH']])
    expect(listRows(ETH, ETH, { ...sorted(1n, [], 5n), choice: { ...NO_CHOICE, hidden: [USDC(ETH)] } }, USDC(ETH)).map((r) => r.symbol)).toEqual(['ETH'])
  })

  it('each row opens the form on its own network, never the Home’s; the way back the list on the Home', () => {
    const arb = { chain: ARB, token: USDC(ARB), symbol: 'USDC', decimals: 6, balance: 1n }
    const eth = { chain: ETH, token: null, symbol: 'ETH', decimals: 18, balance: 1n }
    expect(listHref(eth, ETH, SAFE)).toBe(`#/safe/1/${SAFE}/send/pick/native`)
    expect(listHref(arb, ETH, SAFE)).toBe(`#/safe/42161/${SAFE}/send/pick/${USDC(ARB)}/home/1`)
    for (const row of [eth, arb]) {
      const route = open(listHref(row, ETH, SAFE))
      expect(route.props).toMatchObject({ chain: row.chain, token: row.token, from: 'list' })
      const form = (Send as (p: unknown) => VNode<Record<string, unknown>>)(route.props)
      expect(form.props).toMatchObject({ chain: row.chain, token: row.token, back: `/safe/1/${SAFE}/send`, home: `/safe/1/${SAFE}` })
    }
  })

  it('a token’s contract stays paired with its own network: Arbitrum One’s USDC is never sent on Ethereum, nor Ethereum’s on Arbitrum One', () => {
    for (const [chain, token] of [
      [ARB, USDC(ARB)],
      [ETH, USDC(ETH)],
      [OP, USDC(OP)],
    ] as const) {
      for (const route of [sendPick(chain, SAFE, token, undefined, ETH), sendToken(chain, SAFE, token, ETH)]) {
        const at = open(route).props
        expect(at.chain, route).toBe(chain)
        expect(at.token, route).toBe(token)
      }
    }
    expect(USDC(ARB)).not.toBe(USDC(ETH))
  })

  // Max, 16 Dec, Q98: "and dollar amounts in Send's token list too"
  it('each row with a price shows its balance’s value in dollars under its amount, as Home’s row does; one without, none', () => {
    const frost = getAddress('0xf0057000000000000000000000000000000f0057')
    const quotes: Quotes = { usd: { 'coingecko:ethereum': 3214.37, 'coingecko:usd-coin': 0.9998 }, pct: null, days: null, hours: null }
    const rows = [
      { chain: ETH, token: null, symbol: 'ETH', decimals: 18, balance: parseEther('0.42') },
      { chain: ETH, token: frost, symbol: 'FROST', decimals: 18, balance: parseEther('1500') },
      { chain: ARB, token: USDC(ARB), symbol: 'USDC', decimals: 6, balance: 1_000_000000n },
      { chain: ARB, token: null, symbol: 'ETH', decimals: 18, balance: null },
    ]
    // each at its own network's price for its token
    const usd = rows.map((r) => rowUsd(r, quotes))
    expect(usd[0]).toBeCloseTo(0.42 * 3214.37, 9)
    expect(usd[2]).toBeCloseTo(999.8, 9)
    expect([usd[1], usd[3]]).toEqual([null, null])
    // no quotes (a test network, the service off, or not read yet): no row has a value
    expect(rows.map((r) => rowUsd(r, null))).toEqual([null, null, null, null])
    const list = expand(SendRows({ rows, quotes, home: ETH, safe: SAFE }))
    const values = find(list, (n) => n.type === 'li').map((li) => find(li, byTestid('token-value')).map(text))
    expect(values).toEqual([['$1,350.04'], [], ['$999.80'], []])
    // Home's row component, its rows' links to the form as before
    expect(find(list, byTestid('send-tokens'))).toHaveLength(1)
    expect(find(list, classed('token-row')).map((a) => a.props.href)).toEqual(rows.map((r) => listHref(r, ETH, SAFE)))
    const home = expand(TokenList({ chain: ETH, safe: SAFE, eth: parseEther('0.42'), usdc: null, usdcToken: null, held: [], read: true, quotes }))
    expect(find(home, byTestid('token-value')).map(text)).toEqual(['$1,350.04'])
  })

  it('a replacement at a nonce: the Home’s network alone, its rows with no other network', () => {
    expect(sendList(ETH, SAFE, 4)).toBe(`/safe/1/${SAFE}/send/4`)
    expect(listHref({ chain: ETH, token: null, symbol: 'ETH', decimals: 18, balance: 1n }, ETH, SAFE, 4)).toBe(`#/safe/1/${SAFE}/send/4/pick/native`)
    expect(sendRoute(rest(sendPick(ETH, SAFE, null, 4)))).toEqual({ nonce: 4, token: null, from: 'list' })
  })

  it('reads home/<chain ID> after a form’s token or a replacement’s nonce, nothing else, and never on the list', () => {
    expect(sendRoute(['pick', 'native', 'home', '1'])).toEqual({ token: null, from: 'list', home: 1 })
    expect(sendRoute(['token', USDC(ARB), 'home', '1'])).toEqual({ token: USDC(ARB), from: 'token', home: 1 })
    expect(sendRoute(['pick', 'native', 'home', 'x'])).toEqual({ token: null, from: 'list' })
    expect(sendRoute(['pick', 'native', 'away', '1'])).toEqual({ token: null, from: 'list' })
    expect(sendRoute(['home', '1'])).toEqual({})
    expect(sendRoute(['7', `0x${'ab'.repeat(32)}`, 'home', '1'])).toEqual({ nonce: 7, replaces: `0x${'ab'.repeat(32)}`, home: 1 })
    expect(sendRoute(['7', 'home', '1'])).toEqual({ nonce: 7, home: 1 })
    expect(sendRoute(['7', 'home', 'x'])).toEqual({ nonce: 7 })
    expect(sendRoute(['7', `0x${'ab'.repeat(32)}`, 'away', '1'])).toEqual({ nonce: 7, replaces: `0x${'ab'.repeat(32)}` })
    // the Home's network after a form on it is left out
    expect(sendPick(ETH, SAFE, null, undefined, ETH)).toBe(`/safe/1/${SAFE}/send/pick/native`)
  })

  it('the way back and the way home stay on the Home whatever the network acted on', () => {
    expect(sendBack({ chain: ARB, safe: SAFE, homeChain: ETH, token: USDC(ARB), from: 'token' })).toEqual({ back: `/safe/1/${SAFE}/token/${USDC(ARB)}/42161`, home: `/safe/1/${SAFE}` })
    expect(sendBack({ chain: ARB, safe: SAFE, homeChain: ETH, token: USDC(ARB), from: 'list' })).toEqual({ back: `/safe/1/${SAFE}/send`, home: `/safe/1/${SAFE}` })
    expect(sendBack({ chain: ETH, safe: SAFE, homeChain: ETH, token: null, nonce: 3, filled: true })).toEqual({ back: `/safe/1/${SAFE}`, home: `/safe/1/${SAFE}` })
  })
})

describe('Replace… on a transaction on another network keeps the account’s Home (#278)', () => {
  const HASH = `0x${'ab'.repeat(32)}`
  const keys: NonceKeys = { state: 'ready', choices: { safeNonce: 5, next: 6, options: [] }, option: { nonce: 5, next: false, pending: 1, left: 2, room: null } }
  /** Where Replace… leads on the transaction `hash` at nonce 5 on `chain`, from the Home on `home`. */
  const replace = (chain: number, hash?: string, home?: number) => {
    const button = ReplaceAction({ chain, safe: SAFE, nonce: 5, keys, hash, home }) as VNode<{ 'data-testid': string; onClick: () => void }>
    expect(button.props['data-testid']).toBe('replace')
    vi.stubGlobal('location', { hash: '' })
    try {
      button.props.onClick()
      return location.hash
    } finally {
      vi.unstubAllGlobals()
    }
  }
  const call = (n: VNode<Record<string, unknown>>) => (n.type as (p: unknown) => VNode<Record<string, unknown>>)(n.props)
  /** The screen a route to Send opens: its list, its form, or the screen while it reads the transfer. */
  const sendAt = (route: string) => call(open(route))

  it('the form filled in from it: on the transaction’s network, the Home’s after it; its way back that Home', () => {
    const to = replace(ARB, HASH, ETH)
    expect(to).toBe(`/safe/42161/${SAFE}/send/5/${HASH}/home/1`)
    expect(to).toBe(sendReplace(ARB, SAFE, 5, HASH, ETH))
    expect(open(to).props).toMatchObject({ chain: ARB, safe: SAFE, nonce: 5, replaces: HASH, home: ETH })
    // while the transfer is read, and once it is filled in
    const reading = sendAt(to)
    expect(reading.type).toBe(Screen)
    expect(reading.props.back).toBe(`/safe/1/${SAFE}`)
    expect(sendBack({ chain: ARB, safe: SAFE, homeChain: ETH, token: null, nonce: 5, filled: true })).toEqual({ back: `/safe/1/${SAFE}`, home: `/safe/1/${SAFE}` })
  })

  it('the list at its nonce, where it isn’t a transfer: on its network alone; its rows’ forms and its way back keep the Home', () => {
    const list = sendReplace(ARB, SAFE, 5, undefined, ETH)
    expect(list).toBe(`/safe/42161/${SAFE}/send/5/home/1`)
    expect(replace(ARB, undefined, ETH)).toBe(list)
    expect(sendList(ARB, SAFE, 5, ETH)).toBe(list)
    const screen = call(sendAt(list))
    expect(screen.props).toMatchObject({ testid: 'send-list', back: `/safe/1/${SAFE}` })
    // a row there: the form at the nonce on Arbitrum One, back to this list, home to the Home
    const href = listHref({ chain: ARB, token: USDC(ARB), symbol: 'USDC', decimals: 6, balance: 1n }, ETH, SAFE, 5)
    expect(href).toBe(`#/safe/42161/${SAFE}/send/5/pick/${USDC(ARB)}/home/1`)
    const form = sendAt(href)
    expect(form.props).toMatchObject({ chain: ARB, nonce: 5, token: USDC(ARB), back: list, home: `/safe/1/${SAFE}`, homeChain: ETH })
    // the list gives its rows and "Another token" the Home's network
    const src = readFileSync(new URL('../src/screens/send.tsx', import.meta.url), 'utf8')
    expect(src).toContain('<SendRows rows={rows} quotes={quotes} home={homeChain} safe={props.safe} nonce={props.nonce} />')
    const rows = expand(SendRows({ rows: [{ chain: ARB, token: USDC(ARB), symbol: 'USDC', decimals: 6, balance: 1n }], quotes: null, home: ETH, safe: SAFE, nonce: 5 }))
    expect(find(rows, classed('token-row'))[0].props.href).toBe(href)
    expect(src).toContain('go(sendPick(props.chain, props.safe, parseAddress(contract), props.nonce, homeChain))')
  })

  it('on the Home’s network, as before: no network after it, its way back that Home; the transaction screen gives it the Home’s network', () => {
    expect(replace(ETH, HASH, ETH)).toBe(`/safe/1/${SAFE}/send/5/${HASH}`)
    expect(replace(ETH, HASH)).toBe(`/safe/1/${SAFE}/send/5/${HASH}`)
    expect(replace(ETH)).toBe(`/safe/1/${SAFE}/send/5`)
    expect(call(sendAt(sendReplace(ETH, SAFE, 5))).props.back).toBe(`/safe/1/${SAFE}`)
    expect(sendAt(sendPick(ETH, SAFE, null, 5)).props).toMatchObject({ back: `/safe/1/${SAFE}/send/5`, home: `/safe/1/${SAFE}` })
    const src = readFileSync(new URL('../src/screens/transaction.tsx', import.meta.url), 'utf8')
    expect(src).toMatch(/<ReplaceAction [^>]*home=\{props\.home\} \/>/)
  })
})

describe('the form and its review name the network they act on', () => {
  it('the form: “On”, the network’s logo and its name, between the amount and “To”', () => {
    const line = expand(SendNetwork({ chain: ARB })) as Node
    expect(line.props).toMatchObject({ class: 'send-network', 'data-testid': 'send-network', 'data-chain': ARB })
    const [on, logo, name] = kids(line) as [string, Node, Node]
    expect(on).toBe('On')
    expect([logo.type, logo.props.class, logo.props['data-chain'], logo.props['aria-hidden']]).toEqual(['img', 'net-logo', '42161', 'true'])
    expect([name.type, text(name)]).toEqual(['strong', 'Arbitrum One'])
  })

  it('the review: “on”, the logo and the name in the summary’s sentence after the recipient', () => {
    const line = expand(ReviewNetwork({ chain: OP })) as Node
    expect(line.props).toMatchObject({ class: 'tx-summary__network', 'data-testid': 'review-network', 'data-chain': OP })
    expect(kids(line)[0]).toBe('on')
    expect(text(find(line, (n) => n.type === 'strong')[0])).toBe('OP Mainnet')
  })

  it('a test network: its letter mark, never a mainnet’s logo; the play page’s stand-in by the name it shows', () => {
    const sepolia = expand(SendNetwork({ chain: 11155111 })) as Node
    expect(find(sepolia, (n) => n.type === 'img')).toEqual([])
    expect(find(sepolia, classed('net-mark'))[0].props.class).toBe('net-mark net-mark--sepolia')
    NETWORKS_STAND_IN.push({ chain: 11155111, as: 1 })
    const shown = expand(ReviewNetwork({ chain: 11155111 })) as Node
    // acting on the chain it is read on, named as the network it stands in for
    expect(shown.props['data-chain']).toBe(11155111)
    expect(text(find(shown, (n) => n.type === 'strong')[0])).toBe('Ethereum')
  })
})

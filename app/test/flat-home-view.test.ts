// The flat wallet's Home, token page and Activity as they draw (screens/flat-home.tsx): on local
// Anvil no dollar value is shown, Send, Receive and Activity open the wallet's own routes, and none
// of what the flat wallet doesn't support yet is there. Nothing here renders preact: the components
// are called as functions and their trees walked, the screen's frame left out and its children kept.

import { type Address, getAddress, parseEther } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import type { ActivityEntry } from '../src/lib/activity'
import { FlatActivityView, FlatHomeView, FlatTokenView, TEXTS } from '../src/screens/flat-home'
import { TEXTS as TOKEN_TEXTS } from '../src/screens/token'
import { Screen } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
}))

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const TOKEN: Address = getAddress('0x00000000000000000000000000000000000c0ffe')
const OTHER: Address = getAddress('0x0000000000000000000000000000000000005678')
const HOME = `/safe/31337/${SAFE}`
const NETWORK = 'Local Anvil · chain 31337'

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
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
const all = (tree: unknown, id: string) => find(tree, byTestid(id))
const one = (tree: unknown, id: string) => all(tree, id)[0]
const testids = (tree: unknown) => new Set(find(tree, (n) => typeof n.props['data-testid'] === 'string').map((n) => n.props['data-testid'] as string))

/** What the redesign's Home has that the flat wallet doesn't support yet. */
const UNSUPPORTED = ['go-waiting', 'queue', 'go-owners', 'menu-sites', 'menu-details', 'wallet-is-safe', 'safe-state', 'not-owner', 'safe-details', 'wallet-details', 'balance-change', 'range-cycle']

const held = [{ token: TOKEN, symbol: 'TST', decimals: 6, balance: 2_500_000n }]

describe('Home', () => {
  const home = (read = true) => expand(FlatHomeView({ chain: 31337, safe: SAFE, eth: parseEther('0.9'), held, read, quotes: null, network: NETWORK })) as Node

  it('while the tokens are read: the ETH row at once, two rows’ places held under it', () => {
    const tree = expand(FlatHomeView({ chain: 31337, safe: SAFE, eth: parseEther('0.9'), held: [], read: false, quotes: null, network: NETWORK })) as Node
    expect(one(tree, 'safe-balance').props['data-wei']).toBe(parseEther('0.9').toString())
    expect(all(tree, 'token-row')).toHaveLength(1)
    expect(all(tree, 'row-place')).toHaveLength(2)
  })

  it('shows the ETH and each token held, without dollar values and without a line about prices on a network that has none', () => {
    const tree = home()
    expect(one(tree, 'balance-figure').props['data-value']).toBe(parseEther('0.9').toString())
    expect(all(tree, 'no-price')).toEqual([])
    // under the balance: the network's name, and nothing else
    expect(find(tree, (n) => n.props?.class === 'poster__sub').map(text)).toEqual([NETWORK])
    expect(one(tree, 'safe-balance').props['data-wei']).toBe(parseEther('0.9').toString())
    const rows = all(tree, 'token-row')
    const inRow = (c: string) => rows.map((r) => text(find(r, (n) => String(n.props.class ?? '').split(' ').includes(c))[0]))
    // each a letter's mark: a local token has no logo
    expect([inRow('token-row__mark'), inRow('list-row__title'), inRow('token-row__amount')]).toEqual([['E', 'T'], ['ETH', 'TST'], ['0.9 ETH', '2.5 TST']])
    expect(rows.map((r) => r.props.href)).toEqual([`#${HOME}/token/native`, `#${HOME}/token/${TOKEN}`])
    expect(all(tree, 'token-value')).toEqual([])
    expect(text(tree)).not.toContain('$')
  })

  it('opens Send, Receive and Activity at the wallet’s own routes, and nothing it doesn’t support', () => {
    const tree = home()
    expect(['new-transfer', 'go-receive', 'activity-action'].map((id) => one(tree, id).props.href)).toEqual([`#${HOME}/send`, `#${HOME}/receive`, `#${HOME}/activity`])
    const ids = testids(tree)
    for (const id of UNSUPPORTED) expect(ids.has(id), id).toBe(false)
  })
})

describe('a token’s page', () => {
  const page = (token: Address | null, label: { symbol: string; decimals: number } | null, balance: bigint | null, error?: string) =>
    expand(FlatTokenView({ chain: 31337, safe: SAFE, token, label, balance, quotes: null, network: NETWORK, error })) as Node

  it('shows the amount held, the network and the contract, and no price', () => {
    const tree = page(TOKEN, { symbol: 'TST', decimals: 6 }, 2_500_000n)
    expect(tree.props).toMatchObject({ title: 'TST', back: '/', testid: 'token' })
    expect(one(tree, 'token-amount').props['data-value']).toBe('2500000')
    expect(all(tree, 'no-price')).toEqual([])
    expect(all(tree, 'token-usd')).toEqual([])
    expect(text(one(tree, 'token-network'))).toBe(NETWORK)
    expect(text(one(tree, 'token-contract'))).toBe(TOKEN)
    expect(one(tree, 'token-send').props.href).toBe(`#${HOME}/send`)
    expect(one(tree, 'token-receive').props.href).toBe(`#${HOME}/receive`)
    expect(one(tree, 'token-activity').props.href).toBe(`#${HOME}/activity`)
  })

  it('names ETH the network’s own coin, and says what it can’t show', () => {
    expect(text(one(page(null, { symbol: 'ETH', decimals: 18 }, 1n), 'token-contract'))).toBe(TOKEN_TEXTS.native('ETH'))
    const wrong = page(null, null, null, TOKEN_TEXTS.notToken)
    expect(text(one(wrong, 'token-error'))).toBe(TOKEN_TEXTS.notToken)
    expect(one(wrong, 'token-send').props.disabled).toBe(true)
  })
})

describe('Activity', () => {
  const NOW = Date.parse('2026-12-15T12:00:00')
  const entry = (e: Partial<ActivityEntry>): ActivityEntry => ({ id: String(Math.random()), kind: 'received', amount: null, party: OTHER, at: NOW - 60_000, hash: `0x${'11'.repeat(32)}`, explorer: null, ok: true, ...e })
  const view = (list: Parameters<typeof FlatActivityView>[0]['list'], error = '') => expand(FlatActivityView({ chain: 11155111, list, error, again: () => {}, now: NOW })) as Node

  it('lists the payments and the transfers in, newest first, by day', () => {
    const entries = [
      entry({ kind: 'sent', amount: { value: parseEther('0.1'), decimals: 18, symbol: 'ETH', token: null } }),
      entry({ kind: 'received', amount: { value: 2_500_000n, decimals: 6, symbol: 'TST', token: TOKEN } }),
      entry({ kind: 'received', amount: { value: parseEther('1'), decimals: 18, symbol: 'ETH', token: null }, at: NOW - 86_400_000 }),
    ]
    const tree = view({ entries, complete: true, blocks: 10_000n })
    expect(tree.props).toMatchObject({ title: 'Activity', back: '/', testid: 'activity' })
    expect(all(tree, 'activity-day').map((d) => text(find(d, (n) => n.type === 'h2')[0]))).toEqual(['Today', 'Yesterday'])
    expect(all(tree, 'activity-row').map((r) => r.props['data-kind'])).toEqual(['sent', 'received', 'received'])
    expect(all(tree, 'activity-amount').map((a) => a.props['data-way'])).toEqual(['out', 'in', 'in'])
    expect(all(tree, 'activity-range')).toEqual([])
  })

  it('says how far back the transfers in were read, when nothing came, and why it couldn’t read', () => {
    expect(text(one(view({ entries: [], complete: false, blocks: 10_000n }), 'activity-range'))).toBe(TEXTS.range(10_000n))
    expect(one(view({ entries: [], complete: true, blocks: 10_000n }), 'activity-empty')).toBeDefined()
    expect(one(view(null), 'activity-reading')).toBeDefined()
    expect(text(one(view(null, 'The RPC failed.'), 'activity-error'))).toContain('The RPC failed.')
  })
})

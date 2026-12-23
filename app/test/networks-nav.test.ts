// The ways between screens across the account's networks (#195, what NM2a and NM2b left): a token's
// page opens Activity filtered to that token on its network; Home shows Activity wherever any
// network the account is on has something it lists; the transaction screen a team Safe's transfer
// on another network leads to goes back to the account's Home; the bar stacks the account's
// networks on Send's list, which holds every network's rows. The links on from a transaction on
// another network keep the Home's network too. Nothing here renders
// preact: the components are called as functions and their trees walked, the screen's frame left out.

import type { VNode } from 'preact'
import { type Address, getAddress, parseEther } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { page } from '../src/play/catalog'
import { actsOn } from '../src/lib/account-menu'
import { NO_FILTER, activityPage, activityShown } from '../src/lib/activity'
import type { SafeAccount } from '../src/lib/db'
import { PRICED } from '../src/lib/prices'
import { sendList, sendPick, sendToken, txPage } from '../src/lib/send-routes'
import { ActivityScreen, Filter, activityRoute, filterWords, menuTokens } from '../src/screens/activity'
import { SafeScreen } from '../src/screens/safe-home'
import { TokenView, knownLabel } from '../src/screens/token'
import { TxScreen } from '../src/screens/transaction'
import { RoundAction, Screen } from '../src/ui'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useLayoutEffect: () => {},
  useMemo: (f: () => unknown) => f(),
  useRef: (v: unknown) => ({ current: v }),
  useId: () => 'id',
  useContext: () => ({ safeAccount: { owner: '0x00000000000000000000000000000000000000a1' }, env: {} }),
}))

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const HASH = `0x${'ab'.repeat(32)}`
const ETH = 1
const BASE = 8453
const ARB = 42161
const SEPOLIA = 11155111
// Arbitrum Sepolia: Safe runs no Transaction Service there (lib/chains.ts)
const ARB_SEPOLIA = 421614
const USDC = (chain: number) => PRICED[chain].find((t) => t.symbol === 'USDC')!.token!
const dev = {} as SafeAccount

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
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id
const one = (tree: unknown, id: string) => find(tree, byTestid(id))[0]
/** The route a hash link opens, as app.tsx reads it. */
const open = (href: string) => page(href.replace(/^#/, ''), dev) as VNode<Record<string, unknown>>
/** A token's page on the Home on `chain`, for `token` on `on`. */
const tokenView = (chain: number, on: number, token: Address | null) =>
  expand(TokenView({ chain, on, safe: SAFE, token, label: knownLabel(on, token), balance: 1n, quotes: null, range: '24h', choose: () => {}, noSend: null })) as Node

describe('a token’s page opens Activity filtered to the token on its network', () => {
  it('Arbitrum One’s USDC from the Home on Ethereum: Activity on that Home, the token and its network after it', () => {
    const href = one(tokenView(ETH, ARB, USDC(ARB)), 'token-activity').props.href as string
    expect(href).toBe(`#/safe/1/${SAFE}/activity/${USDC(ARB)}/42161`)
    const at = open(href)
    expect(at.type).toBe(ActivityScreen)
    expect(at.props).toMatchObject({ chain: ETH, safe: SAFE, filter: { chain: ARB, token: { chain: ARB, token: USDC(ARB) } } })
  })

  it('a token on the Home’s network names no network; ETH is “native”', () => {
    expect(one(tokenView(ETH, ETH, USDC(ETH)), 'token-activity').props.href).toBe(`#/safe/1/${SAFE}/activity/${USDC(ETH)}`)
    expect(one(tokenView(ETH, ETH, null), 'token-activity').props.href).toBe(`#/safe/1/${SAFE}/activity/native`)
    expect(one(tokenView(ETH, BASE, null), 'token-activity').props.href).toBe(`#/safe/1/${SAFE}/activity/native/8453`)
    expect(open(`#/safe/1/${SAFE}/activity/native`).props.filter).toEqual({ chain: ETH, token: { chain: ETH, token: null } })
    expect(activityPage(ETH, SAFE)).toBe(`/safe/1/${SAFE}/activity`)
  })

  it('the route: a token, else no filter, as Home’s Activity opens it', () => {
    expect(open(`#/safe/1/${SAFE}/activity`).props.filter).toEqual(NO_FILTER)
    for (const bad of [['usdc'], ['0x12'], [''], []]) expect(activityRoute(bad, ETH), bad.join('/')).toEqual(NO_FILTER)
    // a network that isn't one: the token on the Home's
    expect(activityRoute([USDC(ETH), 'arbitrum'], ETH)).toEqual({ chain: ETH, token: { chain: ETH, token: USDC(ETH) } })
    // each filter its own screen, started afresh
    expect(open(`#/safe/1/${SAFE}/activity/native/10`).key).not.toBe(open(`#/safe/1/${SAFE}/activity`).key)
  })

  it('Activity opens filtered: the filter’s button names the network and the token before any row is read, and shows its mark', () => {
    const at = open(`#/safe/1/${SAFE}/activity/${USDC(ARB)}/42161`)
    const screen = (ActivityScreen as (p: unknown) => VNode<{ children: unknown }>)(at.props)
    const [filter] = find(screen, (n) => n.type === Filter)
    expect(filter.props.filter).toEqual({ chain: ARB, token: { chain: ARB, token: USDC(ARB) } })
    const words = filterWords(filter.props.filter as never, filter.props.tokens as never)
    expect(words.name).toBe('Filter: Arbitrum One, USDC')
    expect(one(expand(filter), 'activity-filter-button').props['data-filtered']).toBe('true')
  })

  it('the menu’s tokens: the chosen one where no row moved it, by the symbol the app knows; a row’s symbol where one did', () => {
    const f = { chain: ARB, token: { chain: ARB, token: USDC(ARB) } }
    expect(menuTokens([], [ETH, ARB], f)).toEqual([{ chain: ARB, token: USDC(ARB), symbol: 'USDC' }])
    const row = { chain: ARB, amount: { value: 5n, decimals: 6, symbol: 'USDC.e?', token: USDC(ARB) } }
    expect(menuTokens([row], [ETH, ARB], f)).toEqual([{ chain: ARB, token: USDC(ARB), symbol: 'USDC.e?' }])
    expect(menuTokens([], [ETH, ARB], NO_FILTER)).toEqual([])
  })

  it('shown where Safe’s Transaction Service runs on the token’s network, whatever the Home’s', () => {
    expect(one(tokenView(ARB_SEPOLIA, SEPOLIA, null), 'token-activity')).toBeDefined()
    expect(one(tokenView(SEPOLIA, ARB_SEPOLIA, null), 'token-activity')).toBeUndefined()
  })
})

describe('Home’s Activity wherever any network the account is on has something it lists', () => {
  const held = (chain: number, more: Partial<{ eth: bigint; usdc: bigint | null; held: unknown[]; other: unknown[]; hidden: unknown[] }> = {}) => ({ chain, eth: 0n, usdc: null, held: [], ...more })

  it('the Home’s network once the Safe is created there, where Safe’s service runs, as before', () => {
    expect(activityShown(ETH, true, [], false)).toBe(true)
    expect(activityShown(ETH, false, [], false)).toBe(false)
    expect(activityShown(ARB_SEPOLIA, true, [], false)).toBe(false)
  })

  it('a team Safe: on another network it stands on, where Safe’s service runs', () => {
    expect(activityShown(ARB_SEPOLIA, true, [held(SEPOLIA)], false)).toBe(true)
    expect(activityShown(ETH, false, [held(ARB)], false)).toBe(true)
    expect(activityShown(SEPOLIA, false, [held(ARB_SEPOLIA)], false)).toBe(false)
  })

  it('the wallet: on another network where it holds something, which came in there; not where it holds nothing', () => {
    expect(activityShown(ETH, false, [held(BASE), held(ARB)], true)).toBe(false)
    expect(activityShown(ETH, false, [held(BASE, { eth: parseEther('0.1') })], true)).toBe(true)
    expect(activityShown(ETH, false, [held(ARB, { usdc: 1n })], true)).toBe(true)
    for (const k of ['held', 'other', 'hidden'] as const) expect(activityShown(ETH, false, [held(ARB, { [k]: [{}] })], true), k).toBe(true)
    expect(activityShown(SEPOLIA, false, [held(ARB_SEPOLIA, { eth: 1n })], true)).toBe(false)
  })
})

describe('the transaction screen on the Home’s network', () => {
  it('on the Home’s network, as before: no network after it, its back step that Home', () => {
    expect(txPage(ETH, SAFE, HASH, ETH)).toBe(`/safe/1/${SAFE}/tx/${HASH}`)
    const at = open(txPage(ETH, SAFE, HASH))
    expect(at.props.home).toBeUndefined()
    expect((TxScreen as (p: unknown) => VNode<Record<string, unknown>>)(at.props).props.back).toBe(`/safe/1/${SAFE}`)
    expect((TxScreen as (p: unknown) => VNode<Record<string, unknown>>)(open(`/safe/42161/${SAFE}/tx/${HASH}`).props).props.back).toBe(`/safe/42161/${SAFE}`)
  })
})

describe('the bar on Send’s list', () => {
  it('stacks the account’s networks: the list holds every network’s rows; the form, a replacement’s list and the transaction act on one', () => {
    expect(actsOn(`#${sendList(ETH, SAFE)}`)).toBeNull()
    expect(actsOn(`#${sendList(ETH, SAFE)}/`)).toBeNull()
    expect(actsOn(`#${sendList(ETH, SAFE, 5)}`)).toBe(ETH)
    expect(actsOn(`#${sendPick(ARB, SAFE, USDC(ARB), undefined, ETH)}`)).toBe(ARB)
    expect(actsOn(`#${sendToken(ETH, SAFE, null)}`)).toBe(ETH)
    expect(actsOn(`#${txPage(ARB, SAFE, HASH, ETH)}`)).toBe(ARB)
    // Activity filtered from a token's page lists every network still, as unfiltered
    expect(actsOn(`#${activityPage(ETH, SAFE, { chain: ARB, token: USDC(ARB) })}`)).toBeNull()
  })
})

describe('Send from a Safe’s Home, now that the play page has Send', () => {
  it('Home’s Send is enabled and opens Send on the Home’s network', () => {
    const at = { hash: '' }
    vi.stubGlobal('location', at)
    try {
      // under its dialog (screens/ask-team.tsx)
      const [send] = find((SafeScreen as (p: unknown) => VNode<{ under: VNode }>)({ chain: ETH, safe: SAFE }).props.under, (n) => n.type === RoundAction && n.props.testid === 'new-transfer')
      expect(send.props.disabled).toBeFalsy()
      ;(send.props.onClick as () => void)()
      expect(at.hash).toBe(`/safe/1/${SAFE}/send`)
    } finally {
      vi.unstubAllGlobals()
    }
  })

  it('the waiting screen is titled Pending transactions and leaves a new transfer to Home’s Send', () => {
    const waiting = expand((SafeScreen as (p: unknown) => VNode)({ chain: ETH, safe: SAFE, view: 'waiting' })) as Node
    expect([waiting.props.testid, waiting.props.title]).toEqual(['waiting', 'Pending transactions'])
    expect(one(waiting, 'new-transfer')).toBeUndefined()
    expect(one(waiting, 'refresh')).toBeDefined()
  })
})

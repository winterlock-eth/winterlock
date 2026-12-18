// Back from a transaction's details, Activity as it was (#292; screens/activity.tsx, Kept): a History
// row keeps what Activity read, its filter and its scroll as it opens the details; the details' own
// way back (activityBack, BACK) shows them with no read and scrolls where it was; taken by the next
// Activity, so Activity opened any other way, Home's or a token's, reads afresh with its own filter,
// and only for the Safe on the network it was kept for. The screen is called as a function and its
// tree walked, as networks-nav.test.ts does.

import type { VNode } from 'preact'
import { type Address, type Hex, getAddress, keccak256, parseEther, toBytes } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import type { ActivityEntry, NetHistory } from '../src/lib/activity'
import { ActivityScreen, Filter, Head, Row, activityBack, keepActivity, takeKept } from '../src/screens/activity'

const effects = vi.hoisted(() => ({ layout: [] as (() => void)[] }))
vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useLayoutEffect: (f: () => void) => void effects.layout.push(f),
  useMemo: (f: () => unknown) => f(),
  useRef: (v: unknown) => ({ current: v }),
  useId: () => 'id',
  useContext: () => ({ safeAccount: { owner: '0x00000000000000000000000000000000000000a1' }, env: {} }),
}))

const label = (s: string): Hex => keccak256(toBytes(`activity back test: ${s}`))
const addr = (s: string): Address => getAddress(`0x${label(s).slice(26)}`)
const CHAIN = 11155111
const SAFE = addr('safe')
const OTHER = addr('another safe')
const BOB = addr('bob')

const entry = (n: number): ActivityEntry => ({ id: label(`entry ${n}`), kind: 'received', amount: { value: parseEther('0.1'), decimals: 18, symbol: 'ETH', token: null }, party: BOB, at: Date.UTC(2026, 11, 10, n), hash: label(`tx ${n}`), explorer: null, ok: true })
/** Two pages read on the play page's chain, "Show more" once: 40 entries, the next page at 40. */
const HISTORY: NetHistory[] = [{ chain: CHAIN, entries: Array.from({ length: 40 }, (_, i) => entry(40 - i)), next: 40, stop: null }]
const FILTER = { chain: CHAIN, token: { chain: CHAIN, token: null } }
/** A token's page's Activity: another token on the same network. */
const USDC = { chain: CHAIN, token: { chain: CHAIN, token: addr('usdc') } }
/** What a row kept as it opened the details of the newest entry. */
const KEPT = { chain: CHAIN, safe: SAFE, nets: [CHAIN], history: HISTORY, filter: FILTER, scroll: 480, opened: { on: CHAIN, id: entry(40).id } }
const LIST = `/safe/${CHAIN}/${SAFE}/activity`

type Node = { type: unknown; props: { children?: unknown; [k: string]: any } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]

const page = { scrollTop: 0, scrollTo: vi.fn((_x: number, y: number) => void (page.scrollTop = y)) }
/** Activity on `safe`: the details' way back (`back`), else opened afresh, filtered as its route sets it (`filter`). */
const screen = (safe = SAFE, more: { back?: boolean; filter?: typeof USDC } = { back: true }) => {
  effects.layout = []
  vi.stubGlobal('document', { querySelector: () => null, scrollingElement: page })
  const tree = (ActivityScreen as (p: unknown) => VNode)({ chain: CHAIN, safe, ...more })
  for (const f of effects.layout) f()
  return tree
}

afterEach(() => {
  vi.unstubAllGlobals()
  takeKept(CHAIN, SAFE)
  page.scrollTo.mockClear()
  page.scrollTop = 0
})

describe('back from a transaction’s details', () => {
  it('shows what Activity had read, filtered as it was, with no read, scrolled where it was', () => {
    keepActivity(KEPT)
    expect(activityBack(CHAIN, SAFE, CHAIN, entry(40).id)).toBe(`${LIST}/back`)
    const tree = screen()
    expect(find(tree, (n) => n.type === Row)).toHaveLength(40)
    expect(find(tree, (n) => n.props['data-testid'] === 'activity-reading')).toEqual([])
    // the filter's button at the end of the first day's line
    const [head] = find(tree, (n) => n.type === Head && !!n.props.filter)
    expect([head.props.filter.type, head.props.filter.props.filter]).toEqual([Filter, FILTER])
    expect(find(tree, (n) => n.props['data-testid'] === 'activity-more')[0].props['data-chains']).toBe(String(CHAIN))
    expect(page.scrollTo).toHaveBeenCalledWith(0, 480)
  })

  it('a row keeps the list, its filter and its scroll as it opens the details; taken once', () => {
    keepActivity({ ...KEPT, scroll: 0 })
    const tree = screen()
    expect(takeKept(CHAIN, SAFE)).toBeNull()
    page.scrollTop = 1200
    // the second row, the second newest entry
    const [, li] = find(tree, (n) => n.type === 'li' && typeof n.props.onClick === 'function')
    li.props.onClick()
    expect(takeKept(CHAIN, SAFE)).toEqual({ ...KEPT, scroll: 1200, opened: { on: CHAIN, id: entry(39).id } })
    expect(takeKept(CHAIN, SAFE)).toBeNull()
  })

  it('opened afresh, or for another Safe or network, it reads afresh and scrolls nowhere', () => {
    expect(find(screen(), (n) => n.props['data-testid'] === 'activity-reading')).toHaveLength(1)
    keepActivity(KEPT)
    expect(find(screen(OTHER), (n) => n.type === Row)).toEqual([])
    expect(takeKept(CHAIN, SAFE)).toBeNull()
    keepActivity(KEPT)
    expect(takeKept(1, SAFE)).toBeNull()
    expect(page.scrollTo).not.toHaveBeenCalled()
  })

  it('Home’s Activity after a visit to the details reads afresh, and drops what was kept', () => {
    keepActivity(KEPT)
    // left the details through Home, then Home's Activity, on the same route the way back once shared
    const tree = screen(SAFE, {})
    expect(find(tree, (n) => n.props['data-testid'] === 'activity-reading')).toHaveLength(1)
    expect(find(tree, (n) => n.type === Row)).toEqual([])
    expect(page.scrollTo).not.toHaveBeenCalled()
    // nothing left for a later way back: those details lead to Activity afresh, and it reads afresh
    expect(activityBack(CHAIN, SAFE, CHAIN, entry(40).id)).toBe(LIST)
    expect(find(screen(), (n) => n.props['data-testid'] === 'activity-reading')).toHaveLength(1)
  })

  it('a token’s Activity after another token’s details: the token’s own filter, read afresh', () => {
    keepActivity(KEPT)
    const tree = screen(SAFE, { filter: USDC })
    expect(find(tree, (n) => n.type === Filter).map((n) => n.props.filter)).toEqual([USDC])
    expect(find(tree, (n) => n.props['data-testid'] === 'activity-reading')).toHaveLength(1)
    expect(takeKept(CHAIN, SAFE)).toBeNull()
  })

  it('details opened another way than from the row lead back to Activity afresh', () => {
    keepActivity(KEPT)
    // another entry (as Send's result opens the one it sent), another network, another Safe
    expect(activityBack(CHAIN, SAFE, CHAIN, entry(39).id)).toBe(LIST)
    expect(activityBack(CHAIN, SAFE, 1, entry(40).id)).toBe(LIST)
    expect(activityBack(CHAIN, OTHER, CHAIN, entry(40).id)).toBe(`/safe/${CHAIN}/${OTHER}/activity`)
    expect(activityBack(CHAIN, SAFE, CHAIN, entry(40).id)).toBe(`${LIST}/back`)
  })
})

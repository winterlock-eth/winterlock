// Back from a transaction's details, Activity as it was (#292; screens/activity.tsx, Kept): a History
// row keeps what Activity read, its filter and its scroll as it opens the details; the way back shows
// them with no read and scrolls where it was; taken once, so Activity opened afresh reads afresh, and
// only for the Safe on the network it was kept for. The screen is called as a function and its tree
// walked, as networks-nav.test.ts does.

import type { VNode } from 'preact'
import { type Address, type Hex, getAddress, keccak256, parseEther, toBytes } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import type { ActivityEntry, NetHistory } from '../src/lib/activity'
import { ActivityScreen, Filter, Head, Row, keepActivity, takeKept } from '../src/screens/activity'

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

type Node = { type: unknown; props: { children?: unknown; [k: string]: any } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]

const page = { scrollTop: 0, scrollTo: vi.fn((_x: number, y: number) => void (page.scrollTop = y)) }
const screen = (safe = SAFE) => {
  effects.layout = []
  vi.stubGlobal('document', { querySelector: () => null, scrollingElement: page })
  const tree = (ActivityScreen as (p: unknown) => VNode)({ chain: CHAIN, safe })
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
    keepActivity({ chain: CHAIN, safe: SAFE, nets: [CHAIN], history: HISTORY, filter: FILTER, scroll: 480 })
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
    keepActivity({ chain: CHAIN, safe: SAFE, nets: [CHAIN], history: HISTORY, filter: FILTER, scroll: 0 })
    const tree = screen()
    expect(takeKept(CHAIN, SAFE)).toBeNull()
    page.scrollTop = 1200
    const [li] = find(tree, (n) => n.type === 'li' && typeof n.props.onClick === 'function')
    li.props.onClick()
    expect(takeKept(CHAIN, SAFE)).toEqual({ chain: CHAIN, safe: SAFE, nets: [CHAIN], history: HISTORY, filter: FILTER, scroll: 1200 })
    expect(takeKept(CHAIN, SAFE)).toBeNull()
  })

  it('opened afresh, or for another Safe or network, it reads afresh and scrolls nowhere', () => {
    expect(find(screen(), (n) => n.props['data-testid'] === 'activity-reading')).toHaveLength(1)
    keepActivity({ chain: CHAIN, safe: SAFE, nets: [CHAIN], history: HISTORY, filter: FILTER, scroll: 480 })
    expect(find(screen(OTHER), (n) => n.type === Row)).toEqual([])
    expect(takeKept(CHAIN, SAFE)).toBeNull()
    keepActivity({ chain: CHAIN, safe: SAFE, nets: [CHAIN], history: HISTORY, filter: FILTER, scroll: 480 })
    expect(takeKept(1, SAFE)).toBeNull()
    expect(page.scrollTo).not.toHaveBeenCalled()
  })
})

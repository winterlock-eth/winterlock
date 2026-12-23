// Home's block of what waits counts every network the account is on (#195; Max's note of 16 Dec on
// Q157): Home's own read of its network's queue, and on the others what waits for your signature as
// the count badge counts it (lib/waiting-badge.ts), with no read of their queues; Review opens the
// network with the most for you to sign. Nothing here renders preact: the screen is called as a
// function and its tree walked.

import type { VNode } from 'preact'
import { IDBFactory } from 'fake-indexeddb'
import { getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { pendingGroups } from '../src/lib/activity'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import { type SafeAccount, getSafeAccount, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { safeView } from '../src/lib/safe-view'
import { waitingKey, watchList } from '../src/lib/waiting-badge'
import { pendingAcross } from '../src/lib/wallet-view'
import { STATES } from '../src/play/states'
import { CHAIN, SAFE, network, standIns } from '../src/play/world'
import { PendingCount, SafeScreen } from '../src/screens/safe-home'
import { page } from '../src/play/catalog'
import { txPage } from '../src/lib/send-routes'

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useMemo: (f: () => unknown) => f(),
  useRef: (v: unknown) => ({ current: v }),
  useId: () => 'id',
  useContext: () => ({ safeAccount: { owner: '0x00000000000000000000000000000000000000a1' }, env: {} }),
}))
const waits = vi.hoisted(() => ({ counts: new Map<string, number>() }))
vi.mock('../src/screens/switcher', async (orig) => ({ ...(await orig<typeof import('../src/screens/switcher')>()), useWaitsForYou: () => waits.counts }))

const ETH = 1
const ARB = 42161
const BASE = 8453
const ANOTHER = getAddress('0x5afe00000000000000000000000000000000beef')

type Node = { type: unknown; props: { children?: unknown; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]

describe('the count across networks', () => {
  it('adds what waits for you on each other network to Home’s own; what waits on the others is Home’s alone', () => {
    const here = { chain: ETH, toSign: 2, waiting: 1 }
    expect(pendingAcross(here, [])).toEqual({ toSign: 2, waiting: 1, review: ETH })
    expect(pendingAcross(here, [{ chain: ARB, toSign: 3 }, { chain: BASE, toSign: 0 }])).toEqual({ toSign: 5, waiting: 1, review: ARB })
  })

  it('Review: the network with the most for you to sign, Home’s where none has more', () => {
    expect(pendingAcross({ chain: ETH, toSign: 2, waiting: 0 }, [{ chain: ARB, toSign: 2 }]).review).toBe(ETH)
    expect(pendingAcross({ chain: ETH, toSign: 0, waiting: 4 }, [{ chain: ARB, toSign: 1 }, { chain: BASE, toSign: 3 }]).review).toBe(BASE)
    expect(pendingAcross({ chain: ETH, toSign: 0, waiting: 1 }, [{ chain: ARB, toSign: 0 }]).review).toBe(ETH)
  })
})

describe('Home’s block', () => {
  afterEach(() => {
    NETWORKS_STAND_IN.length = 0
    waits.counts = new Map()
  })

  /** Home before its own read is back: what the block shows from the badge's counts alone, its
   * count a placeholder until the queue is read (design/components.css, 59). */
  const block = () => {
    // Home under its dialog (screens/ask-team.tsx)
    const tree = (SafeScreen as (p: unknown) => VNode<{ under: VNode }>)({ chain: CHAIN, safe: SAFE }).props.under
    const [go] = find(tree, (n) => n.props['data-testid'] === 'go-waiting')
    const [count] = find(tree, (n) => n.type === PendingCount)
    const reading = find(tree, (n) => typeof n.type === 'function' && n.type.name === 'CountReading').length === 1
    return go && { href: go.props.href, n: go.props['data-count'], count: count?.props, reading }
  }

  it('shows what waits for you on the other networks, its count a placeholder while the queue is read, and Review leads to the one with the most', () => {
    NETWORKS_STAND_IN.push({ chain: CHAIN, as: ETH }, { chain: ARB, as: ARB }, { chain: BASE, as: BASE })
    waits.counts = new Map([
      [waitingKey(ARB, SAFE), 1],
      [waitingKey(BASE, SAFE), 3],
      [waitingKey(BASE, ANOTHER), 7],
    ])
    expect(block()).toEqual({ href: `#/safe/${BASE}/${SAFE}/waiting/home/${CHAIN}`, n: 4, count: undefined, reading: true })
  })

  it('Review’s way back: another network’s waiting screen leads back to the Home it was opened from, and so do its transactions', () => {
    const at = page(`/safe/${BASE}/${SAFE}/waiting/home/${CHAIN}`, {} as SafeAccount) as VNode<Record<string, unknown>>
    expect([at.type, at.props.chain, at.props.view, at.props.home]).toEqual([SafeScreen, BASE, 'waiting', CHAIN])
    const back = (p: Record<string, unknown>) => ((SafeScreen as (p: unknown) => VNode<Record<string, unknown>>)(p).props.back)
    expect(back(at.props)).toBe(`/safe/${CHAIN}/${SAFE}`)
    expect(txPage(BASE, SAFE, '0xab', at.props.home as number)).toBe(`/safe/${BASE}/${SAFE}/tx/0xab/home/${CHAIN}`)
    // opened on its own network, as before: no network after it, its back step that network's Home
    const own = page(`/safe/${CHAIN}/${SAFE}/waiting`, {} as SafeAccount) as VNode<Record<string, unknown>>
    expect(own.props.home).toBeUndefined()
    expect(back(own.props)).toBe(`/safe/${CHAIN}/${SAFE}`)
  })

  it('leaves the Home’s own network’s count to Home’s read, the block there as the badge last counted, and shows nothing where nothing waits', () => {
    NETWORKS_STAND_IN.push({ chain: CHAIN, as: ETH }, { chain: ARB, as: ARB })
    waits.counts = new Map([[waitingKey(CHAIN, SAFE), 4]])
    expect(block()).toEqual({ href: `#/safe/${CHAIN}/${SAFE}/waiting`, n: 0, count: undefined, reading: true })
    waits.counts = new Map()
    expect(block()).toBeFalsy()
  })
})

describe('the play state across networks', () => {
  afterEach(() => {
    NETWORKS_STAND_IN.length = 0
  })

  it('pending-a-networks: Home on Ethereum, 2 to sign and 1 waiting there; on Arbitrum One 3 to sign, watched by the badge; Review’s screen there', async () => {
    expect(STATES.find((s) => s.id === 'pending-a-networks')?.route).toBe('/')
    expect(STATES.find((s) => s.id === 'pending-a-networks-review')?.route).toBe(`/safe/${ARB}/${SAFE}/waiting/home/${CHAIN}`)
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await STATES.find((s) => s.id === 'pending-a-networks')!.seed!(db, w)
    const env = { db, core: w.core }
    const dev = (await getSafeAccount(db))!
    const counts = async (chain: number) => {
      const v = await safeView(env, dev, chain, SAFE)
      const q = await queue(env, dev, chain, SAFE, v.state.nonce)
      const g = pendingGroups(q.items, v.state.threshold, v.isOwner)
      return { toSign: g.toSign.length, waiting: g.waiting.length }
    }
    expect(await counts(CHAIN)).toEqual({ toSign: 2, waiting: 1 })
    expect(await counts(ARB)).toEqual({ toSign: 3, waiting: 0 })
    // the background watches the team Safe on Arbitrum One too, so the badge counts it there
    expect((await watchList(db)).safes.map((s) => [s.chain, s.safe === SAFE])).toContainEqual([ARB, true])
    expect(pendingAcross({ chain: CHAIN, toSign: 2, waiting: 1 }, [{ chain: ARB, toSign: 3 }])).toEqual({ toSign: 5, waiting: 1, review: ARB })
  })

  it('pending-a-networks-review: the relayer stand-in keeps a queue on Arbitrum One as on the play page’s chain, so the waiting screen’s read there names no queue away', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    await STATES.find((s) => s.id === 'pending-a-networks-review')!.seed!(db, w)
    const env = { db, core: w.core }
    const dev = (await getSafeAccount(db))!
    expect(w.relayer.terms().chains.map((c) => [c.chainId, c.queue])).toEqual([CHAIN, ARB, BASE].map((c) => [c, `/queue/${c}/api`]))
    const q = await queue(env, dev, ARB, SAFE, 0)
    expect([q.items.length, q.away]).toEqual([3, []])
  })
})

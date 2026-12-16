// Activity across the account's networks (#195, its second half; Max's notes of 15 Dec, Q80): the
// networks it lists, History merged newest first from one request a network and at most one a
// network for each "Show more", a network that doesn't answer said on its own line and never left
// out silently, what waits on each network, the filter (every network or one, every token or one,
// a token on its network), its clear first in its menu and its mark, and each row's network on its
// art, on every row but a signer or threshold change (Q130). The trees are walked as the other
// Activity tests walk them: nothing here lays anything out.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { type Address, type Hex, getAddress, keccak256, parseEther, parseUnits, toBytes } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { NETWORKS_STAND_IN, keepSafeNetworks } from '../src/lib/account-networks'
import {
  type ActivityEntry,
  type NetHistory,
  NO_FILTER,
  activityNetworks,
  filtering,
  mergeHistory,
  pendingShown,
  readHistories,
  readPendingOn,
  shows,
  tokenChoices,
  withNetwork,
  withToken,
} from '../src/lib/activity'
import { getSafeAccount, openDb } from '../src/lib/db'
import { chainById } from '../src/lib/chains'
import { soloSafe } from '../src/lib/solo'
import { STATES } from '../src/play/states'
import { CHAIN, L2_TOKENS, SAFE as TEAM, WALLET, network, standIns } from '../src/play/world'
import { Away, FilterView as Filter, Row, filterChoices, filterWords, pastRow, waitingRow } from '../src/screens/activity'
import { ChainStandIn, stubNetwork } from './chain-stand-in'
import { freshDb } from './helpers'
import { QueueStandIn } from './queue-stand-in'

afterEach(() => {
  vi.unstubAllGlobals()
  NETWORKS_STAND_IN.length = 0
})

const SEPOLIA = 11155111
const label = (s: string): Hex => keccak256(toBytes(`activity networks test: ${s}`))
const addr = (s: string): Address => getAddress(`0x${label(s).slice(26)}`)
const SAFE = addr('safe')
const CAROL = addr('carol')
const USDC = addr('usdc')
const ARB_USDC = L2_TOKENS[42161].usdc
/** a time on 10 Dec 2026, `m` minutes on */
const at = (m: number) => Date.UTC(2026, 11, 10, 0, m)

/** A build of mainnets, as the play page stands one in: Sepolia's chain read as Ethereum, Arbitrum
 * One and Base through stand-ins of their own; Safe's service on each at its own address. */
function mainnets() {
  const chains = { 42161: new ChainStandIn({ chainId: 42161 }), 8453: new ChainStandIn({ chainId: 8453 }) }
  NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161, ctx: async () => chains[42161].ctx() }, { chain: 8453, as: 8453, ctx: async () => chains[8453].ctx() })
  const services = Object.fromEntries([SEPOLIA, 42161, 8453].map((c) => [c, new QueueStandIn({ kind: 'service', base: chainById(c).service!, chainId: c })])) as Record<number, QueueStandIn>
  const net = stubNetwork(...Object.values(services))
  /** The requests to Safe's services, network by network, since the last call. */
  let seen = 0
  const asked = () => {
    const now = net.asked.slice(seen)
    seen = net.asked.length
    return Object.fromEntries([SEPOLIA, 42161, 8453].map((c) => [c, now.filter((u) => u.startsWith(`${chainById(c).service}/`)).length]))
  }
  return { services, asked }
}

/** `n` transfers of 1 wei in, one a minute from minute `from`, each its own hash. */
function inflow(s: QueueStandIn, n: number, from: number, name: string, token?: Address) {
  for (let i = 0; i < n; i++) s.receive(SAFE, { from: CAROL, value: BigInt(i + 1), ...(token ? { token } : {}), hash: label(`${name} ${i}`), at: new Date(at(from + i)).toISOString() })
}

const entry = (id: string, m: number, more: Partial<ActivityEntry> = {}): ActivityEntry => ({ id, kind: 'received', amount: { value: 1n, decimals: 18, symbol: 'ETH', token: null }, party: CAROL, at: at(m), hash: label(id), explorer: null, ok: true, ...more })
const net = (chain: number, entries: ActivityEntry[], next: number | null = null, stop: NetHistory['stop'] = null): NetHistory => ({ chain, entries, next, stop })
const ids = (r: { entries: { id: string }[] }) => r.entries.map((e) => e.id)

describe('the networks Activity lists', () => {
  it('the wallet on every network of the build; a team Safe on those it is listed on and those Home read it standing on; the screen’s own always', async () => {
    const { db } = await freshDb()
    const owner = addr('owner')
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })
    expect(await activityNetworks(db, SEPOLIA, soloSafe(owner), owner)).toEqual([SEPOLIA, 42161, 8453])
    expect(await activityNetworks(db, SEPOLIA, SAFE, owner)).toEqual([SEPOLIA])
    await keepSafeNetworks(db, SAFE, [SEPOLIA, 42161, 8453], [{ chain: 42161, threshold: 1, owners: [owner] }])
    expect(await activityNetworks(db, SEPOLIA, SAFE, owner)).toEqual([SEPOLIA, 42161])
    // opened on a network the member has it on alone: that one and those it stands on
    expect(await activityNetworks(db, 8453, SAFE, owner)).toEqual([42161, 8453])
    // opened on a network the build doesn't use: that one first
    expect(await activityNetworks(db, 421614, SAFE, owner)).toEqual([421614, 42161])
  })
})

describe('History across networks: one request a network', () => {
  it('opened, one page of each network, one request each; merged newest first, the same moment in the networks’ order', async () => {
    const { db } = await freshDb()
    const { services, asked } = mainnets()
    inflow(services[SEPOLIA], 2, 0, 'eth')
    inflow(services[8453], 2, 1, 'base')
    inflow(services[42161], 1, 0, 'arb')
    const nets = await readHistories(db, SAFE, [SEPOLIA, 42161, 8453])
    expect(asked()).toEqual({ [SEPOLIA]: 1, 42161: 1, 8453: 1 })
    const m = mergeHistory(nets, NO_FILTER)
    // minutes 2 (Base), 1 (Ethereum, Base), 0 (Ethereum, Arbitrum One), newest first
    expect(m.entries.map((e) => [e.chain, e.at - at(0)])).toEqual([
      [8453, 120_000],
      [SEPOLIA, 60_000],
      [8453, 60_000],
      [SEPOLIA, 0],
      [42161, 0],
    ])
    expect(m.more).toEqual([])
  })

  it('nothing older shows over something newer still unread: a network with more to read holds the others back to its oldest; Show more reads only the networks the list waits on, one page each', async () => {
    const { db } = await freshDb()
    const { services, asked } = mainnets()
    // Ethereum: 25 transfers at minutes 100 to 124, a page and a bit; Arbitrum One: 3 at minutes 0 to 2
    inflow(services[SEPOLIA], 25, 100, 'eth')
    inflow(services[42161], 3, 0, 'arb')
    let nets = await readHistories(db, SAFE, [SEPOLIA, 42161, 8453])
    asked()
    let m = mergeHistory(nets, NO_FILTER)
    // Ethereum's first page reaches minute 105: Arbitrum One's, older, wait for its next
    expect(m.entries.length).toBe(20)
    expect(m.entries.every((e) => e.chain === SEPOLIA)).toBe(true)
    expect(m.more).toEqual([SEPOLIA])
    nets = await readHistories(db, SAFE, m.more, nets)
    expect(asked()).toEqual({ [SEPOLIA]: 1, 42161: 0, 8453: 0 })
    m = mergeHistory(nets, NO_FILTER)
    expect(m.entries.length).toBe(28)
    expect(m.entries.slice(-3).map((e) => e.chain)).toEqual([42161, 42161, 42161])
    expect(m.more).toEqual([])
  })

  it('merges by the rule alone: a network still to read holds back what is older; a network whose page didn’t come holds back nothing', () => {
    const eth = net(SEPOLIA, [entry('e9', 9), entry('e5', 5)], 20)
    const arb = net(42161, [entry('a8', 8), entry('a1', 1)], null)
    // Ethereum has more: Arbitrum One's minute 1 waits
    expect(ids(mergeHistory([eth, arb], NO_FILTER))).toEqual(['e9', 'a8', 'e5'])
    expect(mergeHistory([eth, arb], NO_FILTER).more).toEqual([SEPOLIA])
    // both have more: down to the later of their oldest; Show more reads the one whose entries all show
    const arbMore = { ...arb, next: 20 }
    expect(ids(mergeHistory([eth, arbMore], NO_FILTER))).toEqual(['e9', 'a8', 'e5'])
    expect(mergeHistory([eth, arbMore], NO_FILTER).more).toEqual([SEPOLIA])
    // Ethereum's next page didn't come: it holds nothing back, and Show more doesn't ask it
    const failed = { ...eth, stop: { status: 'failed' as const, reason: 'down' as const } }
    expect(ids(mergeHistory([failed, arb], NO_FILTER))).toEqual(['e9', 'a8', 'e5', 'a1'])
    expect(mergeHistory([failed, arb], NO_FILTER).more).toEqual([])
  })

  it('a network whose service doesn’t answer: the others listed, it said on its own line with its logo, and Try again asks it again, once', async () => {
    const { db } = await freshDb()
    const { services, asked } = mainnets()
    inflow(services[SEPOLIA], 1, 0, 'eth')
    inflow(services[8453], 1, 1, 'base')
    services[8453].down = true
    const nets = await readHistories(db, SAFE, [SEPOLIA, 42161, 8453])
    asked()
    expect(nets.map((n) => [n.chain, n.stop?.status ?? 'ok', n.stop?.status === 'failed' ? n.stop.reason : null])).toEqual([
      [SEPOLIA, 'ok', null],
      [42161, 'ok', null],
      [8453, 'failed', 'down'],
    ])
    expect(mergeHistory(nets, NO_FILTER).entries.map((e) => e.chain)).toEqual([SEPOLIA])
    // its line: the network's logo and the sentence with its name
    const tree = Away({ testid: 'activity-away', lines: [{ chain: 8453, text: 'Base: Safe’s Transaction Service didn’t answer.', error: true }], again: () => {}, busy: false })!
    const flat = walk(tree)
    expect(flat.find((e) => e.cls.includes('activity__on'))?.props.role).toBe('alert')
    expect(flat.some((e) => e.props['data-testid'] === 'net-logo' && e.props['data-chain'] === '8453')).toBe(true)
    expect(textOf(tree)).toContain('Base: Safe’s Transaction Service didn’t answer.Try again')
    // asked again, it answers
    services[8453].down = false
    const again = await readHistories(db, SAFE, [8453], nets)
    expect(asked()).toEqual({ [SEPOLIA]: 0, 42161: 0, 8453: 1 })
    expect(mergeHistory(again, NO_FILTER).entries.map((e) => e.chain)).toEqual([8453, SEPOLIA])
    // nothing to say, no line
    expect(Away({ testid: 'x', lines: [], again: null, busy: false })).toBeNull()
  })
})

describe('what waits on each network', () => {
  it('nothing where no Safe stands; “failed” where the network doesn’t answer, never an empty list in its place', async () => {
    const { db } = await freshDb()
    const empty = new ChainStandIn({ chainId: 8453 })
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161, ctx: async () => Promise.reject(new Error('no answer')) }, { chain: 8453, as: 8453, ctx: async () => empty.ctx() })
    const env = { db, core: {} as never }
    expect(await readPendingOn(env, null, 8453, SAFE)).toEqual({ chain: 8453, toSign: [], waiting: [] })
    expect(await readPendingOn(env, null, 42161, SAFE)).toEqual({ chain: 42161, failed: true })
  })
})

describe('the filter: every network or one, every token or one', () => {
  beforeEach(() => {
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })
  })
  const eth = net(SEPOLIA, [entry('e-eth', 9), entry('e-usdc', 7, { amount: { value: 5n, decimals: 6, symbol: 'USDC', token: USDC } }), entry('e-call', 6, { kind: 'call', amount: null })])
  const arb = net(42161, [
    entry('a-usdc', 8, { amount: { value: 1_000_000000n, decimals: 6, symbol: 'USDC', token: ARB_USDC } }),
    entry('a-swap', 5, { kind: 'call', amount: null, swap: { out: { value: 1n, decimals: 18, symbol: 'ETH', token: null }, in: { value: 2n, decimals: 6, symbol: 'USDC', token: ARB_USDC } } }),
  ])
  const nets = [SEPOLIA, 42161, 8453]
  const rows = [...eth.entries.map((e) => ({ ...e, chain: SEPOLIA })), ...arb.entries.map((e) => ({ ...e, chain: 42161 }))]

  it('by network: that network’s rows alone; by token, the rows that moved it on its network, a swap’s two counted', () => {
    expect(ids(mergeHistory([eth, arb], withNetwork(NO_FILTER, 42161)))).toEqual(['a-usdc', 'a-swap'])
    const usdcArb = withToken(NO_FILTER, { chain: 42161, token: ARB_USDC })
    expect(ids(mergeHistory([eth, arb], usdcArb))).toEqual(['a-usdc', 'a-swap'])
    // Ethereum's USDC is another token: a token is on its network
    expect(ids(mergeHistory([eth, arb], withToken(NO_FILTER, { chain: SEPOLIA, token: USDC })))).toEqual(['e-usdc'])
    // ETH on Ethereum: what moved ETH there, not the call that moved nothing
    expect(ids(mergeHistory([eth, arb], withToken(NO_FILTER, { chain: SEPOLIA, token: null })))).toEqual(['e-eth'])
    expect(shows({ ...arb.entries[1], chain: 42161 }, withToken(NO_FILTER, { chain: 42161, token: null }))).toBe(true)
  })

  it('a token chooses its network; another network, or every network, lets it go; the token alone cleared keeps the network; “Clear the filter” clears both', () => {
    const t = withToken(NO_FILTER, { chain: 42161, token: ARB_USDC })
    expect(t).toEqual({ chain: 42161, token: { chain: 42161, token: ARB_USDC } })
    expect(withNetwork(t, 42161)).toEqual(t)
    expect(withNetwork(t, SEPOLIA)).toEqual({ chain: SEPOLIA, token: null })
    expect(withNetwork(t, null)).toEqual(NO_FILTER)
    expect(withToken(t, null)).toEqual({ chain: 42161, token: null })
    expect([filtering(NO_FILTER), filtering(t), filtering(withToken(t, null))]).toEqual([false, true, true])
    // "Clear the filter", the menu's first item while it filters, sets no filter
    let set: unknown = null
    const tree = walk(Filter({ nets, tokens: tokenChoices(rows, nets), filter: t, set: (f) => (set = f), open: true }))
    const clear = tree.find((e) => e.props['data-testid'] === 'activity-filter-clear')!
    expect([clear.props.role, textOf(clear)]).toEqual(['menuitem', 'Clear the filter'])
    const items = tree.filter((e) => /^menuitem/.test(String(e.props.role)) || e.props.role === 'separator')
    expect(items.slice(0, 3).map((e) => e.props['data-testid'] ?? e.props.role)).toEqual(['activity-filter-clear', 'separator', 'activity-filter-choice'])
    ;(clear.props.onClick as () => void)()
    expect(set).toEqual(NO_FILTER)
    // never beside the button, and not in the menu while nothing is filtered
    expect(walk(Filter({ nets, tokens: tokenChoices(rows, nets), filter: t, set: () => {}, open: false })).some((e) => e.props['data-testid'] === 'activity-filter-clear')).toBe(false)
    expect(walk(Filter({ nets, tokens: [], filter: NO_FILTER, set: () => {}, open: true })).some((e) => e.props['data-testid'] === 'activity-filter-clear')).toBe(false)
  })

  it('the menu’s tokens: each a token on a network, network by network, ETH first, then by symbol; on the network chosen alone', () => {
    const t = tokenChoices(rows, nets)
    expect(t.map((c) => [c.chain, c.symbol])).toEqual([
      [SEPOLIA, 'ETH'],
      [SEPOLIA, 'USDC'],
      [42161, 'ETH'],
      [42161, 'USDC'],
    ])
    const all = filterChoices(nets, t, NO_FILTER)
    expect(all.network.map((c) => [c.text, c.checked])).toEqual([
      ['All networks', true],
      ['Ethereum', false],
      ['Arbitrum One', false],
      ['Base', false],
    ])
    // with every network, each token says its network
    expect(all.token.map((c) => [c.text, c.meta ?? null])).toEqual([
      ['All tokens', null],
      ['ETH', 'Ethereum'],
      ['USDC', 'Ethereum'],
      ['ETH', 'Arbitrum One'],
      ['USDC', 'Arbitrum One'],
    ])
    const arbOnly = filterChoices(nets, t, withNetwork(NO_FILTER, 42161))
    expect(arbOnly.token.map((c) => [c.text, c.meta ?? null, c.checked])).toEqual([
      ['All tokens', null, true],
      ['ETH', null, false],
      ['USDC', null, false],
    ])
    expect(arbOnly.network.find((c) => c.checked)?.text).toBe('Arbitrum One')
    // picking USDC on Arbitrum One from every network's list
    expect(all.token[4].pick).toEqual({ chain: 42161, token: { chain: 42161, token: ARB_USDC } })
    // one network: no network group
    expect(filterChoices([SEPOLIA], t, NO_FILTER).network).toEqual([])
  })

  it('the button’s name says what the list shows, for a screen reader and in its tip; no line names it, the button has no words; filtered, its mark', () => {
    const t = tokenChoices(rows, nets)
    expect(filterWords(NO_FILTER, t)).toEqual({ parts: [], name: 'Filter: every network and token' })
    const f = withToken(NO_FILTER, { chain: 42161, token: ARB_USDC })
    expect(filterWords(f, t)).toEqual({ parts: ['Arbitrum One', 'USDC'], name: 'Filter: Arbitrum One, USDC' })
    const button = walk(Filter({ nets, tokens: t, filter: f, set: () => {}, open: false })).find((e) => e.props['data-testid'] === 'activity-filter-button')!
    expect([button.props['aria-haspopup'], button.props['aria-label'], button.props.title, button.props['data-filtered'], button.props.class]).toEqual(['menu', 'Filter: Arbitrum One, USDC', 'Filter: Arbitrum One, USDC', 'true', 'activity-filter activity-filter--dot'])
    expect(textOf(button)).toBe('')
    expect(walk(button).some((e) => e.props['data-testid'] === 'net-logo')).toBe(false)
    const plain = walk(Filter({ nets, tokens: t, filter: NO_FILTER, set: () => {}, open: false })).find((e) => e.props['data-testid'] === 'activity-filter-button')!
    expect([textOf(plain), plain.props['data-filtered'], plain.props.class]).toEqual(['', undefined, 'activity-filter'])
  })

  it('open, its choices are menuitemradios, the one chosen checked with its mark; choosing sets the filter', () => {
    let set: unknown = null
    const tree = Filter({ nets, tokens: tokenChoices(rows, nets), filter: withNetwork(NO_FILTER, 42161), set: (f) => (set = f), open: true })
    const choices = walk(tree).filter((e) => e.props['data-testid'] === 'activity-filter-choice')
    expect(choices.every((c) => c.props.role === 'menuitemradio')).toBe(true)
    const checked = choices.filter((c) => c.props['aria-checked'] === 'true')
    expect(checked.map((c) => c.props['data-key'])).toEqual(['42161', 'all'])
    expect(checked.every((c) => walk(c).some((e) => e.cls.includes('menu__check')))).toBe(true)
    const usdc = choices.find((c) => c.props['data-key'] === `42161:${ARB_USDC}`)!
    ;(usdc.props.onClick as () => void)()
    expect(set).toEqual({ chain: 42161, token: { chain: 42161, token: ARB_USDC } })
  })
})

describe('each row’s network', () => {
  it('its logo on the art’s bottom-right corner, its name after the title for a screen reader; a test network its mark', () => {
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })
    const arb = walk(Row({ r: pastRow(entry('a', 1)), chain: 42161 }))
    const mark = arb.find((e) => e.cls.includes('activity-art__net'))!
    expect([mark.props['data-chain'], mark.parent?.cls[0]]).toEqual(['42161', 'activity-art'])
    expect(arb.find((e) => e.cls.includes('activity-row__line'))!.kids.map((k) => textOf(k))).toContain(' on Arbitrum One')
    NETWORKS_STAND_IN.length = 0
    const sepolia = walk(Row({ r: pastRow(entry('s', 1)), chain: SEPOLIA })).find((e) => e.cls.includes('activity-art__net'))!
    expect([sepolia.tag, sepolia.props['data-mark']]).toEqual(['span', 'sepolia'])
  })

  it('on every row but a signer or threshold change (Q130): every kind of art its logo and its name; “Signer added” and its kin neither, past or waiting', () => {
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })
    const ME = addr('your signer')
    const swap = { out: { value: 1n, decimals: 18, symbol: 'ETH', token: null }, in: { value: 2n, decimals: 6, symbol: 'USDC', token: ARB_USDC } }
    const waits = (kind: 'sent' | 'signers', more: Partial<ActivityEntry> = {}) =>
      waitingRow({ id: `w ${kind}`, kind, amount: null, party: ME, signed: 1, of: 2, broken: false, chain: 42161, ...more }, TEAM, CHAIN)
    // [the row, its art, whether it carries its network]
    const rows: [string, ReturnType<typeof pastRow>, string, boolean][] = [
      ['received', pastRow(entry('t', 1)), 'token', true],
      ['sent', pastRow(entry('s', 2, { kind: 'sent' })), 'token', true],
      ['a swap', pastRow(entry('w', 3, { kind: 'call', amount: null, swap })), 'swap', true],
      ['a call that moved nothing', pastRow(entry('c', 4, { kind: 'call', amount: null })), 'party', true],
      ['a batch', pastRow(entry('b', 5, { kind: 'batch', calls: 2, amount: null, party: null })), 'none', true],
      ['settings changed', pastRow(entry('n', 6, { kind: 'other', change: 'settings', amount: null, party: null })), 'none', true],
      ['a rejection', pastRow(entry('r', 7, { kind: 'other', change: 'rejection', amount: null, party: null })), 'none', true],
      ['waiting to send', waits('sent', { amount: { value: 1n, decimals: 18, symbol: 'ETH', token: null } }), 'token', true],
      ['signer added', pastRow(entry('g', 8, { kind: 'signers', change: 'add', amount: null, party: ME })), 'party', false],
      ['signer removed', pastRow(entry('m', 9, { kind: 'signers', change: 'remove', amount: null, party: CAROL })), 'party', false],
      ['signer replaced', pastRow(entry('p', 10, { kind: 'signers', change: 'swap', amount: null, party: ME })), 'party', false],
      ['threshold changed', pastRow(entry('h', 11, { kind: 'signers', change: 'threshold', amount: null, party: null })), 'none', false],
      ['add signer, waiting', waits('signers', { change: 'add' }), 'party', false],
    ]
    for (const [name, r, art, marked] of rows) {
      const row = walk(Row({ r, chain: 42161, you: ME }))
      expect(row.find((x) => x.cls.includes('activity-art'))!.props['data-art'], name).toBe(art)
      expect(
        row.filter((x) => x.cls.includes('activity-art__net')).map((x) => [x.props['data-chain'], x.parent?.cls[0]]),
        name,
      ).toEqual(marked ? [['42161', 'activity-art']] : [])
      const said = row.filter((x) => x.cls.includes('sr-only')).map((x) => textOf(x))
      expect(said.includes(' on Arbitrum One'), name).toBe(marked)
    }
  })

  it('the screen marks no list of its own: each row by its kind, whatever the networks of the rows shown', () => {
    const screen = readFileSync(new URL('../src/screens/activity.tsx', import.meta.url), 'utf8')
    expect(screen).toContain('<Row r={r} chain={chain} you={you} ')
    expect(screen).toContain("const netMark = r.kind !== 'signers'")
  })
})

describe('the play states across networks', () => {
  async function seeded(id: string) {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const s = STATES.find((x) => x.id === id)!
    await s.seed?.(db, w)
    return { w, db, s, dev: (await getSafeAccount(db))! }
  }

  it('the wallet’s Activity across three networks, filtered by network, by token, its menu open, and a network that doesn’t answer', async () => {
    for (const id of ['activity-networks', 'activity-networks-network', 'activity-networks-token', 'activity-networks-menu', 'activity-networks-down']) {
      const { db, s, dev } = await seeded(id)
      expect(s.route, id).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
      const on = await activityNetworks(db, CHAIN, WALLET, getAddress(dev.owner))
      expect(on, id).toEqual([CHAIN, 42161, 8453])
      const nets = await readHistories(db, WALLET, on)
      const failed = nets.filter((n) => n.stop).map((n) => n.chain)
      expect(failed, id).toEqual(id === 'activity-networks-down' ? [8453] : [])
      const m = mergeHistory(nets, NO_FILTER)
      // every network but one that doesn't answer has its rows, newest first
      expect(new Set(m.entries.map((e) => e.chain)), id).toEqual(new Set(id === 'activity-networks-down' ? [CHAIN, 42161] : [CHAIN, 42161, 8453]))
      expect(m.entries.map((e) => e.at), id).toEqual([...m.entries.map((e) => e.at)].sort((a, b) => b - a))
      if (id !== 'activity-networks') expect(s.then, id).toBeTypeOf(id === 'activity-networks-down' ? 'undefined' : 'function')
      NETWORKS_STAND_IN.length = 0
    }
  })

  it('the filter’s dot, a state of its own, filtered once History shows; its menu open while it filters; the inverted and count states gone', async () => {
    for (const id of ['activity-filter-dot', 'activity-filter-menu']) {
      const { db, s } = await seeded(id)
      expect(s.route, id).toBe(`/safe/${CHAIN}/${WALLET}/activity`)
      expect(await activityNetworks(db, CHAIN, WALLET, getAddress((await getSafeAccount(db))!.owner)), id).toEqual([CHAIN, 42161, 8453])
      expect(s.then, id).toBeTypeOf('function')
      NETWORKS_STAND_IN.length = 0
    }
    for (const gone of ['activity-filter-invert', 'activity-filter-count']) expect(STATES.some((s) => s.id === gone), gone).toBe(false)
  })

  it('a row’s network mark (Q130): on every row of the wallet’s three networks, filtered to one too; on the team Safe’s, on one network or two, every row but “Signer added”', async () => {
    /** Each row's kind and whether it carries its network's logo, as Row draws it. */
    const marks = (entries: (ActivityEntry & { chain: number })[]) => entries.map((e) => [e.kind, walk(Row({ r: pastRow(e), chain: e.chain })).some((x) => x.cls.includes('activity-art__net'))])
    const everyButSigners = (entries: (ActivityEntry & { chain: number })[]) => marks(entries).every(([kind, marked]) => marked === (kind !== 'signers'))
    const wallet = await seeded('activity-networks')
    const nets = await readHistories(wallet.db, WALLET, [CHAIN, 42161, 8453])
    const all = mergeHistory(nets, NO_FILTER).entries
    expect(all.length).toBeGreaterThan(6)
    expect(marks(all).every(([, marked]) => marked)).toBe(true)
    for (const c of [CHAIN, 42161, 8453]) expect(marks(mergeHistory(nets, withNetwork(NO_FILTER, c)).entries).every(([, marked]) => marked), String(c)).toBe(true)
    expect(marks(mergeHistory(nets, withToken(NO_FILTER, { chain: 42161, token: ARB_USDC })).entries)).toEqual([['received', true]])
    NETWORKS_STAND_IN.length = 0
    // A's Activity on the team Safe, on one network: its History alone (Q148), each row with its logo
    // but the signer added; To sign's two transfers, where the groups show them, with theirs
    const team = await seeded('pending-a-activity')
    const on = await activityNetworks(team.db, CHAIN, TEAM, getAddress(team.dev.owner))
    expect(on).toEqual([CHAIN])
    const history = mergeHistory(await readHistories(team.db, TEAM, on), NO_FILTER).entries
    expect(marks(history).filter(([kind]) => kind === 'signers')).toEqual([['signers', false]])
    expect(everyButSigners(history)).toBe(true)
    const read = await readPendingOn({ db: team.db, core: team.w.core }, team.dev, CHAIN, TEAM)
    if ('failed' in read) throw new Error('the queue didn’t answer')
    expect(pendingShown([read], 'history')).toEqual({ toSign: [], waiting: [] })
    const shown = pendingShown([read], 'groups')
    expect(shown.toSign.map((p) => [p.kind, walk(Row({ r: waitingRow(p, TEAM, CHAIN), chain: p.chain })).some((x) => x.cls.includes('activity-art__net'))])).toEqual([
      ['sent', true],
      ['sent', true],
    ])
    NETWORKS_STAND_IN.length = 0
    // the team Safe on Ethereum and Arbitrum One: its History on each, every row its logo but the
    // signer added, filtered to one network too
    const two = await seeded('activity-networks-team')
    expect(two.s.route).toBe(`/safe/${CHAIN}/${TEAM}/activity`)
    const both = await activityNetworks(two.db, CHAIN, TEAM, getAddress(two.dev.owner))
    expect(both).toEqual([CHAIN, 42161])
    const rows = mergeHistory(await readHistories(two.db, TEAM, both), NO_FILTER).entries
    expect(rows.filter((e) => e.kind === 'signers').map((e) => e.chain)).toEqual([CHAIN])
    expect(rows.filter((e) => e.chain === 42161).map((e) => `${e.kind} ${e.amount?.value} ${e.amount?.symbol}`)).toEqual([`received ${parseUnits('500', 6)} USDC`])
    expect(everyButSigners(rows)).toBe(true)
    expect(everyButSigners(mergeHistory(await readHistories(two.db, TEAM, both), withNetwork(NO_FILTER, CHAIN)).entries)).toBe(true)
  })

  it('Arbitrum One’s 1,000 USDC and 0.25 ETH, Base’s 0.12 ETH and 0.8 WETH, among the wallet’s week on Ethereum', async () => {
    const { db } = await seeded('activity-networks')
    const nets = await readHistories(db, WALLET, [CHAIN, 42161, 8453])
    const of = (c: number) => mergeHistory(nets, withNetwork(NO_FILTER, c)).entries.map((e) => `${e.amount!.value} ${e.amount!.symbol}`)
    expect(of(8453)).toEqual([`${parseEther('0.8')} WETH`, `${parseEther('0.12')} ETH`])
    expect(of(42161)).toEqual([`${parseUnits('1000', 6)} USDC`, `${parseEther('0.25')} ETH`])
    expect(of(CHAIN).length).toBeGreaterThan(4)
  })
})

/** An element of a tree, its function components called. */
interface El {
  tag: string
  cls: string[]
  props: Record<string, unknown>
  kids: (El | string)[]
  parent: El | null
}

function expand(n: unknown, parent: El | null): (El | string)[] {
  if (n == null || typeof n === 'boolean') return []
  if (typeof n === 'string' || typeof n === 'number') return [String(n)]
  if (Array.isArray(n)) return n.flatMap((c) => expand(c, parent))
  const { type, props } = n as { type: unknown; props: Record<string, unknown> }
  if (typeof type === 'function') return expand((type as (p: unknown) => unknown)(props), parent)
  const el: El = { tag: String(type), cls: String(props.class ?? '').split(' ').filter(Boolean), props, kids: [], parent }
  el.kids = expand(props.children, el)
  return [el]
}

const all = (el: El): El[] => [el, ...el.kids.flatMap((k) => (typeof k === 'string' ? [] : all(k)))]
const walk = (n: unknown): El[] => expand(n, null).flatMap((e) => (typeof e === 'string' ? [] : all(e)))
const textOf = (n: unknown): string => (typeof n === 'string' ? n : (n as El).kids ? (n as El).kids.map(textOf).join('') : expand(n, null).map(textOf).join(''))

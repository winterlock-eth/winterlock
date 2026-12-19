// Receive's networks (#195, Max's Q64; screens/receive.tsx; design/components.css, 42 and 49): the
// address and every network it works on, each with its logo and name, then "Send only on these
// networks."; on one network its logo and its name at 32 px, "Send only on Sepolia."; the wallet on
// every network the build uses, a team Safe only where it was seen standing (lib/account-networks.ts,
// networksOf). Nothing here renders preact: the components are called as functions and their trees
// walked, the screen's frame, the code and Copy left out.

import { readFileSync } from 'node:fs'
import { IDBFactory } from 'fake-indexeddb'
import { getAddress } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { NETWORKS_STAND_IN, keepSafeNetworks, networksOf } from '../src/lib/account-networks'
import { openDb } from '../src/lib/db'
import { soloSafe } from '../src/lib/solo'
import { Receive, ReceiveNetworks, TEXTS } from '../src/screens/receive'
import { CopyButton, Qr, Screen } from '../src/ui'

const OWNER = getAddress('0x00000000000000000000000000000000000000a1')
const WALLET = soloSafe(OWNER)
const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const SEPOLIA = 11155111

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
  useContext: () => ({ safeAccount: { owner: '0x00000000000000000000000000000000000000a1' }, env: {} }),
}))

afterEach(() => {
  NETWORKS_STAND_IN.length = 0
})

type Node = { type: unknown; props: { children?: unknown; class?: string; [k: string]: unknown } }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.flatMap((c) => expand(c) as never)
  if (!isNode(n)) return n
  if (n.type === Screen) return { type: 'main', props: { ...n.props, children: expand(n.props.children) } }
  if (n.type === Qr || n.type === CopyButton) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const kids = (n: unknown): unknown[] => (isNode(n) ? [n.props.children].flat().filter((c) => c !== undefined && c !== null && c !== false) : [])
const find = (n: unknown, f: (x: Node) => boolean): Node[] => [...(isNode(n) && f(n) ? [n] : []), ...(Array.isArray(n) ? n : kids(n)).flatMap((x) => find(x, f))]
const text = (n: unknown): string => (typeof n === 'string' || typeof n === 'number' ? String(n) : Array.isArray(n) ? n.map(text).join('') : kids(n).map(text).join(''))
const classed = (c: string) => (n: Node) => String(n.props.class ?? '').split(' ').includes(c)
const byTestid = (id: string) => (n: Node) => n.props['data-testid'] === id

/** The build of mainnets the play page stands in: its chain as Ethereum, Arbitrum One and Base. */
const mainnets = () => NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, { chain: SEPOLIA, as: 1 }, { chain: 42161, as: 42161 }, { chain: 8453, as: 8453 })

describe('Receive’s networks', () => {
  it('several: each its logo and its name in the list, then “Send only on these networks.”', () => {
    mainnets()
    const note = expand(ReceiveNetworks({ chains: [SEPOLIA, 42161, 8453] })) as Node
    expect(note.props).toMatchObject({ class: 'note note--pending receive__network', 'data-testid': 'receive-networks' })
    const [list] = find(note, (n) => n.type === 'ul')
    expect(list.props).toMatchObject({ class: 'receive__networks', role: 'list' })
    const items = find(list, (n) => n.type === 'li')
    expect(items.map(text)).toEqual(['Ethereum', 'Arbitrum One', 'Base'])
    // each its logo before its name, decoration, 16 px
    expect(items.map((li) => (kids(li)[0] as Node).props)).toMatchObject([1, 42161, 8453].map((c) => ({ class: 'net-logo', 'data-chain': String(c), 'aria-hidden': 'true', width: 16 })))
    expect(find(note, classed('receive__network-name'))).toEqual([])
    expect(text(find(note, byTestid('receive-network'))[0])).toBe('Send only on these networks.')
  })

  it('one: its logo at 24 px and its name at 32 px, “Send only on Sepolia.”; a test network keeps its letter mark', () => {
    const note = expand(ReceiveNetworks({ chains: [SEPOLIA] })) as Node
    const [name] = find(note, classed('receive__network-name'))
    expect(text(name)).toBe('Sepolia')
    const [mark] = kids(name) as Node[]
    expect([mark.type, mark.props.class]).toEqual(['span', 'net-mark net-mark--sepolia'])
    expect(find(note, (n) => n.type === 'ul')).toEqual([])
    expect(text(find(note, byTestid('receive-network'))[0])).toBe('Send only on Sepolia.')
    NETWORKS_STAND_IN.push({ chain: SEPOLIA, as: 1 })
    const eth = expand(ReceiveNetworks({ chains: [SEPOLIA] })) as Node
    expect((kids(find(eth, classed('receive__network-name'))[0])[0] as Node).props).toMatchObject({ class: 'net-logo', width: 24, 'data-chain': '1' })
  })

  it('the wallet: every network the build uses, at once, before it exists on them', () => {
    mainnets()
    const tree = expand(Receive({ chain: SEPOLIA, safe: WALLET })) as Node
    expect(find(tree, byTestid('receive-networks'))[0].props['data-chains']).toBe(`${SEPOLIA} 42161 8453`)
    expect(find(tree, byTestid('receive-address'))[0].props['data-value']).toBe(WALLET)
    // the networks first, then the code, then the address
    const [section] = find(tree, classed('receive'))
    expect((kids(section) as Node[]).map((k) => k.props.class)).toEqual(['note note--pending receive__network', 'receive__poster', 'receive__address'])
    // the code alone on the night ground: no bands of colour under it (Q289)
    expect((kids(find(tree, classed('receive__poster'))[0]) as Node[]).map((k) => k.type)).toEqual([Qr])
  })

  it('the move step’s fold: the networks it can receive on now, before it exists', () => {
    mainnets()
    const tree = expand(Receive({ chain: SEPOLIA, safe: WALLET, move: true })) as Node
    expect(text(find(tree, byTestid('receive-move-why'))[0])).toBe(`${TEXTS.why}Your Winterlock Wallet’s address is fixed already, so it can receive them on Ethereum, Arbitrum One and Base now, before it exists.`)
    NETWORKS_STAND_IN.length = 0
    const one = expand(Receive({ chain: SEPOLIA, safe: WALLET, move: true })) as Node
    expect(text(find(one, byTestid('receive-move-why'))[0])).toMatch(/receive them on Sepolia now, before it exists\.$/)
  })

  it('a team Safe: nothing named until its networks are read, never the build’s others', () => {
    mainnets()
    const tree = expand(Receive({ chain: SEPOLIA, safe: SAFE })) as Node
    expect(find(tree, byTestid('receive-networks'))).toEqual([])
    expect(find(tree, byTestid('receive-address'))).toHaveLength(1)
  })
})

describe('the networks it names (networksOf)', () => {
  it('the wallet every network of the build; a team Safe the ones it is listed or was read standing on, in the build’s order', async () => {
    mainnets()
    const db = await openDb(new IDBFactory())
    expect(await networksOf(db, WALLET, OWNER, [SEPOLIA])).toEqual([SEPOLIA, 42161, 8453])
    // nothing kept: the network at hand alone
    expect(await networksOf(db, SAFE, OWNER, [SEPOLIA])).toEqual([SEPOLIA])
    await keepSafeNetworks(db, SAFE, [42161, 8453], [{ chain: 42161, threshold: 1, owners: [OWNER] }])
    expect(await networksOf(db, SAFE, OWNER, [SEPOLIA])).toEqual([SEPOLIA, 42161])
    // not on a network it wasn't seen on, even listed elsewhere
    expect(await networksOf(db, SAFE, OWNER, [SEPOLIA, 421614])).toEqual([SEPOLIA, 42161])
    // a network the build doesn't use: that one alone, as before
    expect(await networksOf(db, getAddress('0x00000000000000000000000000000000000000b2'), null, [1])).toEqual([1])
  })
})

describe('the design copy', () => {
  const CSS = readFileSync(new URL('../../design/components.css', import.meta.url), 'utf8').replace(/\/\*[\s\S]*?\*\//g, '')
  const rule = (selector: string) => {
    const at = CSS.indexOf(`${selector} {`)
    expect(at, selector).toBeGreaterThan(-1)
    return CSS.slice(at, CSS.indexOf('}', at))
  }

  it('the list wraps as words do, a network never broken, 12 px between two (the spacing rule’s groups)', () => {
    expect(rule('.receive__networks')).toMatch(/flex-wrap: wrap/)
    expect(rule('.receive__networks')).toMatch(/gap: 0 var\(--space-3\)/)
    expect(rule('.receive__networks > li')).toMatch(/white-space: nowrap/)
    expect(rule('.receive__networks > li')).toMatch(/gap: var\(--space-2\)/)
  })

  it('no bands of colour under the code (Q289)', () => {
    expect(CSS).not.toContain('.receive__strata')
  })

  it('one network: its logo at the picture’s size on the name’s line', () => {
    expect(rule('.receive__network-name')).toMatch(/display: flex/)
    expect(rule('.receive__network-name > :is(.net-logo, .net-mark)')).toMatch(/width: var\(--picture\)/)
  })
})

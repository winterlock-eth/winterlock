// The waiting screen's recipients by name (#283): a transfer's line in a list (screens/safe-shared.tsx,
// Describe without reads, as Home's waiting screen shows each entry) names its recipient as Activity
// names a party (lib/activity.ts, partyName): the member's own accounts and Winterlock signer on any
// network first, then their address book; its picture and short address after the name, and alone
// where nothing names it. The function components are called and the tree walked, as
// activity-detail.test.ts does. The play state that showed Carol's bare address (#297) names her.

import { IDBFactory } from 'fake-indexeddb'
import { type Address, encodeFunctionData, getAddress, isAddressEqual, keccak256, parseAbi, parseEther, toBytes } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { NETWORKS_STAND_IN } from '../src/lib/account-networks'
import { getSafeAccount, openDb } from '../src/lib/db'
import { queue } from '../src/lib/flows'
import { addressBook } from '../src/lib/recipients'
import { decode, safeTx } from '../src/lib/safe'
import type { JoinedSafe } from '../src/lib/safe-list'
import { soloSafe } from '../src/lib/solo'
import { STATES } from '../src/play/states'
import { CAROL as PLAY_CAROL, SAFE as PLAY_SAFE, network, standIns } from '../src/play/world'
import { Describe } from '../src/screens/safe-shared'

const addr = (s: string): Address => getAddress(`0x${keccak256(toBytes(`waiting names test: ${s}`)).slice(26)}`)
const at = vi.hoisted(() => ({ owner: '0x00000000000000000000000000000000000000a1', book: null as Map<string, string> | null, safes: [] as unknown[] }))

vi.mock('preact/hooks', async (orig) => ({
  ...(await orig<typeof import('preact/hooks')>()),
  // the one state a null starts, the address book as the list's effect reads it
  useState: (v: unknown) => [typeof v === 'function' ? (v as () => unknown)() : v === null ? at.book : v, () => {}],
  useEffect: () => {},
  useId: () => 'id',
  useContext: () => ({ safeAccount: { owner: at.owner }, env: {} }),
}))
vi.mock('../src/screens/switcher', async (orig) => ({ ...(await orig<typeof import('../src/screens/switcher')>()), useJoinedSafes: () => at.safes }))

const OWNER = getAddress(at.owner)
const SAFE = addr('the team safe')
const BOB = addr('bob')
const CAROL = addr('carol')
const STRANGER = addr('someone nothing names')
const TREASURY = addr('a safe on another network')
const USDC = addr('usdc')

type Node = { type: unknown; props: Record<string, any> }
const isNode = (n: unknown): n is Node => !!n && typeof n === 'object' && 'type' in n
/** `n` with every function component called, down to the elements. */
function expand(n: unknown): unknown {
  if (Array.isArray(n)) return n.map(expand)
  if (!isNode(n)) return n
  if (typeof n.type === 'function') return expand((n.type as (p: unknown) => unknown)(n.props))
  return { ...n, props: { ...n.props, children: expand(n.props.children) } }
}
const all = (n: unknown): Node[] => (Array.isArray(n) ? n.flatMap(all) : isNode(n) ? [n, ...all(n.props.children)] : [])
const text = (n: unknown): string => (Array.isArray(n) ? n.map(text).join('') : isNode(n) ? text(n.props.children) : n === null || n === undefined || typeof n === 'boolean' ? '' : String(n))

/** The listed line of a transfer of 0.25 ETH to `to`, or of 500 USDC where `token`. */
function line(to: Address, token = false) {
  const tx = token
    ? safeTx({ to: USDC, data: encodeFunctionData({ abi: parseAbi(['function transfer(address to, uint256 amount) returns (bool)']), functionName: 'transfer', args: [to, 500_000_000n] }), nonce: 4n })
    : safeTx({ to, value: parseEther('0.25'), nonce: 3n })
  const tree = expand(Describe({ d: decode(tx, SAFE).decoded, tokens: { [USDC.toLowerCase()]: { symbol: 'USDC', decimals: 6 } }, safe: SAFE }))
  const name = all(tree).find((e) => e.props['data-testid'] === 'tx-to-name')
  return { text: text(tree), name: name && { name: text(name), from: name.props['data-from'] }, address: all(tree).find((e) => e.props.class === 'addr-short')?.props.title }
}

describe('the waiting screen’s recipients', () => {
  beforeEach(() => {
    at.book = new Map([
      [BOB.toLowerCase(), 'Bob'],
      [CAROL.toLowerCase(), 'Carol'],
      [soloSafe(OWNER).toLowerCase(), 'My wallet in the book'],
    ])
    at.safes = [{ chain: 42161, safe: TREASURY, at: 0, name: 'Treasury' }] satisfies JoinedSafe[]
  })

  it('names a recipient from the address book, before its picture and short address (#283)', () => {
    const bob = line(BOB)
    expect(bob.name).toEqual({ name: 'Bob', from: 'book' })
    expect(bob.text.startsWith('Send 0.25 ETH to Bob')).toBe(true)
    expect(bob.address).toBe(BOB)
    expect(line(CAROL, true).name).toEqual({ name: 'Carol', from: 'book' })
  })

  it('names the member’s own accounts first, on any network, and their Winterlock signer', () => {
    expect(line(soloSafe(OWNER)).name).toEqual({ name: 'Winterlock Wallet', from: 'account' })
    expect(line(TREASURY).name).toEqual({ name: 'Treasury', from: 'account' })
    expect(line(OWNER).name).toEqual({ name: 'You', from: 'account' })
  })

  it('leaves an address nothing names as it was: its picture and short address alone', () => {
    const stranger = line(STRANGER)
    expect(stranger.name).toBeUndefined()
    expect(stranger.address).toBe(STRANGER)
    at.book = null
    expect(line(BOB).name).toBeUndefined()
  })
})

describe('the play page', () => {
  afterEach(() => {
    vi.unstubAllGlobals()
    NETWORKS_STAND_IN.length = 0
  })

  it('pending-a-networks-review: its three payments go to Carol, whom the address book there names, as its label says (#297)', async () => {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === 'pending-a-networks-review')!
    await state.seed!(db, w)
    const q = await queue({ db, core: w.core }, (await getSafeAccount(db))!, 42161, PLAY_SAFE, 0)
    expect(q.items.map((i) => i.decoding.decoded.kind === 'eth' && i.decoding.decoded.to)).toEqual([PLAY_CAROL, PLAY_CAROL, PLAY_CAROL])
    expect((await addressBook(db)).find((e) => isAddressEqual(e.address, PLAY_CAROL))?.name).toBe('Carol')
    expect(state.label).toContain('three payments to Carol, her name from your address book before her picture and short address')
  })
})

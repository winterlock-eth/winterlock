// An ENS name typed into Send's "To" on the screen (screens/send.tsx, screens/recipients.tsx): what
// the field takes for a name, the one place its text becomes an address (recipientOf, the address
// the lookup gave for the text as it stands, never a fresh lookup), the line under the address
// saying where it came from, and each failure's one line; and the play page's states of each
// (src/play/states.ts, send-name-*), against the play world's ENS (src/play/world.ts, FORWARD).

import { IDBFactory } from 'fake-indexeddb'
import { type Address, getAddress, keccak256, toBytes } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { openDb } from '../src/lib/db'
import { NETWORKS_STAND_IN, shownAs } from '../src/lib/account-networks'
import { chainById } from '../src/lib/chains'
import { type TypedName, ensAddress, forgetTypedNames, nameChainOf, namesOn } from '../src/lib/ens'
import { addressBook, bookName, recipientName } from '../src/lib/recipients'
import { STATES } from '../src/play/states'
import { BOB, CAROL, CHAIN, DAVE, ENS_NAMES, WALLET, network, standIns } from '../src/play/world'
import { LookupDots, NAME_TEXTS, type NamedTo, nameFailure, nameShown } from '../src/screens/recipients'
import { ReviewNetwork, SendNetwork, looksLikeName, recipientOf } from '../src/screens/send'

const SOMEONE: Address = getAddress(`0x${keccak256(toBytes('send names test: someone')).slice(26)}`)
const ARB = 42161
const named = (typed: string, got: TypedName | null, chain = ARB): NamedTo => ({ typed, chain, got })
const fail = (why: Extract<TypedName, { ok: false }>['why'], name: string | null = 'dave.eth', chain?: number): Extract<TypedName, { ok: false }> => ({ ok: false, name, why, ...(chain ? { chain } : {}) })

describe('a name typed into Send’s “To”', () => {
  it('is looked up where the text has a dot between two labels and isn’t an address', () => {
    expect(['dave.eth', ' Dave.ETH ', 'jesse.base.eth', 'bad name.eth', 'brian.cb.id'].map(looksLikeName)).toEqual([true, true, true, true, true])
    expect(['', 'dave', 'dave.', '.eth', '0xabc.eth', SOMEONE, `ethereum:${SOMEONE}`].map(looksLikeName)).toEqual([false, false, false, false, false, false, false])
    expect(NAME_TEXTS.placeholder).toBe('0x… or ENS name')
  })

  it('becomes the address its lookup gave, for the text as it stands; an address stays an address; never a fresh lookup', () => {
    const ok: TypedName = { ok: true, name: 'dave.eth', address: SOMEONE, from: 'default', noCode: false }
    expect(recipientOf('dave.eth', named('dave.eth', ok))).toBe(SOMEONE)
    expect(recipientOf(' dave.eth ', named('dave.eth', ok))).toBe(SOMEONE)
    // an address, wherever names are taken or not
    expect(recipientOf(SOMEONE.toLowerCase(), named('dave.eth', ok))).toBe(SOMEONE)
    expect(recipientOf(SOMEONE)).toBe(SOMEONE)
    // where Send takes no names (a test network): a name isn't an address
    expect(() => recipientOf('dave.eth')).toThrow('That isn’t an address: 0x and 40 hex digits.')
    // still looked up, not yet looked up, or a lookup for other text: not yet an address
    expect(() => recipientOf('dave.eth', named('dave.eth', null))).toThrow('Still looking up dave.eth: try again in a moment.')
    expect(() => recipientOf('dave.eth', null)).toThrow('Still looking up dave.eth')
    expect(() => recipientOf('dave.eth', named('bob.eth', { ...ok, name: 'bob.eth' }))).toThrow('Still looking up dave.eth')
    // a failed lookup: its line
    expect(() => recipientOf('nobody.eth', named('nobody.eth', fail('no-name', 'nobody.eth')))).toThrow('There’s no ENS name nobody.eth.')
  })

  it('stands over the address with where it came from: the network’s own, every network’s, or Ethereum’s; a gateway named; the warning of #201', () => {
    const base = { ok: true as const, name: 'dave.eth', address: SOMEONE, noCode: false }
    expect(nameShown({ ...base, from: 'network' }, 1)).toEqual({ name: 'dave.eth', kind: 'ens', ens: 'dave.eth', from: 'network', line: 'ENS: its address for Ethereum.' })
    expect(nameShown({ ...base, from: 'network' }, ARB).line).toBe('ENS: its address for Arbitrum One.')
    expect(nameShown({ ...base, from: 'default' }, ARB).line).toBe('ENS: its address for every network.')
    // a name kept offchain: its gateway in place of the network, so the line keeps one line
    // (Max, 15 Dec: "cb.id -> make the info a one line under it")
    expect(nameShown({ ...base, name: 'carol.cb.id', from: 'network', via: 'api.coinbase.com' }, 1).line).toBe('ENS via api.coinbase.com')
    expect(nameShown({ ...base, name: 'carol.cb.id', from: 'default', via: 'api.coinbase.com' }, ARB).line).toBe('ENS via api.coinbase.com')
    // on an L2 its Ethereum address, the ENS name first (#267); kept offchain, its gateway in its place
    expect(nameShown({ ...base, name: 'alice.eth', from: 'ethereum' }, ARB).line).toBe('alice.eth · Ethereum’s, not Arbitrum One’s')
    expect(nameShown({ ...base, name: 'alice.eth', from: 'ethereum' }, 10).line).toBe('alice.eth · Ethereum’s, not OP Mainnet’s')
    expect(nameShown({ ...base, name: 'carol.cb.id', from: 'ethereum', via: 'api.coinbase.com' }, ARB).line).toBe('ENS via api.coinbase.com')
    expect(nameShown({ ...base, from: 'default', noCode: true }, 10).warn).toBe('That address is a contract on Ethereum but has no code on OP Mainnet. Check that they can receive here.')
    expect(nameShown({ ...base, from: 'default' }, 10).warn).toBeUndefined()
  })

  it('follows Activity’s rule: where your accounts or the address book name the address, that name stands over it and the ENS name leads the line under it', () => {
    const base = { ok: true as const, name: 'alice.eth', address: SOMEONE, noCode: false }
    // the ENS name says the address is ENS's, so the line keeps one line beside the picture at 320 px
    // ("bob.eth · its address for Arbitrum One" 215 px of 242.5; with "ENS: " and the full stop 248)
    expect(nameShown({ ...base, from: 'network' }, ARB, { kind: 'book', name: 'Alice' })).toEqual({ name: 'Alice', kind: 'book', ens: 'alice.eth', from: 'network', line: 'alice.eth · its address for Arbitrum One' })
    expect(nameShown({ ...base, name: 'bob.eth', from: 'network' }, ARB, { kind: 'book', name: 'Bob' }).line).toBe('bob.eth · its address for Arbitrum One')
    expect(nameShown({ ...base, from: 'network' }, 10, { kind: 'own', name: 'Treasury' }).line).toBe('alice.eth · its address for OP Mainnet')
    expect(nameShown({ ...base, from: 'default' }, ARB, { kind: 'book', name: 'Alice' }).line).toBe('alice.eth · its address for every network')
    expect(nameShown({ ...base, from: 'default', via: 'api.coinbase.com' }, ARB, { kind: 'own', name: 'Treasury' })).toMatchObject({ name: 'Treasury', kind: 'own', line: 'alice.eth · ENS via api.coinbase.com' })
    // the Ethereum address's line names the ENS name already; a gateway's takes it first, as every line
    expect(nameShown({ ...base, from: 'ethereum' }, ARB, { kind: 'book', name: 'Alice' })).toMatchObject({ name: 'Alice', line: 'alice.eth · Ethereum’s, not Arbitrum One’s' })
    expect(nameShown({ ...base, name: 'carol.cb.id', from: 'ethereum', via: 'api.coinbase.com' }, ARB, { kind: 'book', name: 'Carol' })).toMatchObject({ name: 'Carol', line: 'carol.cb.id · ENS via api.coinbase.com' })
    // an address book entry without a name: the ENS name over the address
    expect(nameShown({ ...base, from: 'network' }, ARB, { kind: 'book', name: '' })).toMatchObject({ name: 'alice.eth', kind: 'ens', line: 'ENS: its address for Arbitrum One.' })
  })

  it('says each failure in one short line, naming the network', () => {
    expect(nameFailure(fail('invalid', null), 'bad name.eth', ARB)).toBe('That isn’t an address or an ENS name.')
    expect(nameFailure(fail('no-name', 'nobody.eth'), 'nobody.eth', ARB)).toBe('There’s no ENS name nobody.eth.')
    expect(nameFailure(fail('no-address', 'empty.eth'), 'empty.eth', 10)).toBe('empty.eth has no address for OP Mainnet.')
    expect(nameFailure(fail('contract', 'team.eth', 1), 'team.eth', ARB)).toBe('This name points to a contract on Ethereum, which may not be the same on Arbitrum One. Ask for their Arbitrum One address.')
    expect(nameFailure(fail('contract', 'team.eth', ARB), 'team.eth', ARB)).toBe('team.eth’s Ethereum address is a contract on Arbitrum One, not an ordinary account. Ask for their Arbitrum One address.')
    expect(nameFailure(fail('offchain', 'carol.cb.id'), 'carol.cb.id', 1)).toBe('carol.cb.id is kept offchain, and ENS gateways are switched off in Settings.')
    expect(nameFailure(fail('gateway', 'down.cb.id'), 'down.cb.id', 1)).toBe('down.cb.id’s gateway didn’t answer. Try again.')
    // a .eth name whose registration has expired (#260): one line under the field at 320 px
    expect(nameFailure(fail('expired', 'old.eth'), 'old.eth', ARB)).toBe('Expired name. Ask for their address.')
    expect(nameFailure(fail('no-answer', 'busy.eth', 1), 'busy.eth', ARB)).toBe('Ethereum’s node didn’t answer. Try again.')
    expect(nameFailure(fail('no-answer', 'busy.eth', ARB), 'busy.eth', ARB)).toBe('Arbitrum One’s node didn’t answer. Try again.')
  })
})

// The play page's states of a name typed into "To" (src/play/states.ts, send-name-*), in Node: each
// seeds the week's wallet with its network standing in for a main network (lib/chain.ts,
// NETWORKS_STAND_IN), and the lookup Send makes gives what the state is for, said in its line.
describe('play states: a name typed into “To”', () => {
  afterEach(() => {
    vi.unstubAllGlobals()
    NETWORKS_STAND_IN.length = 0
    forgetTypedNames()
  })

  /** The words of a preact element and its children, as it renders them. */
  const words = (n: unknown): string =>
    typeof n === 'string' ? n : Array.isArray(n) ? n.map(words).join('') : n && typeof n === 'object' && 'props' in n ? words((n as { props: { children?: unknown } }).props.children) : ''

  async function seeded(id: string) {
    const w = standIns()
    network(w)
    const db = await openDb(new IDBFactory())
    const state = STATES.find((s) => s.id === id)!
    expect(state.route, id).toBe(`/safe/${CHAIN}/${WALLET}/send/pick/native`)
    expect(state.then, id).toBeTypeOf('function')
    await state.seed!(db, w)
    return { db, w }
  }

  /** The state, the name it types, the network it stands in for, and what Send shows under "To". */
  const CASES: [string, string, number, Partial<TypedName>, string, string?][] = [
    ['send-name-ethereum', 'dave.eth', 1, { ok: true, address: DAVE, from: 'network' }, 'ENS: its address for Ethereum.'],
    ['send-name-default', 'dave.eth', 42161, { ok: true, address: DAVE, from: 'default', noCode: false }, 'ENS: its address for every network.'],
    ['send-name-fallback', 'bob.eth', 42161, { ok: true, address: BOB, from: 'ethereum' }, 'bob.eth · Ethereum’s, not Arbitrum One’s', 'Bob'],
    ['send-name-known', 'bob.eth', 1, { ok: true, address: BOB, from: 'network' }, 'bob.eth · its address for Ethereum', 'Bob'],
    ['send-name-gateway', 'carol.cb.id', 1, { ok: true, address: CAROL, from: 'network', via: 'api.coinbase.com' }, 'carol.cb.id · ENS via api.coinbase.com', 'Carol'],
    ['send-name-contract', 'team.eth', 42161, { ok: false, why: 'contract', chain: 1 }, 'This name points to a contract on Ethereum, which may not be the same on Arbitrum One. Ask for their Arbitrum One address.'],
    ['send-name-invalid', 'bad name.eth', 42161, { ok: false, why: 'invalid' }, 'That isn’t an address or an ENS name.'],
    ['send-name-none', 'nobody.eth', 42161, { ok: false, why: 'no-name' }, 'There’s no ENS name nobody.eth.'],
    ['send-name-no-address', 'empty.eth', 10, { ok: false, why: 'no-address' }, 'empty.eth has no address for OP Mainnet.'],
    ['send-name-offchain', 'carol.cb.id', 1, { ok: false, why: 'offchain' }, 'carol.cb.id is kept offchain, and ENS gateways are switched off in Settings.'],
    ['send-name-gateway-down', 'down.cb.id', 1, { ok: false, why: 'gateway' }, 'down.cb.id’s gateway didn’t answer. Try again.'],
    ['send-name-expired', 'old.eth', 1, { ok: false, why: 'expired' }, 'Expired name. Ask for their address.'],
    ['send-name-no-answer', 'busy.eth', 42161, { ok: false, why: 'no-answer', chain: 1 }, 'Ethereum’s node didn’t answer. Try again.'],
  ]

  for (const [id, typed, as, want, line, over] of CASES)
    it(`${id}: ${typed} on ${as === 1 ? 'Ethereum' : as === 10 ? 'OP Mainnet' : 'Arbitrum One'}, “${line}”`, async () => {
      const { db } = await seeded(id)
      expect([namesOn(CHAIN), nameChainOf(CHAIN)]).toEqual([true, as])
      // one network named everywhere: the form's "On", the review's "on" and the bar's logo name the
      // network the name is looked up for, never the play page's own
      expect(shownAs(CHAIN)).toBe(as)
      expect([words(SendNetwork({ chain: CHAIN })), words(ReviewNetwork({ chain: CHAIN }))]).toEqual([`On${chainById(as).name}`, `on${chainById(as).name}`])
      const got = await ensAddress(db, typed, CHAIN)
      expect(got).toMatchObject(want)
      // the address book's name over the address where it has one (Bob's), as Send shows it
      const known = got.ok ? recipientName(got.address, [], await addressBook(db)) : null
      expect(got.ok ? nameShown(got, as, known).line : nameFailure(got, typed, as)).toBe(line)
      if (got.ok) expect(nameShown(got, as, known).name).toBe(over ?? got.name)
      // the gateway asked only for a name kept offchain, and only while it is on
      if (id === 'send-name-offchain') expect(ENS_NAMES.fetched.filter((f) => f.url.includes('carol'))).toEqual([])
    })

  it('send-name-reading: slow.eth’s lookup hasn’t answered, so “Looking up slow.eth” and three dots lit in turn stand under the field', async () => {
    const { db } = await seeded('send-name-reading')
    const got = await Promise.race([ensAddress(db, 'slow.eth', CHAIN), new Promise((r) => setTimeout(() => r('reading'), 200))])
    expect(got).toBe('reading')
    expect(NAME_TEXTS.reading('slow.eth')).toBe('Looking up slow.eth')
    const dots = LookupDots() as unknown as { props: { class: string; children: { type: string; props: { children: string } }[] } }
    expect(dots.props.class).toBe('lookup-dots')
    expect(dots.props.children.map((d) => [d.type, d.props.children])).toEqual([
      ['span', '.'],
      ['span', '.'],
      ['span', '.'],
    ])
  })

  it('send-name-book and send-name-review: dave.eth, unknown to the address book, offered as the name; the review sends to the address the lookup gave', async () => {
    const { db } = await seeded('send-name-book')
    expect((await addressBook(db)).some((e) => e.address === DAVE)).toBe(false)
    expect(bookName('dave.eth')).toBe('dave.eth')
    const { db: db2 } = await seeded('send-name-review')
    const got = await ensAddress(db2, 'dave.eth', CHAIN)
    expect(recipientOf('dave.eth', { typed: 'dave.eth', chain: 42161, got })).toBe(DAVE)
  })
})

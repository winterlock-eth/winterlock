// An ENS name typed into Send's "To" on the screen (screens/send.tsx, screens/recipients.tsx): what
// the field takes for a name, the one place its text becomes an address (recipientOf, the address
// the lookup gave for the text as it stands, never a fresh lookup), the line under the address
// saying where it came from, and each failure's one line.

import { type Address, getAddress, keccak256, toBytes } from 'viem'
import { describe, expect, it } from 'vitest'
import type { TypedName } from '../src/lib/ens'
import { NAME_TEXTS, type NamedTo, nameFailure, nameShown } from '../src/screens/recipients'
import { looksLikeName, recipientOf } from '../src/screens/send'

const DAVE: Address = getAddress(`0x${keccak256(toBytes('send names test: dave')).slice(26)}`)
const ARB = 42161
const named = (typed: string, got: TypedName | null, chain = ARB): NamedTo => ({ typed, chain, got })
const fail = (why: Extract<TypedName, { ok: false }>['why'], name: string | null = 'dave.eth', chain?: number): Extract<TypedName, { ok: false }> => ({ ok: false, name, why, ...(chain ? { chain } : {}) })

describe('a name typed into Send’s “To”', () => {
  it('is looked up where the text has a dot between two labels and isn’t an address', () => {
    expect(['dave.eth', ' Dave.ETH ', 'jesse.base.eth', 'bad name.eth', 'brian.cb.id'].map(looksLikeName)).toEqual([true, true, true, true, true])
    expect(['', 'dave', 'dave.', '.eth', '0xabc.eth', DAVE, `ethereum:${DAVE}`].map(looksLikeName)).toEqual([false, false, false, false, false, false, false])
    expect(NAME_TEXTS.placeholder).toBe('0x… or ENS name')
  })

  it('becomes the address its lookup gave, for the text as it stands; an address stays an address; never a fresh lookup', () => {
    const ok: TypedName = { ok: true, name: 'dave.eth', address: DAVE, from: 'default', noCode: false }
    expect(recipientOf('dave.eth', named('dave.eth', ok))).toBe(DAVE)
    expect(recipientOf(' dave.eth ', named('dave.eth', ok))).toBe(DAVE)
    // an address, wherever names are taken or not
    expect(recipientOf(DAVE.toLowerCase(), named('dave.eth', ok))).toBe(DAVE)
    expect(recipientOf(DAVE)).toBe(DAVE)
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
    const base = { ok: true as const, name: 'dave.eth', address: DAVE, noCode: false }
    expect(nameShown({ ...base, from: 'network' }, 1)).toEqual({ name: 'dave.eth', from: 'network', line: 'ENS: its address for Ethereum.' })
    expect(nameShown({ ...base, from: 'network' }, ARB).line).toBe('ENS: its address for Arbitrum One.')
    expect(nameShown({ ...base, from: 'default' }, ARB).line).toBe('ENS: its address for every network.')
    expect(nameShown({ ...base, name: 'carol.cb.id', from: 'network', via: 'api.coinbase.com' }, 1).line).toBe('ENS, through api.coinbase.com: its address for Ethereum.')
    expect(nameShown({ ...base, name: 'alice.eth', from: 'ethereum' }, ARB).line).toBe('alice.eth’s Ethereum address: it has none set for Arbitrum One.')
    expect(nameShown({ ...base, from: 'default', noCode: true }, 10).warn).toBe('That address is a contract on Ethereum but has no code on OP Mainnet. Check that they can receive here.')
    expect(nameShown({ ...base, from: 'default' }, 10).warn).toBeUndefined()
  })

  it('says each failure in one short line, naming the network', () => {
    expect(nameFailure(fail('invalid', null), 'bad name.eth', ARB)).toBe('That isn’t an address or an ENS name.')
    expect(nameFailure(fail('no-name', 'nobody.eth'), 'nobody.eth', ARB)).toBe('There’s no ENS name nobody.eth.')
    expect(nameFailure(fail('no-address', 'empty.eth'), 'empty.eth', 10)).toBe('empty.eth has no address for OP Mainnet.')
    expect(nameFailure(fail('contract', 'team.eth', 1), 'team.eth', ARB)).toBe('This name points to a contract on Ethereum, which may not be the same on Arbitrum One. Ask for their Arbitrum One address.')
    expect(nameFailure(fail('contract', 'team.eth', ARB), 'team.eth', ARB)).toBe('team.eth’s Ethereum address is a contract on Arbitrum One, not an ordinary account. Ask for their Arbitrum One address.')
    expect(nameFailure(fail('offchain', 'carol.cb.id'), 'carol.cb.id', 1)).toBe('carol.cb.id is kept offchain, and offchain ENS gateways are switched off in Settings.')
    expect(nameFailure(fail('gateway', 'down.cb.id'), 'down.cb.id', 1)).toBe('down.cb.id’s gateway didn’t answer. Try again.')
    expect(nameFailure(fail('no-answer', 'busy.eth', 1), 'busy.eth', ARB)).toBe('Ethereum’s node didn’t answer. Try again.')
    expect(nameFailure(fail('no-answer', 'busy.eth', ARB), 'busy.eth', ARB)).toBe('Arbitrum One’s node didn’t answer. Try again.')
  })
})

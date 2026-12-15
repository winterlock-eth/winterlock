// Read-only replacement planning and per-owner queue limits.
import { type Address, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import type { Queues } from '../src/lib/queues'
import { choicesFrom, keysLeft, recheck, refusal, roomFor } from '../src/lib/replace'
import type { ServiceTx } from '../src/lib/service'
import { randAddress } from './helpers'

const CHAIN = 11155111

const qtx = (safe: Address, nonce: number, hash: string, confirmations: { owner: Address; signature: string }[], more: Partial<ServiceTx> = {}): ServiceTx =>
  ({ safe, nonce, safeTxHash: hash, isExecuted: false, confirmations, ...more }) as unknown as ServiceTx
describe('the keys left at a nonce', () => {
  it('counts the nonce’s two keys in the tree’s uses; null outside the tree', () => {
    const tree = { start: 5, height: 4 } // nonces 5 to 12, keys 0 to 15
    expect(keysLeft(tree, [], 5)).toBe(2)
    expect(keysLeft(tree, [{ keyIndex: 4 }], 7)).toBe(1)
    expect(keysLeft(tree, [{ keyIndex: 5 }], 7)).toBe(1)
    expect(keysLeft(tree, [{ keyIndex: 4 }, { keyIndex: 5 }], 7)).toBe(0)
    expect(keysLeft(tree, [{ keyIndex: 4 }, { keyIndex: 5 }], 8)).toBe(2)
    expect(keysLeft(tree, [{ keyIndex: 15 }], 12)).toBe(1)
    expect(keysLeft(tree, [], 4)).toBeNull()
    expect(keysLeft(tree, [], 13)).toBeNull()
  })

})

describe('the nonces offered', () => {
  const tree = { start: 5, height: 4 }

  it('the open nonces in order, then the next free one; executed and earlier ones left out', () => {
    const c = choicesFrom(6, [9, 6, 6, 4], tree, [{ keyIndex: 2 }, { keyIndex: 3 }, { keyIndex: 8 }])
    expect(c.next).toBe(10)
    expect(c.options.map((o) => [o.nonce, o.next, o.pending, o.left])).toEqual([
      [6, false, 2, 0],
      [9, false, 1, 1],
      [10, true, 0, 2],
    ])
    expect(choicesFrom(6, [], tree, []).options.map((o) => [o.nonce, o.next])).toEqual([[6, true]])
    // no tree here: no keys anywhere
    expect(choicesFrom(6, [6], null, []).options.map((o) => o.left)).toEqual([null, null])
  })

  it('refuses a used nonce, a gap, a cancel with nothing pending, a nonce outside the tree, no keys, no room', () => {
    const c = choicesFrom(6, [6, 8, 12], tree, [{ keyIndex: 2 }, { keyIndex: 3 }])
    c.options.find((o) => o.nonce === 8)!.room = 'The relayer’s queue holds 2 proposals of yours at nonce 8, its most for one signer.'
    expect(refusal(c, 5, 'replace')).toBe('Nonce 5 is used already (the Safe is at nonce 6).')
    expect(refusal(c, 7, 'replace')).toMatch(/^Nothing is pending at nonce 7, and it isn’t the next free one \(13\)/)
    expect(refusal(c, 13, 'cancel')).toBe('Nothing is pending at nonce 13: there is nothing to cancel.')
    expect(refusal(c, 13, 'replace')).toMatch(/outside this browser’s key tree/)
    expect(refusal(c, 6, 'replace')).toMatch(/used both its one-time keys for nonce 6/)
    expect(refusal(c, 8, 'replace')).toMatch(/2 proposals of yours at nonce 8/)
    // a cancel doesn't count against the proposals
    expect(refusal(c, 8, 'cancel')).toBeNull()
    expect(refusal(c, 12, 'replace')).toBeNull()
    recheck(c, 12, 2, 'replace')
    expect(() => recheck(c, 12, 1, 'replace')).toThrow(/changed since the screen showed them: 2 left now/)
  })

  it('a 1-of-1 Safe’s transaction signed again to pay the relayer (#75): at an open nonce with a key left, no room needed', () => {
    const c = choicesFrom(6, [6, 8, 12], tree, [{ keyIndex: 2 }, { keyIndex: 3 }])
    c.options.find((o) => o.nonce === 8)!.room = 'The relayer’s queue holds 2 proposals of yours at nonce 8, its most for one owner.'
    // handed to the relayer at once: its queue's room doesn't matter
    expect(refusal(c, 8, 'resign')).toBeNull()
    expect(refusal(c, 12, 'resign')).toBeNull()
    expect(refusal(c, 13, 'resign')).toBe('Nothing is pending at nonce 13: there is nothing to sign again.')
    expect(refusal(c, 6, 'resign')).toMatch(/used both its one-time keys for nonce 6/)
    expect(refusal(c, 5, 'resign')).toBe('Nonce 5 is used already (the Safe is at nonce 6).')
    expect(() => recheck(c, 12, 1, 'resign')).toThrow(/changed since the screen showed them: 2 left now/)
  })
})

describe('room in the relayer’s queue for another proposal', () => {
  const safe = randAddress()
  const me = randAddress()
  const other = randAddress()
  const LIMITS = { perNonce: 5, perOwnerPerNonce: 2, cancelsApart: true, cancelsPerOwnerPerNonce: 1 }
  const at = (proposer: Address, i: number, more: Partial<ServiceTx> = {}) =>
    qtx(safe, 4, toHex(new Uint8Array(32).fill(i)), [], { proposer, to: randAddress(), value: '1', data: null, operation: 0, ...more } as Partial<ServiceTx>)
  function queues(there: ServiceTx[]): Queues {
    return {
      chainId: CHAIN,
      relayerUrl: 'https://relayer.example',
      relayer: { read: { atNonce: async () => there } as any, write: null as any },
      limits: LIMITS,
      service: null,
    }
  }

  it('the signer’s two proposals fill its share, whichever browser made them; a cancel of theirs doesn’t count', async () => {
    expect(await roomFor(queues([at(me, 1)]), safe, 4, me)).toBeNull()
    expect(await roomFor(queues([at(me, 1), at(me, 2)]), safe, 4, me)).toMatch(/2 proposals of yours at nonce 4/)
    expect(await roomFor(queues([at(me, 1), at(me, 2)]), safe, 4, other)).toBeNull()
    expect(await roomFor(queues([at(me, 1), at(me, 2, { to: safe, value: '0' })]), safe, 4, me)).toBeNull()
  })

  it('a relayer that keeps no queue: no room', async () => {
    expect(await roomFor({ ...queues([]), relayer: null }, safe, 4, me)).toMatch(/keeps no queue/)
  })
})

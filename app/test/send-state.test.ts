// Send off where this browser can't sign for an account (#192; lib/send-state.ts): Home's decision
// and its reason, from its read of the Safe, and the decision kept for the session per signer, chain
// and Safe, for a token's page.

import { getAddress } from 'viem'
import { describe, expect, it } from 'vitest'
import type { AdminSafeView } from '../src/lib/admin-flows'
import type { AdminDeviceRecord, TreeRecord } from '../src/lib/db'
import { SEND_OFF, keptSend, noteSend, whyNoSend } from '../src/lib/send-state'

const SAFE = getAddress('0x5afe00000000000000000000000000000000cafe')
const OTHER = getAddress('0x5afe00000000000000000000000000000000beef')
const DEV = { owner: '0x00000000000000000000000000000000000000a1', publicKey: '0x01' } as unknown as AdminDeviceRecord
const TREE = { id: 't', start: 0, height: 4 } as unknown as TreeRecord

function read(p: Partial<AdminSafeView>): AdminSafeView {
  return { state: { nonce: 3, threshold: 1, owners: [], version: '1.4.1' }, isOwner: true, problem: null, tree: TREE, left: 5, capacity: 8, balance: 0n, ...p } as AdminSafeView
}

describe('why Send is off, as Home says it', () => {
  it('on with one-time keys left; off with the title of the panel Home shows', () => {
    expect(whyNoSend(read({}))).toBeNull()
    expect(whyNoSend(read({ left: 0 }))).toBe('Payment keys exhausted')
    expect(whyNoSend(read({ tree: null, left: 0, capacity: 0 }))).toBe('No one-time keys here yet')
    expect(whyNoSend(read({ isOwner: false, tree: null, left: 0 }))).toBe('Ask your team to add you')
    expect(whyNoSend(read({ problem: 'Slot 2 of your Winterlock signer no longer holds this browser’s key on Sepolia.', tree: null, left: 0 }))).toBe('Signing unavailable here')
    expect(SEND_OFF).toEqual({ notSigner: 'Ask your team to add you', unavailable: 'Signing unavailable here', noKeys: 'No one-time keys here yet', exhausted: 'Payment keys exhausted' })
  })

  it('a wallet still to be created: on, unless its chain has a problem, which is the reason', () => {
    const toCreate = { toCreate: true, tree: null, left: 0, capacity: 0 }
    expect(whyNoSend(read(toCreate))).toBeNull()
    const problem = 'Safe’s v1.4.1 proxy factory isn’t on Sepolia: your Winterlock Wallet can’t be created there.'
    expect(whyNoSend(read({ ...toCreate, problem }))).toBe(problem)
  })

  it('on exactly where Home turned Send on before: keys left, or a wallet to create without a problem', () => {
    const home = (v: AdminSafeView) => (!!v.tree && v.left > 0) || (!!v.toCreate && !v.problem)
    for (const tree of [TREE, null])
      for (const left of [0, 1])
        for (const toCreate of [false, true])
          for (const isOwner of [false, true])
            for (const problem of [null, 'a problem']) {
              const v = read({ tree, left, toCreate, isOwner, problem })
              expect(whyNoSend(v) === null, JSON.stringify({ tree: !!tree, left, toCreate, isOwner, problem })).toBe(home(v))
            }
  })
})

describe('kept for the session', () => {
  it('per signer, chain and Safe; nothing kept elsewhere', () => {
    expect(keptSend(DEV, 1, SAFE)).toBeUndefined()
    expect(noteSend(DEV, 1, SAFE, read({ left: 0 }))).toBe('Payment keys exhausted')
    expect(keptSend(DEV, 1, SAFE)).toBe('Payment keys exhausted')
    // the address as written doesn't matter
    expect(keptSend(DEV, 1, SAFE.toLowerCase() as typeof SAFE)).toBe('Payment keys exhausted')
    expect(keptSend(DEV, 11155111, SAFE)).toBeUndefined()
    expect(keptSend(DEV, 1, OTHER)).toBeUndefined()
    expect(keptSend({ ...DEV, publicKey: '0x02' }, 1, SAFE)).toBeUndefined()
    // Home's next read replaces it
    expect(noteSend(DEV, 1, SAFE, read({}))).toBeNull()
    expect(keptSend(DEV, 1, SAFE)).toBeNull()
  })
})

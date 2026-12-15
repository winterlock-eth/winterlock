import { describe, expect, it } from 'vitest'
import { hasVerifiedQuorum } from '../src/lib/signing-quorum'
import { toHex } from 'viem'

function snapshot(threshold: number, ...kinds: string[]) {
  return {
    threshold, modules: 0, verdict: { kind: 'protected' },
    signers: kinds.map((kind, i) => ({
      address: toHex(i + 10, { size: 20 }), kind,
      quantumSafe: kind === 'unknown' ? null : kind !== 'key',
    })),
  }
}

describe('Safe picture badge', () => {
  it('requires a verified quorum and prevents a separate ordinary quorum', () => {
    expect(hasVerifiedQuorum(snapshot(1, 'hash-based'))).toBe(true)
    expect(hasVerifiedQuorum(snapshot(2, 'hash-based', 'lattice', 'key'))).toBe(true)
    expect(hasVerifiedQuorum(snapshot(3, 'hash-based', 'lattice', 'key'))).toBe(false)
    expect(hasVerifiedQuorum(snapshot(2, 'hash-based', 'lattice', 'unknown', 'key'))).toBe(false)
    expect(hasVerifiedQuorum(snapshot(1, 'hash-based', 'key'))).toBe(false)
  })
  it('requires direct verification, valid thresholds, distinct owners and an intact Safe check', () => {
    for (const kind of ['safe', 'contract', 'passkey', 'unknown', 'key']) expect(hasVerifiedQuorum(snapshot(1, kind))).toBe(false)
    for (const t of [0, -1, 0.5, 2, NaN]) expect(hasVerifiedQuorum(snapshot(t, 'hash-based'))).toBe(false)
    const s = snapshot(2, 'hash-based', 'hash-based')
    expect(hasVerifiedQuorum({ ...s, modules: 1 })).toBe(false)
    expect(hasVerifiedQuorum({ ...s, verdict: { kind: 'cannot-tell' } })).toBe(false)
    expect(hasVerifiedQuorum({ ...s, signers: [s.signers[0], s.signers[0]] })).toBe(false)
    s.signers[0].quantumSafe = null
    expect(hasVerifiedQuorum(s)).toBe(false)
  })
})

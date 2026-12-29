import { describe, expect, it } from 'vitest'
import { derivation, DIRECT, EVM, managerDerivation, SAFE, treeDerivation } from '../src/lib/derivation'

describe('derivation compatibility', () => {
  it('preserves direct and EVM identities and rejects unknown paths', () => {
    expect(derivation(undefined)).toBe(DIRECT)
    expect(derivation(DIRECT)).toBe(DIRECT)
    expect(derivation(EVM)).toBe(EVM)
    expect(() => derivation('future')).toThrow(/Unknown/)
    // the first key's path is a manager's alone: a device key or a tree is never made on it
    expect(() => derivation(SAFE)).toThrow(/Unknown/)
    expect([undefined, DIRECT, EVM, SAFE].map(managerDerivation)).toEqual([DIRECT, DIRECT, EVM, SAFE])
    expect(() => managerDerivation('future')).toThrow(/Unknown/)
  })

  it('rejects a tree derived from a different device identity', () => {
    expect(treeDerivation({}, {})).toBe(DIRECT)
    expect(treeDerivation({ deviceDerivation: EVM }, { derivation: EVM })).toBe(EVM)
    expect(() => treeDerivation({ deviceDerivation: EVM }, {})).toThrow(/different derivations/)
  })
})

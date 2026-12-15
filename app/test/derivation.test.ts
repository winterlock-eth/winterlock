import { describe, expect, it } from 'vitest'
import { derivation, DIRECT, EVM, treeDerivation } from '../src/lib/derivation'

describe('derivation compatibility', () => {
  it('preserves direct and EVM identities and rejects unknown paths', () => {
    expect(derivation(undefined)).toBe(DIRECT)
    expect(derivation(DIRECT)).toBe(DIRECT)
    expect(derivation(EVM)).toBe(EVM)
    expect(() => derivation('future')).toThrow(/Unknown/)
  })

  it('rejects a tree derived from a different device identity', () => {
    expect(treeDerivation({}, {})).toBe(DIRECT)
    expect(treeDerivation({ deviceDerivation: EVM }, { derivation: EVM })).toBe(EVM)
    expect(() => treeDerivation({ deviceDerivation: EVM }, {})).toThrow(/different derivations/)
  })
})

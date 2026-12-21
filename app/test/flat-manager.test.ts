import { type Hex, hexToBytes, toHex, zeroHash } from 'viem'
import { expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import vectors from '../../core/tests/vectors/erc8499_versions.json'
import { flatManagerOps } from '../src/core/ops'
import { DIRECT, EVM } from '../src/lib/derivation'
import { flatMember, flatWallet } from '../src/lib/flat-address'
import { PROXY_CREATION_CODE, soloSafe } from '../src/lib/solo'
import { wasm } from './flat-helpers'

const noop = () => {}

it('derives both recorded manager identities and exposes only flat management operations', () => {
  const ops = flatManagerOps(wasm)
  expect(Object.keys(ops).sort()).toEqual(['flatManagerWords', 'flatSignConfigure', 'flatSignGrant', 'flatSignRetire', 'forget', 'openFlatManager'])
  const seed = new Uint8Array(16)
  const members = new Set<string>()
  for (const [derivation, vector] of [[DIRECT, vectors.direct], [EVM, vectors.subroot]] as const) {
    const expected = hexToBytes(vector.winterlock.key as Hex)
    const actual = ops.openFlatManager({ seed, derivation, expected }, noop) as Uint8Array
    expect(toHex(actual)).toBe(vector.winterlock.key)
    const member = flatMember(toHex(actual)).owner
    expect(member.toLowerCase()).toBe(vector.winterlock.owner)
    members.add(member)
    ops.forget({}, noop)
    expect(() => ops.flatSignGrant({ op: 1 }, noop)).toThrow('Open the flat manager')
  }
  expect(members.size).toBe(2)
})

it('clears the previous manager even on a failed reopen and rejects unknown paths', () => {
  const ops = flatManagerOps(wasm)
  const seed = new Uint8Array(16)
  // Sealed records that predate the derivation field use the direct path.
  expect(toHex(ops.openFlatManager({ seed }, noop) as Uint8Array)).toBe(vectors.direct.winterlock.key)
  expect(() => ops.openFlatManager({ seed, derivation: EVM, expected: hexToBytes(zeroHash) }, noop)).toThrow('does not match')
  expect(() => ops.flatSignRetire({ op: 3 }, noop)).toThrow('Open the flat manager')
  expect(() => ops.openFlatManager({ seed, derivation: 'unknown' }, noop)).toThrow('Unknown Winterlock key derivation')
})

it.each([['direct', DIRECT], ['subroot', EVM]] as const)('opens the vectors’ managers of 24 and 12 words on the %s path, and shows the words of each seed', (path, derivation) => {
  const ops = flatManagerOps(wasm)
  const lengths = new Set<number>()
  for (const { entropy, key } of vectors[path].winterlock.managers) {
    const seed = hexToBytes(entropy as Hex)
    lengths.add(seed.length)
    expect(toHex(ops.openFlatManager({ seed, derivation, expected: hexToBytes(key as Hex) }, noop) as Uint8Array)).toBe(key)
    const words = ops.flatManagerWords({ seed }, noop) as string[]
    expect(words).toHaveLength(seed.length === 32 ? 24 : 12)
    expect(toHex((seed.length === 32 ? wasm.phrase_to_seed : wasm.phrase_12_to_seed)(words.join(' ')))).toBe(entropy)
  }
  expect([...lengths].sort()).toEqual([16, 32])
})

it('refuses a seed of any other length, and clears the manager open before', () => {
  const ops = flatManagerOps(wasm)
  for (const n of [0, 15, 17, 20, 24, 28, 31, 33, 64]) {
    ops.openFlatManager({ seed: new Uint8Array(32), derivation: EVM }, noop)
    expect(() => ops.openFlatManager({ seed: new Uint8Array(n), derivation: EVM }, noop)).toThrow(`expected 32 bytes (24 words) or 16 bytes (12 words), got ${n}`)
    expect(() => ops.flatSignGrant({ op: 1 }, noop)).toThrow('Open the flat manager')
    expect(() => ops.flatManagerWords({ seed: new Uint8Array(n) }, noop)).toThrow('expected 32 bytes')
  }
})

it('binds Safe prediction to the exact proxy build without changing the member address', () => {
  const { material, address } = manifest.member.example
  const release = flatWallet(material as Hex, PROXY_CREATION_CODE)
  const local = flatWallet(material as Hex, '0x1234')
  expect(release.owner).toBe(address)
  expect(release.safe).toBe(soloSafe(release.owner))
  expect(release.creation.owners).toEqual([release.owner])
  expect(local.owner).toBe(release.owner)
  expect(local.safe).not.toBe(release.safe)
  expect(() => flatWallet(material as Hex, '0x')).toThrow('proxy creation code')
  expect(() => flatMember(('0X' + zeroHash.slice(2)) as Hex)).toThrow('manager key')
})

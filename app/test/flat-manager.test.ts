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

it('derives each recorded manager identity and exposes only flat management operations', () => {
  const ops = flatManagerOps(wasm)
  expect(Object.keys(ops).sort()).toEqual(['flatManagerPossession', 'flatSignConfigure', 'flatSignGrant', 'flatSignRetire', 'flatWordsPossession', 'forget', 'managerSeed', 'managerWords', 'openFlatManager', 'openFlatWords'])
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
  for (const n of [0, 15, 17, 20, 24, 28, 31, 33, 64])
    expect(() => ops.openFlatManager({ seed: new Uint8Array(n), derivation: EVM }, noop), String(n)).toThrow('expected 16 or 32 bytes')
})

it('derives the public vectors’ manager keys of 12 and of 24 words, by the seed’s length', () => {
  const ops = flatManagerOps(wasm)
  for (const [path, derivation] of [['direct', DIRECT], ['subroot', EVM]] as const) {
    const cases = vectors[path].winterlock.managers
    expect(new Set(cases.map(c => c.entropy.length))).toEqual(new Set([34, 66]))
    for (const c of cases)
      expect(toHex(ops.openFlatManager({ seed: hexToBytes(c.entropy as Hex), derivation }, noop) as Uint8Array)).toBe(c.key)
  }
})

it('writes a seed as BIP-39’s words and reads them back, and refuses others without repeating a word', () => {
  const ops = flatManagerOps(wasm)
  const words = (seed: Hex) => (ops.managerWords({ seed: hexToBytes(seed) }, noop) as string[]).join(' ')
  const seed = (text: string) => toHex(ops.managerSeed({ text }, noop) as Uint8Array)
  // BIP-39's own vectors (trezor/python-mnemonic, vectors.json)
  const bip39: [Hex, string][] = [
    ['0x00000000000000000000000000000000', 'abandon '.repeat(11) + 'about'],
    ['0x9e885d952ad362caeb4efe34a8e91bd2', 'ozone drill grab fiber curtain grace pudding thank cruise elder eight picnic'],
    [`0x${'00'.repeat(32)}`, 'abandon '.repeat(23) + 'art'],
    [`0x${'7f'.repeat(32)}`, 'legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth useful legal winner thank year wave sausage worth title'],
  ]
  for (const [entropy, text] of bip39) {
    expect(words(entropy)).toBe(text)
    expect(seed(`  ${text.toUpperCase().replaceAll(' ', '\n ')} `)).toBe(entropy)
  }
  const refusal = (text: string) => { try { seed(text) } catch (e) { return (e as Error).message } }
  expect(refusal('')).toBe('count:0')
  expect(refusal('ozone '.repeat(18))).toBe('count:18')
  expect(refusal('ozone '.repeat(12))).toBe('checksum')
  expect(refusal('ozone '.repeat(24))).toBe('checksum')
  expect(refusal('ozone drill secretword' + ' grab'.repeat(9))).toBe('word:3')
  expect(refusal('ozone '.repeat(23) + 'secretword')).toBe('word:24')
  // a seed in hex isn't words
  expect(refusal('7f'.repeat(32))).toBe('count:1')
  expect(() => words('0x00')).toThrow('expected 16 or 32 bytes')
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

// The play page's core: the operations of src/core/ops.ts that the screens call while they read,
// answered in TypeScript with fixed values, so the page needs no WebAssembly.
// The catalog and the sample data (world.ts) use the
// same functions, so the owner's address, its storage words and the SafeTx hashes agree.
//
// Storage words are read as test/chain-stand-in.ts's ownerWords writes them. Anything that signs
// or builds a key tree isn't here: such an operation fails with a message naming this file.
//
// The member session's 12 words give an admin key per key version (lib/derivation.ts) without
// building one: the sample words (WORDS) under the EVM path give the sample owner's admin key
// (world.ts, FIRST_ADMIN), so making the words or entering them finds the sample signer and its
// wallet; under the legacy direct path, and any other 12 words under either, a key that is a
// hash of the words' seed and the path, whose signer has nothing on the chain. No real key.

import { type Address, type Hex, bytesToHex, concat, getAddress, getContractAddress, hashTypedData, hexToBytes, keccak256, padHex, toBytes } from 'viem'
import { type Derivation, DIRECT, EVM, derivation } from '../lib/derivation'
import type { Core } from '../lib/keylog'

type Op = (args: any, progress: (done: number, total: number) => void) => unknown

/** The 12 words the play page's member session makes. */
export const WORDS = ['winter', 'frost', 'ridge', 'cabin', 'harbor', 'valley', 'orbit', 'snow', 'north', 'timber', 'canyon', 'river']

// The legacy play fixture uses the pairing verifier. Its proxy is an
// unclassified contract to the exposure check.
export const OWNER_CODE: Address = '0xE84aFA7209adE375D34b3BC64c03158Cf3e71eA8'
export const VERIFIER_F: Address = '0x065259C4799A415065184B1e4d622517859A2adf'

/** Who deploys every owner, and the salt of each (core/src/admin.rs, DEPLOYER and OWNER_SALT). */
const DEPLOYER: Address = '0x4e59b44847b379578588920cA78FbF26c0B4956C'
const OWNER_SALT: Hex = '0xe318ddfecec1af0d9ef6fde54b90fa01fcef2b7aa008155d58545e9d5c82e1aa'

/** The owner an admin key gives, as the real core computes it (core/src/admin.rs, owner_address):
 * CREATE2 by DEPLOYER with OWNER_SALT over the owner's creation code, which stores the key in
 * words 0 and 1 and returns the ERC-1167 proxy to AdminOwner's code. The admin WebAssembly's check
 * of a setup payload (lib/admin.ts, readAdminKey) computes the same. */
export function ownerOf(verifier: Hex, key: Hex): Address {
  const bytecode = concat([
    '0x7f',
    verifier,
    padHex('0x', { size: 12 }),
    '0x6000557f',
    key,
    '0x600155602d8060536000396000f3',
    '0x363d3d373d3d3d363d73',
    OWNER_CODE,
    '0x5af43d82803e903d91602b57fd5bf3',
  ])
  return getContractAddress({ opcode: 'CREATE2', from: DEPLOYER, salt: OWNER_SALT, bytecode })
}

/** The seed of the sample words (WORDS), as the member session keeps it (adminSeed). */
const SAMPLE_SEED = new Uint8Array(16).fill(7)

const same = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i])

/** The admin key a 12 words' seed gives under `path`: the sample words under the EVM path give
 * world.ts's FIRST_ADMIN, whose key is the hash of "winterlock play: admin key". */
function adminKeyOf(seed: Uint8Array, path: Derivation): Hex {
  if (path === EVM && same(seed, SAMPLE_SEED)) return keccak256(toBytes('winterlock play: admin key'))
  return keccak256(concat([toBytes('winterlock play: admin key of '), seed, toBytes(path)]))
}

/** The setup payload of an admin key (core/src/admin.rs, AdminKeyInfo::to_cbor): a map of the
 * version (1), the verifier, the key and the owner it gives. */
function adminKeyInfo(key: Hex): Uint8Array {
  return hexToBytes(concat(['0xa4', '0x0101', '0x0254', VERIFIER_F, '0x035820', key, '0x0454', ownerOf(VERIFIER_F, key)]))
}

/** The words of a phrase as typed: split at spaces, commas and semicolons, numbering ("1", "2.",
 * "3)", "4:") left out, as the real core reads them (core/src/phrase.rs, tokens). */
const tokens = (text: string) =>
  text
    .toLowerCase()
    .split(/[\s,;]+/)
    .filter((t) => t && !/^\d+[.):]?$/.test(t))

const isZero = (b: Uint8Array) => b.every((x) => x === 0)
const num = (b: Uint8Array) => b.reduce((n, x) => n * 256 + x, 0)

const SAFE_TX = {
  SafeTx: [
    { name: 'to', type: 'address' },
    { name: 'value', type: 'uint256' },
    { name: 'data', type: 'bytes' },
    { name: 'operation', type: 'uint8' },
    { name: 'safeTxGas', type: 'uint256' },
    { name: 'baseGas', type: 'uint256' },
    { name: 'gasPrice', type: 'uint256' },
    { name: 'gasToken', type: 'address' },
    { name: 'refundReceiver', type: 'address' },
    { name: 'nonce', type: 'uint256' },
  ],
} as const

/** A SafeTx as lib/safe.ts's encodeForCore lays it out, hashed as Safe does (EIP-712). */
function safeTxHash(chain: number, safe: Uint8Array, tx: Uint8Array): Uint8Array {
  const big = (at: number) => BigInt(bytesToHex(tx.slice(at, at + 32)))
  const addr = (at: number) => getAddress(bytesToHex(tx.slice(at, at + 20)))
  const message = {
    to: addr(0),
    value: big(20),
    data: bytesToHex(tx.slice(221)),
    operation: tx[52],
    safeTxGas: big(53),
    baseGas: big(85),
    gasPrice: big(117),
    gasToken: addr(149),
    refundReceiver: addr(169),
    nonce: big(189),
  }
  return hexToBytes(hashTypedData({ domain: { chainId: chain, verifyingContract: getAddress(bytesToHex(safe)) }, types: SAFE_TX, primaryType: 'SafeTx', message }))
}

const device: Record<string, Op> = {
  forgetKeys: () => true,
  newDeviceKey({ seed }: { seed: Uint8Array }, progress) {
    progress(1, 1)
    return { publicKey: toBytes(keccak256(seed)), keptLeaves: new Uint8Array(32) }
  },
  safeTxHash: (a: { chain: number; safe: Uint8Array; tx: Uint8Array }) => safeTxHash(a.chain, a.safe, a.tx),
  adminOwnerAddress: (a: { verifier: Uint8Array; key: Uint8Array }) => hexToBytes(ownerOf(bytesToHex(a.verifier), bytesToHex(a.key))),
  adminContracts: () => ({ code: hexToBytes(OWNER_CODE), verifierF: hexToBytes(VERIFIER_F) }),
  // the five words the admin device shows beside a pairing's request: fixed here
  adminCheckCode: () => 'winter frost ridge cabin harbor',
  // word 0: the admin key's verifier, then the counter in the low 3 bytes; word 1: the key
  adminState: (a: { word0: Uint8Array; word1: Uint8Array }) =>
    isZero(a.word0) && isZero(a.word1) ? null : { verifier: a.word0.slice(0, 20), key: a.word1.slice(), counter: num(a.word0.slice(29)) },
  adminSlotState: (a: { word: Uint8Array; keyWord: Uint8Array }) =>
    isZero(a.word) && isZero(a.keyWord) ? null : { verifier: a.word.slice(0, 20), key: a.keyWord.slice(), setting: num(a.word.slice(29)) },
  // a tree's word: its root's first 24 bytes, the setting (3), the first nonce (4), the height (1)
  adminTreeWord: (a: { word: Uint8Array }) =>
    isZero(a.word) ? null : { root: a.word.slice(0, 24), setting: num(a.word.slice(24, 27)), start: num(a.word.slice(27, 31)), height: a.word[31] },
  adminTreeStorageKey: (a: { safe: Uint8Array; slot: number }) => hexToBytes(concat(['0x80', padHex('0x', { size: 10 }), bytesToHex(a.safe), padHex(`0x${a.slot.toString(16)}`, { size: 1 })])),
}

/** A member session (src/core/ops.ts, memberOps): the 12 words made (always WORDS) or entered, or
 * a kept seed, and the key version they are read under; the admin key's setup payload, under that
 * version or both. Signing (adminSign) isn't here. */
function member(): Record<string, Op> {
  let words: string[] | null = null
  let seed: Uint8Array | null = null
  let path: Derivation = DIRECT
  const held = () => {
    if (!seed) throw new Error('no 12-word phrase in this session')
    return seed
  }
  return {
    newAdminPhrase(a: { derivation?: Derivation } = {}) {
      path = derivation(a.derivation)
      seed = SAMPLE_SEED.slice()
      return (words = [...WORDS])
    },
    checkWord: (a: { position: number; answer: string }) => !!words && words[a.position - 1] === a.answer.trim().toLowerCase(),
    fromAdminPhrase(a: { text: string; derivation?: Derivation }) {
      path = derivation(a.derivation)
      words = null
      const typed = tokens(a.text).join(' ')
      const count = typed ? typed.split(' ').length : 0
      if (count !== 12) throw new Error(`this phrase has 12 words; this has ${count}`)
      seed = typed === WORDS.join(' ') ? SAMPLE_SEED.slice() : hexToBytes(keccak256(toBytes(typed))).slice(0, 16)
      return true
    },
    fromAdminSeed(a: { seed: Uint8Array; derivation?: Derivation }) {
      path = derivation(a.derivation)
      words = null
      if (a.seed.length !== 16) throw new Error('an admin seed is 16 bytes')
      seed = a.seed.slice()
      return true
    },
    adminInfo: () => adminKeyInfo(adminKeyOf(held(), path)),
    adminCandidates() {
      const both: Derivation[] = [path, path === DIRECT ? EVM : DIRECT]
      return both.map((d) => ({ derivation: d, info: adminKeyInfo(adminKeyOf(held(), d)) }))
    },
    adminSeed: () => held().slice(),
    forget: () => {
      words = null
      seed = null
      return true
    },
  }
}

/** The operations of one worker of `kind`; an operation not here throws. */
export function standInOps(kind: 'device' | 'member'): Record<string, Op> {
  const ops = kind === 'member' ? member() : device
  return new Proxy(ops, {
    get: (o, op: string) =>
      o[op] ??
      (() => {
        throw new Error(`${op}: the play page’s stand-in core doesn’t do this (src/play/core.ts)`)
      }),
  })
}

/** The device operations, called directly (the sample data's chain uses them). */
export function standInCore(): Core {
  const ops = standInOps('device')
  return { call: async (op, args, progress) => ops[op](args, progress ?? (() => {})) as any }
}

/** The design catalog's simulated session has no signing key or worker. */
export function memberSession() {
  const ops = standInOps('member')
  return {
    call: async <T>(op: string, args?: unknown, progress?: (done: number, total: number) => void) =>
      ops[op](args, progress ?? (() => {})) as T,
    end() {},
  }
}
export type MemberSession = ReturnType<typeof memberSession>

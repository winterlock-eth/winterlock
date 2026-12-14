// The owner may not exist when the sponsor needs the two proofs. Reproduce
// FlatOwner._begin, _advance and _install (formal/flat-owner/wire.mjs).
import { type Address, type Hex, concatHex, keccak256, padHex, stringToHex, toHex, zeroAddress, zeroHash } from 'viem'

export const EMPTY_HEAD = { digest: zeroHash as Hex, epoch: 0n, writes: 0n }

interface Key {
  profile: Hex
  material: Hex
  scope: Address
  start: bigint
  height: number
  rights: number
}

// All types used here are single, static ABI words.
const hash = (...words: (Hex | bigint | number)[]) =>
  keccak256(concatHex(words.map(x => padHex(typeof x === 'string' ? x : toHex(x), { size: 32 }))))
const tag = (text: string) => keccak256(stringToHex(text))
const fact = (role: number, profile: Hex) => hash(tag('Winterlock.fact.v1'), role, profile)

function install(domain: Hex, row: bigint, head: typeof EMPTY_HEAD, key: Key, parent: Hex, authority: Hex, acceptance: Hex) {
  const digest = hash(tag('Winterlock.write.v1'), head.digest, head.epoch, head.writes, row,
    key.profile, key.material, key.scope, key.start, key.height, key.rights)
  const context = hash(domain, row, digest, head.epoch, head.writes + 1n)
  return hash(tag('Winterlock.registration.v1'), parent, context, authority, acceptance)
}

export function flatBootstrap(chain: number, owner: Address, profile: Hex, manager: Hex) {
  const plan = hash(1, 0, profile, manager)
  const domain = hash(tag('Winterlock.flat.v1'), chain, owner, plan)
  const key = { profile, material: manager, scope: zeroAddress, start: 0n, height: 0, rights: 3 }
  const stamp = install(domain, 0n, EMPTY_HEAD, key, zeroHash, fact(0, profile), zeroHash)
  const grantStamp = (row: bigint, head: typeof EMPTY_HEAD, next: Key) =>
    install(domain, row, head, next, stamp, fact(1, profile), next.height ? zeroHash : fact(2, next.profile))
  return { plan, stamp, grantStamp }
}

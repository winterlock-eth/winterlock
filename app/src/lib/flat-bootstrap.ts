// The owner may not exist when the sponsor needs the two proofs. Reproduce
// FlatOwner._begin, _advance and _install (formal/flat-owner/wire.mjs).
import { type Address, type Hex, concatHex, keccak256, padHex, stringToHex, toHex, zeroAddress, zeroHash } from 'viem'

export const EMPTY_HEAD = { digest: zeroHash as Hex, epoch: 0n, writes: 0n }
// This rehearsal follows a single reset from the member's initial plan.
export const INITIAL_ERA = 1n
export const RECOVERY_ERA = INITIAL_ERA + 1n

/** A key as its row holds it. */
export interface Key {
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

export function writeDigest(row: bigint, head: typeof EMPTY_HEAD, key: Key) {
  return hash(tag('Winterlock.write.v1'), head.digest, head.epoch, head.writes, row,
    key.profile, key.material, key.scope, key.start, key.height, key.rights)
}

function install(domain: Hex, row: bigint, head: typeof EMPTY_HEAD, key: Key, parent: Hex, authority: Hex, acceptance: Hex) {
  const context = hash(domain, row, writeDigest(row, head, key), head.epoch, head.writes + 1n)
  return hash(tag('Winterlock.registration.v1'), parent, context, authority, acceptance)
}

function root(chain: number, owner: Address, plan: Hex, profile: Hex, material: Hex,
  head: typeof EMPTY_HEAD, prior: Hex, authority: Hex, acceptance: Hex) {
  const domain = hash(tag('Winterlock.flat.v1'), chain, owner, plan)
  const key = { profile, material, scope: zeroAddress, start: 0n, height: 0, rights: 3 }
  const stamp = install(domain, 0n, head, key, prior, authority, acceptance)
  return { plan, stamp, grantStamp: grantStamps(chain, owner, plan, stamp, profile), head: headAfter(0n, head, key), key }
}

/** The registration that a grant by the manager's key gives a key, whose own registration is `stamp`
 * and whose type is `profile`: of any row, the manager's own included. */
export function grantStamps(chain: number, owner: Address, plan: Hex, stamp: Hex, profile: Hex) {
  const domain = hash(tag('Winterlock.flat.v1'), chain, owner, plan)
  return (row: bigint, head: typeof EMPTY_HEAD, next: Key) =>
    install(domain, row, head, next, stamp, fact(1, profile), next.height ? zeroHash : fact(2, next.profile))
}

/** What clears a row. */
export const NO_KEY: Key = { profile: zeroHash, material: zeroHash, scope: zeroAddress, start: 0n, height: 0, rights: 0 }

/** The group's head after `key` is written at `row`. */
export const headAfter = (row: bigint, head: typeof EMPTY_HEAD, key: Key): typeof EMPTY_HEAD =>
  ({ ...head, digest: writeDigest(row, head, key), writes: head.writes + 1n })

export function flatBootstrap(chain: number, owner: Address, profile: Hex, manager: Hex) {
  return root(chain, owner, hash(INITIAL_ERA, 0, profile, manager), profile, manager, EMPTY_HEAD, zeroHash, fact(0, profile), zeroHash)
}

// A self-edit changes the registration and head, preserving the era and plan.
export function flatRotation(chain: number, owner: Address, profile: Hex, manager: Hex, nextProfile: Hex, rotated: Hex) {
  const first = flatBootstrap(chain, owner, profile, manager)
  return root(chain, owner, first.plan, nextProfile, rotated, first.head, first.stamp, fact(1, profile), fact(2, nextProfile))
}

// Single recovery in the local fixture. Guardian and successor use the same profile.
export function flatRecovery(chain: number, owner: Address, profile: Hex, successor: Hex, guardianStamp: Hex) {
  return root(chain, owner, hash(RECOVERY_ERA, 0, profile, successor), profile, successor, EMPTY_HEAD, guardianStamp, fact(3, profile), fact(4, profile))
}

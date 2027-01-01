// The experimental leanSPHINCS:160-v1 profile of a flat member (contracts/flat-leansphincs-160.json):
// Ethereum's standalone verifier for the 20-byte set, behind this project's adapter. A member has it
// built in and allows it from its creation; flat-owner.json doesn't list its two contracts.
// Both contracts are tested, not proved, and upstream may change. Nothing here signs or sends.
import { type Hex, getAddress } from 'viem'
import listing from '../../../contracts/flat-leansphincs-160.json'
import type { Pin } from './flat-networks'

const { profile, contracts } = listing

/** A key's public key. Its keccak256 is the key's material, which a member stores. */
export const LEAN160_PUBLIC_KEY_BYTES = 40
/** A proof of this profile: the public key, then the 6,772-byte signature. */
export const LEAN160_PROOF_BYTES = LEAN160_PUBLIC_KEY_BYTES + 6_772

/** The profile's id: what a key's `profile` names and what `configure` enables. */
export const LEAN160_ID = profile.id as Hex

/** The profile as `configure` takes it (flat-d6.ts, D6_ABI's Profile), after a reset alone. */
export const LEAN160_PROFILE = {
  adapter: getAddress(profile.adapter),
  runtime: profile.runtime as Hex,
  dependency: getAddress(profile.dependency),
  dependencyRuntime: profile.dependencyRuntime as Hex,
  parameters: profile.parameters as Hex,
  oneTime: profile.oneTime,
} as const

/** The code the profile needs on a network: the verifier and the adapter. A wallet needs them for the
 * key of its words (flat-owner.ts, WORDS_ROW), whatever the type of its payment keys. */
export const LEAN160_PINS: readonly Pin[] = Object.entries(contracts).map(([name, c]) => (
  { name, address: getAddress(c.address), codeHash: c.runtimeKeccak256 as Hex }
))

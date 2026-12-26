// The experimental leanSPHINCS:160-v1 profile of a flat member (contracts/flat-leansphincs-160.json):
// Ethereum's standalone verifier for the 20-byte set, behind this project's adapter. It is a stored
// profile, which a manager admits with `configure`, and not one of flat-owner.json's built-in ones.
// Both contracts are tested, not proved, and upstream may change. Nothing here signs or sends.
import { type Hex, getAddress } from 'viem'
import listing from '../../../contracts/flat-leansphincs-160.json'
import { type Pin, TESTNET_PINS } from './flat-networks'

const { profile, contracts } = listing

/** A key's public key. Its keccak256 is the key's material, which a member stores. */
export const LEAN160_PUBLIC_KEY_BYTES = 40
/** A proof of this profile: the public key, then the 6,772-byte signature. */
export const LEAN160_PROOF_BYTES = LEAN160_PUBLIC_KEY_BYTES + 6_772

/** The profile's id: what a key's `profile` names and what `configure` enables. */
export const LEAN160_ID = profile.id as Hex

/** The profile as `configure` takes it (flat-d6.ts, D6_ABI's Profile). */
export const LEAN160_PROFILE = {
  adapter: getAddress(profile.adapter),
  runtime: profile.runtime as Hex,
  dependency: getAddress(profile.dependency),
  dependencyRuntime: profile.dependencyRuntime as Hex,
  parameters: profile.parameters as Hex,
  oneTime: profile.oneTime,
} as const

/** The code the profile needs on a network: the verifier and the adapter. They are not among
 * TESTNET_PINS: a wallet whose keys are all of the built-in profiles works where these are missing. */
export const LEAN160_PINS: readonly Pin[] = Object.entries(contracts).map(([name, c]) => (
  { name, address: getAddress(c.address), codeHash: c.runtimeKeccak256 as Hex }
))

/** What a test network must have for a wallet with a key of this profile: every pin of the built-in
 * wallet and the profile's two, for one call (flat-networks.ts, checkTestnetCode). */
export const TESTNET_PINS_160: readonly Pin[] = [...TESTNET_PINS, ...LEAN160_PINS]

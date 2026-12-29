// Treat a derivation as part of the key identity. These IDs pin immutable ERCs
// snapshots. Only records predating this field default to the direct path.
export const DIRECT = 'erc8499:5e3b94f9487900962002d7daa7b3310e799a78e3:direct'
export const EVM = 'erc8499:95080db7ff9030871dd8de2291bcab4810577681:slip44:60'
export type Derivation = typeof DIRECT | typeof EVM
/** The path of the ERC as merged on 18 December 2026, for the first key of a wallet's words. It gives
 * that one key: a device's keys and its one-time trees keep EVM. */
export const SAFE = 'erc8499:899c3000c277870836e9985f36102da250c09cb4:winterlock.eth/safe-v1'
export type ManagerDerivation = Derivation | typeof SAFE

export function derivation(id: unknown): Derivation {
  if (id === undefined) return DIRECT
  if (id === DIRECT || id === EVM) return id
  throw new Error('Unknown Winterlock key derivation. Check your backup and wallet version.')
}

export const managerDerivation = (id: unknown): ManagerDerivation => id === SAFE ? id : derivation(id)

export function treeDerivation(device: { deviceDerivation?: Derivation }, tree: { derivation?: Derivation }): Derivation {
  const id = derivation(device.deviceDerivation)
  if (id !== derivation(tree.derivation)) throw new Error('The payment keys and device use different derivations. Check the enrolled keys.')
  return id
}

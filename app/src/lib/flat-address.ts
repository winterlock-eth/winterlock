// Deterministic address prediction needs only the public manager material,
// the pinned flat deployment and the Safe factory's exact proxy creation code.
import { type Hex, concatHex, getAddress, getContractAddress, zeroHash } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { creationAddress, soloCreation } from './solo'

export const FLAT_DEPLOYER = getAddress(manifest.deployer)

export function flatMember(material: Hex) {
  if (!/^0x[0-9a-fA-F]{64}$/.test(material) || material === zeroHash) throw new Error('Invalid flat manager key.')
  const salt = manifest.member.salt as Hex
  const bytecode = concatHex([manifest.member.initCodePrefix as Hex, material])
  const owner = getContractAddress({ opcode: 'CREATE2', from: FLAT_DEPLOYER, salt, bytecode })
  return { owner, data: concatHex([salt, bytecode]) }
}

/** A member's code: the ERC-1167 proxy to the pinned implementation, then its genesis key. */
export function flatMemberRuntime(material: Hex) {
  return concatHex([manifest.member.runtimePrefix as Hex, material])
}

export function flatWallet(material: Hex, proxyCode: Hex) {
  if (!/^0x(?:[0-9a-fA-F]{2})+$/.test(proxyCode)) throw new Error('Invalid Safe proxy creation code.')
  const member = flatMember(material)
  const creation = soloCreation(member.owner)
  return { ...member, creation, safe: creationAddress(creation, proxyCode) }
}

// A Safe of one's own, for a member who isn't part of a team Safe: a 1-of-1 SafeL2 v1.4.1 of the
// member's owner, made through Safe's proxy factory. Its address follows from the owner alone (the
// parameters below and CREATE2), so it is the same on every chain with Safe's v1.4.1 release, and
// it can receive funds before it exists. The relayer creates it with the owner's first setup
// (relayer/src/setup.ts, safe-create.ts); the Safe's first transaction pays that back. Its owners
// can add more owners later: the Safe keeps its address.

import { type Address, type Hex, concat, encodeFunctionData, encodePacked, getAddress, getContractAddress, isAddressEqual, keccak256, pad, parseAbi, toBytes, zeroAddress } from 'viem'
import type { Ctx } from './chain'

/** Safe v1.4.1's release, at the same addresses on every chain that has it. */
export const SAFE_141 = {
  singletonL2: getAddress('0x29fcB43b46531BcA003ddC8FCB67FFE91900C762'),
  factory: getAddress('0x4e1DCf7AD4e460CfD30791CCC4F9c8a4f820ec67'),
  fallbackHandler: getAddress('0xfd0732Dc9E303f09fCEf3a7388Ad10A83459Ec99'),
} as const

/** keccak256 of the runtime code of Safe's v1.4.1 release at those addresses (safe-deployments'
 * codeHash; the same on Sepolia, Arbitrum Sepolia and Base Sepolia, eth_getCode 2026-12-15), and of
 * the proxy its factory creates. Named as the local wallet build pins its own compiled copies
 * (scripts/wallet-local.ts): the flat wallet checks these on the test networks (flat-networks.ts).
 * MultiSendCallOnly's is MULTISEND.codeHash (safe.ts). */
export const SAFE_141_CODE = {
  SafeProxyFactory: '0x50c3cdc4074750a7a974204a716c999edd37482f907608d960b2b025ee0b3317',
  SafeL2: '0xb1f926978a0f44a2c0ec8fe822418ae969bd8c3f18d61e5103100339894f81ff',
  SafeProxy: '0xd7d408ebcd99b2b70be43e20253d6d92a8ea8fab29bd3be7f55b10032331fb4c',
  CompatibilityFallbackHandler: '0x7c6007a5d711cea8dfd5d91f5940ec29c7f200fe511eb1fc1397b367af3c42f9',
  MultiSendCallOnly: '0xecd5bd14a08c5d2122379900b2f272bdf107a7e92423c10dd5fe3254386c9939',
} as const satisfies Record<string, Hex>

/** SafeProxyFactory v1.4.1's proxyCreationCode() (486 bytes, keccak256 0x1856e0ee…af5f), as Sepolia's factory gives it. */
export const PROXY_CREATION_CODE: Hex = '0x608060405234801561001057600080fd5b506040516101e63803806101e68339818101604052602081101561003357600080fd5b8101908080519060200190929190505050600073ffffffffffffffffffffffffffffffffffffffff168173ffffffffffffffffffffffffffffffffffffffff1614156100ca576040517f08c379a00000000000000000000000000000000000000000000000000000000081526004018080602001828103825260228152602001806101c46022913960400191505060405180910390fd5b806000806101000a81548173ffffffffffffffffffffffffffffffffffffffff021916908373ffffffffffffffffffffffffffffffffffffffff1602179055505060ab806101196000396000f3fe608060405273ffffffffffffffffffffffffffffffffffffffff600054167fa619486e0000000000000000000000000000000000000000000000000000000060003514156050578060005260206000f35b3660008037600080366000845af43d6000803e60008114156070573d6000fd5b3d6000f3fea264697066735822122003d1488ee65e08fa41e58e888a9865554c535f2c77126a82cb4c0f917f31441364736f6c63430007060033496e76616c69642073696e676c65746f6e20616464726573732070726f7669646564'

/** The salt nonce of a member's own Safe: keccak256("winterlock.solo-safe.v1"). */
export const SOLO_SALT_NONCE = BigInt(keccak256(toBytes('winterlock.solo-safe.v1')))

const FACTORY_ABI = parseAbi(['function proxyCreationCode() pure returns (bytes)'])
const SETUP_ABI = parseAbi(['function setup(address[] _owners, uint256 _threshold, address to, bytes data, address fallbackHandler, address paymentToken, uint256 payment, address paymentReceiver)'])

/** A Safe to create, as the relayer's setup takes it (safeCreation). */
export interface SafeCreation {
  singleton: Address
  owners: Address[]
  threshold: number
  fallbackHandler: Address
  saltNonce: string
}

export function soloCreation(owner: Address): SafeCreation {
  return { singleton: SAFE_141.singletonL2, owners: [getAddress(owner)], threshold: 1, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: SOLO_SALT_NONCE.toString() }
}

/** The Safe's setup call: its owners, threshold and fallback handler, nothing else. */
export function initializer(c: SafeCreation): Hex {
  return encodeFunctionData({ abi: SETUP_ABI, functionName: 'setup', args: [c.owners, BigInt(c.threshold), zeroAddress, '0x', c.fallbackHandler, zeroAddress, 0n, zeroAddress] })
}

/** The address of the Safe the factory creates with these parameters. */
export function creationAddress(c: SafeCreation, proxyCreationCode: Hex = PROXY_CREATION_CODE): Address {
  const salt = keccak256(encodePacked(['bytes32', 'uint256'], [keccak256(initializer(c)), BigInt(c.saltNonce)]))
  return getContractAddress({ opcode: 'CREATE2', from: SAFE_141.factory, salt, bytecode: concat([proxyCreationCode, pad(c.singleton, { size: 32 })]) })
}

/** The member's own Safe: the 1-of-1 Safe of `owner`. */
export const soloSafe = (owner: Address): Address => creationAddress(soloCreation(owner))

export const isSoloSafe = (safe: Address, owner: Address): boolean => isAddressEqual(safe, soloSafe(owner))

/** Whether the Safe is made on this chain: its code is there. The member's own Safe has an address
 * before it is made, so a site can connect to it then. */
export async function isMade(ctx: Ctx, safe: Address): Promise<boolean> {
  const code = await ctx.client.getCode({ address: safe })
  return !!code && code !== '0x'
}

/** Why the Safe can't be created at its address on this chain, or null: Safe's v1.4.1 factory must be
 * there and give the proxy this app computes the address with. Funds sent to the address on a chain
 * without it would wait there until it is. */
export async function factoryProblem(ctx: Ctx): Promise<string | null> {
  const code = await ctx.client.getCode({ address: SAFE_141.factory })
  if (!code || code === '0x') return `Safe’s v1.4.1 proxy factory isn’t on ${ctx.chain.name}: your Winterlock Wallet can’t be created there.`
  const pcc = await ctx.client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
  if (pcc.toLowerCase() !== PROXY_CREATION_CODE.toLowerCase()) return `Safe’s proxy factory on ${ctx.chain.name} makes another proxy than this app expects: don’t send funds to this address there.`
  return null
}

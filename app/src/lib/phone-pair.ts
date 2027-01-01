// Android Flat Lab v2, direct Anvil only. The phone grants one D6 tree directly.
// Nothing received by microphone is an address, RPC, transaction or executable call.
import {
  type Hex, bytesToBigInt, concatHex, encodeAbiParameters, encodeFunctionData, getAddress,
  hexToBytes, keccak256, parseAbiParameters, toHex, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { FLAT_DEPLOYER } from './flat-address'
import { EMPTY_HEAD, flatBootstrap, writeDigest } from './flat-bootstrap'
import { D6_ABI } from './flat-d6'
import { blockTime } from './flat-deadline'
import {
  type Env, type Local, DEVICE, FACTORY_ABI, OWNER_ABI, addresses, checkedCode,
  context, readMember, readSafe, sendFlatBatch,
} from './flat-owner'
import { SAFE_141, initializer } from './solo'

export const PHONE_ROW = DEVICE + 1n
// Configuration proof (4,660 bytes), grant proof (4,660 bytes) and the deadline
// both name, a big-endian uint64 the phone chose by its own clock.
export const PAIR_REPLY = 9328
const managerId = manifest.profiles.leanSphincsF.id as Hex
const d6 = manifest.profiles.d6
const profile = {
  adapter: getAddress(d6.adapter), runtime: d6.runtime as Hex, dependency: getAddress(d6.dependency),
  dependencyRuntime: d6.dependencyRuntime as Hex, parameters: d6.parameters as Hex, oneTime: d6.oneTime,
}
const id = d6.id as Hex

export function phoneSetup(bytes: Uint8Array) {
  const cold = bytes[0] === 0x43
  const manager = toHex(bytes.slice(1, 33))
  const material = toHex(bytes.slice(33))
  if (bytes.length !== 65 || (!cold && bytes[0] !== 0x48) || manager === zeroHash || cold === (material === zeroHash))
    throw new Error('Expected the public setup from Winterlock Signer (Flat Lab).')
  return { cold, manager, material }
}

export async function phoneAddresses(local: Local, manager: Hex) {
  if (local.chain !== 31337 || local.relayer) throw new Error('Android pairing requires direct local Anvil on chain 31337.')
  const creation = await addresses(local, manager)
  const root = flatBootstrap(local.chain, creation.owner, managerId, manager)
  return { ...creation, manager, root, issuer: context(local.chain, creation.owner, root.plan, 0n, root.stamp) }
}

export function pairing(a: Awaited<ReturnType<typeof phoneAddresses>>, cold: boolean, material: Hex) {
  const { root, issuer, safe, owner, manager } = a
  if (material === zeroHash) throw new Error('Missing payment key.')
  const key = { profile: id, material, scope: safe, start: 0n, height: 2, rights: 8 }
  const stamp = root.grantStamp(PHONE_ROW, EMPTY_HEAD, key)
  const live = context(31337, owner, root.plan, PHONE_ROW, stamp)
  // Match the phone's packed registration, including the 16-byte row and 4-byte height.
  const domain = keccak256(concatHex([keccak256(toHex('Winterlock.flat.v1')), toHex(issuer.slice(0, 96))]))
  const fingerprint = keccak256(concatHex([
    toHex('Winterlock.flat.offline.d6.v1'), domain, toHex(PHONE_ROW, { size: 16 }),
    stamp, safe, toHex(0n, { size: 8 }), toHex(2, { size: 4 }), material,
  ]))
  const request = ['WLF2', 'P', cold ? 'C' : 'H', manager.slice(2), toHex(issuer).slice(2), safe.slice(2), material.slice(2)].join(':').toUpperCase()
  return { ...a, key, cold, stamp, live, fingerprint, request }
}
export type Pairing = ReturnType<typeof pairing>

export async function checkPhoneGrant(local: Local, a: Pairing, allowEmpty = false) {
  const { client } = local
  const { safe, owner, manager, key, stamp } = a
  const blockNumber = await client.getBlockNumber()
  const [{ member, row, root }, wallet] = await Promise.all([
    readMember(local, owner, manager, blockNumber), readSafe(local, safe, owner, blockNumber),
    checkedCode(local, profile.adapter, profile.runtime), checkedCode(local, profile.dependency, profile.dependencyRuntime),
  ])
  const [active, head, tree, retired] = await Promise.all([
    client.readContract({ ...member, functionName: 'active', args: [id] }),
    client.readContract({ ...member, functionName: 'head', args: [1n] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [PHONE_ROW] }),
    client.readContract({ ...member, abi: D6_ABI, functionName: 'retired', args: [id] }),
  ])
  if (root.manager !== manager || retired || row.stamp !== zeroHash || head.epoch !== 0n) throw new Error('The phone grant was replaced or retired.')
  const empty = !active && head.writes === 0n && head.digest === zeroHash && tree.stamp === zeroHash && wallet.nonce === 0n
  if (!(allowEmpty && empty) && (!active || head.writes !== 1n || head.digest !== writeDigest(PHONE_ROW, EMPTY_HEAD, key) ||
      tree.stamp !== stamp || tree.key.material !== key.material || tree.key.profile !== id || tree.key.scope !== safe ||
      tree.key.start !== 0n || tree.key.height !== 2 || tree.key.rights !== 8))
    throw new Error('The authorized phone payment key has changed.')
  return { ...wallet, safe, owner, registration: stamp, blockNumber, empty }
}

export async function installPhoneGrant(env: Env, local: Local, a: Pairing, bytes: Uint8Array, current: () => Promise<unknown>) {
  if (bytes.length !== PAIR_REPLY) throw new Error('Expected both manager approvals. Replay the pairing reply.')
  const { manager, owner, safe, creation, data, key, issuer } = a
  const { client } = local
  const deadline = bytesToBigInt(bytes.subarray(9320))
  const verify = async (op: number, body: Hex, proof: Uint8Array) => {
    const digest = await env.core.call<Uint8Array>('flatOperationDigest', { ctx: issuer, op, body: hexToBytes(body) })
    if (!await env.core.call<boolean>('flatOriginalVerify', { publicKey: hexToBytes(manager), digest, proof }))
      throw new Error('The phone did not approve this exact pairing. Check both screens.')
    return { digest: toHex(digest), proof: toHex(proof) }
  }
  const configure = await verify(0, encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [id, true, deadline]), bytes.slice(0, 4660))
  const grant = await verify(1, encodeAbiParameters(
    parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
    [PHONE_ROW, zeroHash, 0n, 0n, id, key.material, safe, 0n, key.height, key.rights, deadline]), bytes.slice(4660, 9320))
  // The phone's clock may be behind the chain's, or the reply too old. Once its
  // deadline has passed, the phone signs the same request again with a new one.
  const fresh = async () => {
    if (deadline <= await blockTime(client)) throw new Error('The pairing reply has expired. Scan the same request with the phone again to renew it.')
  }

  // Deploy both contracts together only after verifying both manager statements.
  const ownerExists = !!await client.getCode({ address: owner })
  if (ownerExists !== !!await client.getCode({ address: safe })) throw new Error('Unexpected partial deployment.')
  if (!ownerExists) {
    await fresh()
    await current()
    await sendFlatBatch(local, [
      { to: FLAT_DEPLOYER, data, value: 0n },
      { to: SAFE_141.factory, value: 0n, data: encodeFunctionData({
        abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
      }) },
    ])
  }
  const state = await checkPhoneGrant(local, a, true)
  if (state.nonce !== 0n) throw new Error('This Safe already used a payment key.')
  if (!state.empty) return // lost acknowledgment after the exact batch
  const [c, g] = await Promise.all([
    client.readContract({ address: owner, abi: D6_ABI, functionName: 'configureDigest', args: [0n, id, true, deadline] }),
    client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'editDigest', args: [0n, PHONE_ROW, key, false, deadline] }),
  ])
  if (c !== configure.digest || g !== grant.digest) throw new Error('The deployed owner disagrees with the manager approvals.')
  await fresh()
  await current()
  await sendFlatBatch(local, [
    { to: owner, value: 0n, data: encodeFunctionData({ abi: D6_ABI, functionName: 'configure', args: [0n, profile, true, { deadline, proof: configure.proof }, 0n] }) },
    { to: owner, value: 0n, data: encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, PHONE_ROW, key, { deadline, proof: grant.proof }, '0x', 0n] }) },
  ])
  await checkPhoneGrant(local, a)
}

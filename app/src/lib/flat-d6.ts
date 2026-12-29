// The manager grants a transaction-only tree alongside the device in group 1.
// The device supplies its secret seed. It never needs permission to issue keys.
import {
  type Hex, encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes,
  parseAbi, parseAbiParameters, toHex, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { writeStrict } from './db'
import { flatBootstrap } from './flat-bootstrap'
import { flatDeadline } from './flat-deadline'
import {
  DEVICE, OWNER_ABI, type Env, type FlatAccount, type Local,
  browserKeys, checkedCode, context, readFlat, requireNoPayment, sendFlatBatch, signingState, stored,
} from './flat-owner'
import { ASKS_AGAIN, flatRelayUrl, sponsorFlat } from './flat-relay'
import { createFlatTree } from './flat-tree'
import { type Core, recordStatelessThen } from './keylog'
import type { Call } from './safe'

export const D6_ABI = parseAbi([
  'struct Profile { address adapter; bytes32 runtime; address dependency; bytes32 dependencyRuntime; bytes32 parameters; bool oneTime; }',
  'struct Signed { uint64 deadline; bytes proof; }',
  'function configureDigest(uint128,bytes32,bool,uint64) view returns (bytes32)',
  'function configure(uint128,Profile,bool,Signed,uint128)',
  'function retired(bytes32) view returns (bool)',
])
const abi = D6_ABI
const row = DEVICE + 1n
const setting = 'flat-owner.v1'

export function enrollFlatTree(env: Env, manager: Core, local: Local, reviewed: FlatAccount, step = (_label: string) => {}) {
  if (!navigator.locks || env.db.transaction('settings', 'readonly', { durability: 'strict' }).durability !== 'strict')
    throw new Error('D6 requires Web Locks and strict IndexedDB durability.')
  return navigator.locks.request(setting, { mode: 'exclusive' }, async () => {
    const { db } = env
    const { client, chain, relayer } = local
    await requireNoPayment(db)
    const keys = browserKeys(await stored(db))
    const { state, blockNumber } = await signingState(local, keys)
    const { safe, owner, registration, nonce } = state
    if (reviewed.owner !== owner || reviewed.safe !== safe || reviewed.registration !== registration ||
        reviewed.nonce !== nonce || relayer !== flatRelayUrl()) throw new Error('Review the current device and Safe again.')
    if (state.tree) throw new Error('Retire this device group before enrolling another tree.')
    const member = { address: owner, abi: OWNER_ABI, blockNumber }
    const d6 = manifest.profiles.d6
    const id = d6.id as Hex
    const profile = {
      adapter: getAddress(d6.adapter), runtime: d6.runtime as Hex, dependency: getAddress(d6.dependency),
      dependencyRuntime: d6.dependencyRuntime as Hex, parameters: d6.parameters as Hex, oneTime: d6.oneTime,
    }
    const [active, retired, current, head] = await Promise.all([
      client.readContract({ ...member, functionName: 'active', args: [id] }),
      client.readContract({ address: owner, abi, blockNumber, functionName: 'retired', args: [id] }),
      client.readContract({ ...member, functionName: 'rowAt', args: [row] }),
      client.readContract({ ...member, functionName: 'head', args: [1n] }),
      checkedCode(local, profile.adapter, profile.runtime), checkedCode(local, profile.dependency, profile.dependencyRuntime),
    ])
    if (retired || current.stamp !== zeroHash || head.writes !== 1n)
      throw new Error('D6 is retired or the device group has changed. Do not restore a tree.')
    const root = flatBootstrap(chain, owner, manifest.profiles.leanSphincsF.id as Hex, keys.manager)
    if (!keys.managerSeed) throw new Error('One-time keys are set up with the wallet’s first words only.')
    const issuerCtx = context(chain, owner, root.plan, 0n, root.stamp)
    const start = Number(nonce)
    step('Preparing a fresh local tree for two Safe nonces')
    const { material } = keys.tree ?? await createFlatTree(env, { issuerCtx, row, safe, start, height: 2 })
    const key = { profile: id, material, scope: safe, start: nonce, height: 2, rights: 8 }
    const stamp = root.grantStamp(row, head, key)
    if (keys.tree && (!keys.tree.installing || keys.tree.stamp !== stamp || keys.tree.device !== registration))
      throw new Error('The previous enrollment changed. Replace the device group.')
    const tree = { material, stamp, device: registration, start }
    const save = (installing: boolean) => writeStrict(db, 'settings', [
      { key: setting, value: { ...keys, tree: { ...tree, installing } } },
    ])
    // Keep the intended stamp before releasing either management proof.
    await save(true)
    await manager.call('openFlatManager', {
      seed: hexToBytes(keys.managerSeed), derivation: keys.managerDerivation, expected: hexToBytes(keys.manager),
    })
    const sign = async (op: 0 | 1, body: Hex, expected: Hex) => {
      const intent = { ctx: issuerCtx, op, body: hexToBytes(body) }
      const digest = await env.core.call<Uint8Array>('flatOperationDigest', intent)
      if (toHex(digest) !== expected) throw new Error('Unexpected D6 operation digest')
      return toHex(await recordStatelessThen(db, env.core, { kind: 'flat', signer: 'member', publicKey: keys.manager },
        digest, { kind: op === 0 ? 'flat-configure' : 'flat-grant', chain, detail: safe },
        records => manager.call<Uint8Array>(op === 0 ? 'flatSignConfigure' : 'flatSignGrant', { ...intent, records })))
    }
    step('Authorizing D6 transactions for this Safe only')
    const deadline = await flatDeadline(client, blockNumber)
    const configure = active ? undefined : await sign(0, encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [id, true, deadline]),
      await client.readContract({ address: owner, abi, blockNumber, functionName: 'configureDigest', args: [0n, id, true, deadline] }))
    const grant = await sign(1, encodeAbiParameters(
      parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
      [row, head.digest, head.epoch, head.writes, id, material, safe, nonce, key.height, key.rights, deadline]),
    await client.readContract({ ...member, functionName: 'editDigest', args: [0n, row, key, false, deadline] }))
    const latest = await readFlat(env, local)
    if (latest.registration !== registration || latest.nonce !== nonce) throw new Error('Device or nonce changed during enrollment.')
    if (relayer) {
      await sponsorFlat(relayer, { chainId: chain, owner, safe, manager: keys.manager, device: keys.publicKey,
        deadline: String(deadline), grant, tree: material, start, configure }, () => step(ASKS_AGAIN))
    } else {
      const calls: Call[] = []
      if (configure) calls.push({ to: owner, value: 0n, data: encodeFunctionData({
        abi, functionName: 'configure', args: [0n, profile, true, { deadline, proof: configure }, 0n],
      }) })
      calls.push({ to: owner, value: 0n, data: encodeFunctionData({
        abi: OWNER_ABI, functionName: 'edit', args: [0n, row, key, { deadline, proof: grant }, '0x', 0n],
      }) })
      await sendFlatBatch(local, calls)
    }
    const confirmed = await readFlat(env, local)
    if (confirmed.registration !== registration || confirmed.tree?.stamp !== stamp)
      throw new Error('The expected D6 registration is missing.')
    await save(false)
    return confirmed
  })
}

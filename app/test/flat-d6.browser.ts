// Loaded only by the disposable Chromium test. This fixture uses a direct
// manager grant so the wallet's reusable device never needs ISSUE authority.
import { type Hex, encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes, parseAbi, parseAbiParameters, toHex, zeroHash } from 'viem'
import manifest from '../../contracts/flat-owner.json'
import { core, memberSession } from '../src/core/client'
import { openDb, setting, usesOf } from '../src/lib/db'
import { connectFlat, readFlat } from '../src/lib/flat-owner'
import { createFlatTree, signFlatTree } from '../src/lib/flat-tree'
import { recordStatelessThen } from '../src/lib/keylog'
import { contractSignature, execCalldata, safeTx } from '../src/lib/safe'
import { unlock } from '../src/lib/vault'

const abi = parseAbi([
  'struct Profile { address adapter; bytes32 runtime; address dependency; bytes32 dependencyRuntime; bytes32 parameters; bool oneTime; }',
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'struct Row { Key key; bytes32 stamp; uint64 era; uint64 epoch; }',
  'function planHash() view returns (bytes32)',
  'function rowAt(uint128) view returns (Row)',
  'function configureDigest(uint128,bytes32,bool) view returns (bytes32)',
  'function configure(uint128,Profile,bool,bytes,uint128)',
  'function editDigest(uint128,uint128,Key,bool) view returns (bytes32)',
  'function edit(uint128,uint128,Key,bytes,bytes,uint128)',
])

export async function checkD6(password: string) {
  const local = await connectFlat()
  const { chain, client, send } = local
  const db = await openDb()
  const env = { db, core: core() }
  const manager = memberSession()
  try {
    await unlock(db, password)
    const { owner, safe, nonce } = await readFlat(env, local)
    const keys = await setting<{ manager: Hex; managerSeed: Hex }>(db, 'flat-owner.v1')
    if (!keys) throw new Error('Missing local wallet')
    const member = { address: owner, abi }
    const plan = await client.readContract({ ...member, functionName: 'planHash' })
    const context = (row: bigint, stamp: Hex) => hexToBytes(encodeAbiParameters(
      parseAbiParameters('uint64,address,bytes32,uint128,bytes32'), [BigInt(chain), owner, plan, row, stamp]))
    const root = await client.readContract({ ...member, functionName: 'rowAt', args: [0n] })
    const issuerCtx = context(0n, root.stamp)
    await manager.call('fromAdminSeed', { seed: hexToBytes(keys.managerSeed) })
    const sign = async (op: 0 | 1, body: Hex, expected: Hex) => {
      const intent = { ctx: issuerCtx, op, body: hexToBytes(body) }
      const digest = await env.core.call<Uint8Array>('flatOperationDigest', intent)
      if (toHex(digest) !== expected) throw new Error('Unexpected D6 operation digest')
      return toHex(await recordStatelessThen(db, env.core, { kind: 'flat', signer: 'member', publicKey: keys.manager },
        digest, { kind: op === 0 ? 'flat-configure' : 'flat-grant', chain, detail: safe },
        records => manager.call<Uint8Array>(op === 0 ? 'flatSignConfigure' : 'flatSignGrant', { ...intent, records })))
    }
    const d6 = manifest.profiles.d6
    const id = d6.id as Hex
    const profile = {
      adapter: getAddress(d6.adapter), runtime: d6.runtime as Hex, dependency: getAddress(d6.dependency),
      dependencyRuntime: d6.dependencyRuntime as Hex, parameters: d6.parameters as Hex, oneTime: d6.oneTime,
    }
    const configure = await sign(0, encodeAbiParameters(parseAbiParameters('bytes32,bool'), [id, true]),
      await client.readContract({ ...member, functionName: 'configureDigest', args: [0n, id, true] }))
    await send(owner, encodeFunctionData({ abi, functionName: 'configure', args: [0n, profile, true, configure, 0n] }))
    const row = 2n << 64n // fresh group, separate from the reusable credential
    const tree = await createFlatTree(env, { issuerCtx, row, safe, start: Number(nonce), height: 1 })
    const key = { profile: id, material: tree.material, scope: safe, start: nonce, height: tree.height, rights: 8 }
    const grant = await sign(1, encodeAbiParameters(
      parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8'),
      [row, zeroHash, 0n, 0n, id, tree.material, safe, nonce, tree.height, key.rights]),
    await client.readContract({ ...member, functionName: 'editDigest', args: [0n, row, key, false] }))
    await send(owner, encodeFunctionData({ abi, functionName: 'edit', args: [0n, row, key, grant, '0x', 0n] }))
    const live = await client.readContract({ ...member, functionName: 'rowAt', args: [row] })
    if (live.stamp === zeroHash || live.key.profile !== id || live.key.material !== tree.material ||
        live.key.scope !== safe || live.key.start !== nonce || live.key.height !== tree.height || live.key.rights !== 8)
      throw new Error('Unexpected D6 registration')
    const placed = { ...tree, ctx: context(row, live.stamp) }
    const to = getAddress('0x000000000000000000000000000000000000beef')
    const tx = (value: bigint) => safeTx({ to, nonce, value })
    const signPayment = (value: bigint) => signFlatTree(env, placed, tx(value))
    const [first, second] = await Promise.all([signPayment(1n), signPayment(2n)])
    const retry = await signPayment(1n)
    if (first.slot === second.slot || !retry.already || toHex(first.data) !== toHex(retry.data))
      throw new Error('Incorrect reservation or retry')
    const refusal = await signPayment(3n).then(() => '', (e: Error) => e.message)
    if (!refusal.includes('both leaves already used') || (await usesOf(db, chain, safe, tree.root)).length !== 2)
      throw new Error('Expected exactly two durable reservations')
    const before = await client.getBalance({ address: to })
    const data = execCalldata(tx(2n), contractSignature(owner, second.data))
    const result = await client.call({ to: safe, data, account: local.account })
    if (result.data !== toHex(1, { size: 32 })) throw new Error('D6 simulation failed')
    await send(safe, data)
    if ((await readFlat(env, local)).nonce !== nonce + 1n || await client.getBalance({ address: to }) !== before + 2n)
      throw new Error('Safe did not execute the selected D6 payment')
  } finally {
    manager.end()
    db.close()
  }
}

// The recovery words' own payment key (src/lib/flat-owner.ts, WORDS_ROW): the default key ERC-8499
// gives them, registered at setup, found by its id, and gone once the words are changed.
import { existsSync } from 'node:fs'
import { type Hex, encodeFunctionData, getAddress, hexToBytes, keccak256, pad, parseAbi, toHex, zeroAddress, zeroHash } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, putSetting } from '../src/lib/db'
import { FLAT_DEPLOYER } from '../src/lib/flat-address'
import { EMPTY_HEAD, type Key, flatBootstrap, flatRotation } from '../src/lib/flat-bootstrap'
import { flatDeadline } from '../src/lib/flat-deadline'
import { walletDevices } from '../src/lib/flat-devices'
import { LEAN160_ID } from '../src/lib/flat-lean160'
import {
  DEVICE, FACTORY_ABI, OWNER_ABI, OldWalletError, WALLET_VERSION, WORDS_ROW, addresses, confirmEnrollment, connectFlat, context, deviceRow, editBody,
  prepareEnrollment, readFlat, sendFlatBatch, setupFlat, stored,
} from '../src/lib/flat-owner'
import { voteEnvelope } from '../src/lib/flat-phone'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, batchCalls, contractSignature, encodeForCore, execCalldata, safeTx } from '../src/lib/safe'
import { SAFE_141, initializer } from '../src/lib/solo'
import { directCore, freshDb, wasm } from './flat-helpers'
import { type TestKey, paymentKey160, testKey } from './signer-phone'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})
const localTest = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')
const F = manifest.profiles.leanSphincsF.id as Hex
const SIGNER_ADDED = parseAbi(['event SignerAdded(address indexed account, bytes32 indexed id, address indexed authenticator, bytes12 config)'])
const to = getAddress('0x00000000000000000000000000000000000000ab')

async function browser() {
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
  })
  return { env, manager, records: async () => (await all<StatelessRecord>(db, 'stateless')).length }
}
async function chain() {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill(); vi.unstubAllEnvs() })
  vi.stubEnv('VITE_FLAT_RELAYER', '')
  vi.stubEnv('VITE_FLAT_RPC', url)
  return connectFlat(url)
}

it('is the default key ERC-8499 gives the words, and signs its own registration only', () => {
  const ops = flatManagerOps(wasm)
  const seed = new Uint8Array(16)
  // core/tests/slip28.rs: the public key for the twelve words of 16 zero bytes
  const material = keccak256('0x32739e24f8ba03f5f453928a68d6af0acc5c61aea218d4d804df2f5d3816a27301e56f800cab9b4f')
  expect(toHex(ops.openFlatWords({ seed }, () => {}) as Uint8Array)).toBe(material)
  const intent = { ctx: context(31337, to, zeroHash, 0n, zeroHash), body: editBody(WORDS_ROW, EMPTY_HEAD, { profile: LEAN160_ID, material, scope: to, start: 0n, height: 0, rights: 8 }, 9n) }
  expect(() => ops.flatWordsPossession({ ...intent, op: 1, records: new Uint8Array() }, () => {})).toThrow('possession request')
  expect(() => ops.flatWordsPossession({ ...intent, op: 2, records: new Uint8Array() }, () => {})).toThrow()
  ops.forget({}, () => {})
  expect(() => ops.flatWordsPossession({ ...intent, op: 2, records: new Uint8Array() }, () => {})).toThrow('Open the words’ key first')
})

localTest('is registered at setup, found by its id, and is no device', async () => {
  const local = await chain()
  const { env, manager } = await browser()
  const wallet = await setupFlat(env, manager, local)
  const { client } = local
  const at = { address: wallet.owner, abi: OWNER_ABI } as const
  const { key } = await client.readContract({ ...at, functionName: 'rowAt', args: [WORDS_ROW] })
  const { words, ...saved } = await stored(env.db) as { managerSeed: Hex; manager: Hex; words: unknown }
  const material = toHex(await manager.call<Uint8Array>('openFlatWords', { seed: hexToBytes(saved.managerSeed) }))
  expect(key).toEqual({ profile: LEAN160_ID, material, scope: wallet.safe, start: 0n, height: 0, rights: 8 })
  // by either of the ids that the words alone give
  for (const id of [material, saved.manager]) {
    const found = await client.getContractEvents({ abi: SIGNER_ADDED, eventName: 'SignerAdded', args: { id }, fromBlock: 0n })
    expect(found.map(l => [getAddress(l.address), l.args.account])).toEqual([[wallet.owner, wallet.owner]])
  }
  // this browser keeps only what the chain shows of it, and doesn't list it
  expect(words).toEqual({ manager: saved.manager, payment: material })
  expect(JSON.stringify(saved)).not.toContain(material.slice(2))
  expect(deviceRow(WORDS_ROW)).toBeUndefined()
  expect((await walletDevices(env, local)).devices.map(d => [d.block, d.mine])).toEqual([[0, true]])
  expect((await readFlat(env, local)).verifiedQuorum).toBe(true)
}, 120_000)

localTest('is still registered where someone sent the device’s part alone', async () => {
  const local = await chain()
  const { env, manager, records } = await browser()
  const review = await prepareEnrollment(env, manager, local)
  const { client } = local
  const head = (group: bigint) => client.readContract({ address: review.owner, abi: OWNER_ABI, functionName: 'head', args: [group] })
  const split = { ...local, send: async (...args: Parameters<typeof local.send>) => {
    if (args[0] !== MULTISEND.address) return local.send(...args)
    const [device] = batchCalls(safeTx({ to: args[0], data: args[1], operation: 1, nonce: 0n }))!
    await local.send(device.to, device.data)
    throw new Error('only the device')
  } }
  await expect(confirmEnrollment(env, manager, split, review)).rejects.toThrow('only the device')
  expect([(await head(1n)).writes, (await head(3n)).writes]).toEqual([1n, 0n])
  const sent: Hex[] = []
  const wallet = await confirmEnrollment(env, manager, { ...local, send: async (address, data, value) => { sent.push(address); return local.send(address, data, value) } }, review)
  expect(sent).toEqual([review.owner])
  expect([(await head(1n)).writes, (await head(3n)).writes]).toEqual([1n, 1n])
  expect(await readFlat(env, local)).toMatchObject(wallet)
  const signed = await records()
  expect(await setupFlat(env, manager, local)).toMatchObject(wallet)
  expect(await records()).toBe(signed)
}, 120_000)

localTest('pays for the words, and no longer once they are replaced with new ones', async () => {
  const local = await chain()
  const { client } = local
  const [words, next] = [11, 13].map(fill => ({ manager: testKey(wasm, 'leanSphincsF', fill), own: paymentKey160(wasm, fill) }))
  const { owner, data, creation, safe } = await addresses(local, words.manager.public)
  await local.send(FLAT_DEPLOYER, data)
  await local.send(SAFE_141.factory, encodeFunctionData({
    abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
  }))
  await local.send(safe, '0x', 100n)
  const first = flatBootstrap(local.chain, owner, F, words.manager.public)
  const then = flatRotation(local.chain, owner, F, words.manager.public, F, next.manager.public)
  const head = (group: bigint) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'head', args: [group] })
  /** `row`'s new key: granted by the manager in place at `stamp`, and proved by itself. */
  const edit = async (row: bigint, key: Key, manager: TestKey, stamp: Hex, own: TestKey) => {
    const deadline = await flatDeadline(client)
    const intent = { ctx: context(local.chain, owner, first.plan, 0n, stamp), body: editBody(row, await head(row >> 64n), key, deadline) }
    const sign = (one: TestKey, op: number) => toHex(one.sign('flatOperationDigest', { ...intent, op }, wasm.flat_operation_digest(intent.ctx, op, intent.body)))
    return { to: owner, value: 0n, data: encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit', args: [0n, row, key, { deadline, proof: sign(manager, 1) }, sign(own, 2), 0n],
    }) }
  }
  const pays = (own: TestKey): Key => ({ profile: LEAN160_ID, material: own.public, scope: safe, start: 0n, height: 0, rights: 8 })
  /** One wei from the Safe, signed by a words' key in the place `stamp` names. */
  const pay = async (own: TestKey, stamp: Hex) => {
    const nonce = await client.readContract({ address: safe, abi: parseAbi(['function nonce() view returns (uint256)']), functionName: 'nonce' })
    const tx = safeTx({ to, value: 1n, data: '0x', nonce })
    const vote = { ctx: context(local.chain, owner, first.plan, WORDS_ROW, stamp), safe: hexToBytes(safe), message: false, payload: encodeForCore(tx) }
    const proof = toHex(own.sign('flatVoteDigest', vote, wasm.flat_vote_digest(vote.ctx, vote.safe, vote.message, vote.payload)))
    return local.send(safe, execCalldata(tx, contractSignature(owner, voteEnvelope(WORDS_ROW, safe, tx, proof))))
  }
  const stamp = async () => (await client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [WORDS_ROW] })).stamp
  const paid = () => client.getBalance({ address: to })

  await sendFlatBatch(local, [await edit(WORDS_ROW, pays(words.own), words.manager, first.stamp, words.own)])
  const before = await stamp()
  await pay(words.own, before)
  expect(await paid()).toBe(1n)

  // A change of words alone leaves their payment key, so whoever has the old words still pays.
  const managerKey: Key = { profile: F, material: next.manager.public, scope: zeroAddress, start: 0n, height: 0, rights: 3 }
  const change = await edit(0n, managerKey, words.manager, first.stamp, next.manager)
  const snapshot = await client.request({ method: 'evm_snapshot' as any, params: [] as any })
  await sendFlatBatch(local, [change])
  await pay(words.own, before)
  expect(await paid()).toBe(2n)
  await client.request({ method: 'evm_revert' as any, params: [snapshot] as any })

  // Both in one transaction, the second under the new words' own registration: now it doesn't.
  await sendFlatBatch(local, [change, await edit(WORDS_ROW, pays(next.own), next.manager, then.stamp, next.own)])
  const after = await stamp()
  expect(after).not.toBe(before)
  for (const at of [before, after]) await expect(pay(words.own, at)).rejects.toThrow()
  await expect(pay(next.own, before)).rejects.toThrow()
  expect(await paid()).toBe(1n)
  await pay(next.own, after)
  expect(await paid()).toBe(2n)
}, 180_000)

it('refuses a wallet of another version of the contracts, and keeps its keys', async () => {
  const { env } = await browser()
  const record = { chain: 31337, manager: zeroHash, managerSeed: zeroHash, publicKey: zeroHash, seed: zeroHash, keptLeaves: '0x00' }
  for (const version of [undefined, pad('0x01', { size: 20 })]) {
    await putSetting(env.db, 'flat-owner.v1', { ...record, ...(version ? { version } : {}) })
    await expect(stored(env.db)).rejects.toThrow(OldWalletError)
    await expect(readFlat(env, {} as never)).rejects.toThrow('earlier version of Winterlock')
    await expect(prepareEnrollment(env, { call: async () => { throw new Error('asked') } }, {} as never)).rejects.toThrow(OldWalletError)
  }
  await putSetting(env.db, 'flat-owner.v1', { ...record, version: WALLET_VERSION })
  expect(await stored(env.db)).toMatchObject(record)
  expect(DEVICE).toBe(1n << 64n)
})

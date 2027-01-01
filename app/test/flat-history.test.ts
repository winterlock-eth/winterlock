// The flat wallet's history reads on Anvil (#273): from the block the wallet recorded before its
// contracts existed, within the chain's log cap, keeping what is final. And its outcomes: recorded
// only once their block is final, back to pending when a reorganization takes them away, and
// pending with a reason when the RPC has no old state.

import { existsSync } from 'node:fs'
import { type Hex, encodeFunctionData, parseAbi, parseEther, TransactionReceiptNotFoundError } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { FLAT_CHAIN_PARAMS } from '../src/lib/flat-chain-params'
import { ACTIVITY_BLOCKS, readFlatActivity } from '../src/lib/flat-home'
import {
  FACTORY_ABI, OWNER_ABI, connectFlat, flatConfigurations, flatHistoryStart, flatPayment, flatSafeHistoryStart, lastFlatOutcome, readFlat, readPendingFlat,
  registrationBlocks, requireNoPayment,
  resolveFlatPayment, resumeFlatPayment, retirePendingFlat, setupFlat, stored,
} from '../src/lib/flat-owner'
import { setting, writeStrict } from '../src/lib/db'
import { FlatWaitingError } from '../src/lib/flat-receipt'
import type { Core } from '../src/lib/keylog'
import { HistoryUnavailableError, LongReadError } from '../src/lib/log-range'
import { safeTx } from '../src/lib/safe'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { directCore, freshDb, NEW_WALLET_PROFILES, randAddress, wasm } from './flat-helpers'

const localTest = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')
const CONFIGURED = parseAbi(['event Configured(bytes32 indexed id, bool enabled)'])

/** A wallet on a fresh Anvil, and the local chain's history values restored after the test. */
async function fixture() {
  const saved = structuredClone(FLAT_CHAIN_PARAMS[31337])
  onTestFinished(() => { FLAT_CHAIN_PARAMS[31337] = saved })
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    vi.restoreAllMocks()
  })
  const local = await connectFlat(url)
  await local.client.transport.request({ method: 'anvil_mine', params: ['0x20'] })
  await setupFlat(env, manager, local)
  const wallet = await readFlat(env, local)
  const mine = (n: number) => local.client.transport.request({ method: 'anvil_mine', params: [`0x${n.toString(16)}`] })
  // replaces the head block with an empty one: its transactions leave the chain
  const reorg = () => local.client.transport.request({ method: 'anvil_reorg', params: [1, []] })
  const to = randAddress()
  const tx = (nonce = 0n) => safeTx({ to, nonce, value: 100n })
  const check = (hash: Hex) => resolveFlatPayment(env, local, hash)
  const pending = () => readPendingFlat(env, local)
  const paidTo = () => local.client.getBalance({ address: to })
  return { db, env, manager, local, wallet, mine, reorg, tx, check, pending, paidTo }
}

async function funded() {
  const f = await fixture()
  await f.local.send(f.wallet.safe, '0x', parseEther('1'))
  return f
}

localTest('reads the owner\'s configurations from the wallet\'s first block, and later only the new blocks', async () => {
  const { db, local, wallet, mine } = await fixture()
  const { client } = local
  const k = await stored(db)
  // the owner's constructor configures its first profile: the wallet's record is no later
  const [created] = await client.getContractEvents({ address: wallet.owner, abi: CONFIGURED, eventName: 'Configured', fromBlock: 0n, strict: true })
  expect(BigInt(k.since!)).toBeGreaterThan(0n)
  expect(BigInt(k.since!)).toBeLessThanOrEqual(created.blockNumber)
  expect(await flatHistoryStart(db, local.chain)).toBe(BigInt(k.since!))

  const asked = vi.spyOn(client, 'getContractEvents')
  // the constructor's leanSPHINCS-f, and what the setup allowed for the wallet's payment keys
  const history = NEW_WALLET_PROFILES.map(id => ({ id, enabled: true }))
  expect(history[0].id).toBe(manifest.profiles.leanSphincsF.id)
  let head = await client.getBlockNumber()
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toEqual(history)
  expect(asked.mock.calls.map(([a]) => a.fromBlock)).toEqual([BigInt(k.since!)])

  await mine(10)
  asked.mockClear()
  head = await client.getBlockNumber()
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toEqual(history)
  expect(asked.mock.calls.map(([a]) => [a.fromBlock, a.toBlock])).toEqual([[head - 9n, head]])

  // a reorganization below what was kept: read everything again from the wallet's first block
  await local.send(wallet.safe, '0x', 1n)
  head = await client.getBlockNumber()
  await flatConfigurations(db, local, k, wallet.owner, head)
  await client.transport.request({ method: 'anvil_reorg', params: [1, []] })
  expect(await client.getBlockNumber()).toBe(head)
  asked.mockClear()
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toEqual(history)
  expect(asked.mock.calls.map(([a]) => a.fromBlock)).toEqual([BigInt(k.since!)])
}, 120_000)

localTest('keeps each registration’s block beside them, also while a long gap is caught up', async () => {
  const { db, local, wallet, mine } = await fixture()
  const { client } = local
  const k = await stored(db)
  const blocks = async () => registrationBlocks(db, local, k, wallet.owner, await client.getBlockNumber())
  const found = await blocks()
  const [granted] = await client.getContractEvents({ address: wallet.owner, abi: OWNER_ABI, eventName: 'Written', args: { stamp: wallet.registration }, fromBlock: 0n, strict: true })
  expect(found.get(wallet.registration)).toBe(granted.blockNumber)
  expect(await flatConfigurations(db, local, k, wallet.owner, await client.getBlockNumber())).toHaveLength(NEW_WALLET_PROFILES.length)
  FLAT_CHAIN_PARAMS[31337].logBlocks = 2n
  await mine(250)
  expect(await blocks()).toEqual(found)

  // a record from before registrations were kept: its dates aren't known, its configurations are
  const key = `flat-configured.v1:${local.chain}:${wallet.owner}`
  const { written, ...old } = (await setting<Record<string, unknown>>(db, key))!
  expect(written).toHaveLength(found.size)
  await writeStrict(db, 'settings', [{ key, value: old }])
  expect(await blocks()).toEqual(new Map())
  expect(await flatConfigurations(db, local, k, wallet.owner, await client.getBlockNumber())).toHaveLength(NEW_WALLET_PROFILES.length)
}, 120_000)

localTest('catches a long gap up over several reads, within the chain\'s cap, and refuses until then', async () => {
  const { db, local, wallet, mine } = await fixture()
  const { client } = local
  const k = await stored(db)
  await flatConfigurations(db, local, k, wallet.owner, await client.getBlockNumber())
  // 2 blocks a request: one read covers 200 blocks
  FLAT_CHAIN_PARAMS[31337].logBlocks = 2n
  await mine(450)
  const head = await client.getBlockNumber()
  const asked = vi.spyOn(client, 'getContractEvents')
  await expect(flatConfigurations(db, local, k, wallet.owner, head)).rejects.toBeInstanceOf(LongReadError)
  await expect(flatConfigurations(db, local, k, wallet.owner, head)).rejects.toBeInstanceOf(LongReadError)
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toHaveLength(NEW_WALLET_PROFILES.length)
  const ranges = asked.mock.calls.map(([a]) => [a.fromBlock!, a.toBlock!] as [bigint, bigint])
  expect(ranges.every(([from, to]) => to - from + 1n <= 2n)).toBe(true)
  // each block read once, in order
  expect(ranges.map(([from]) => from)).toEqual([...ranges.map(([from]) => from)].sort((a, b) => Number(a - b)))
  expect(ranges[0][0]).toBe(head - 449n)
  expect(ranges.at(-1)![1]).toBe(head)
}, 120_000)

localTest('records a payment only once 3 blocks follow it, and shows it included until then', async () => {
  const { db, env, local, wallet, mine, tx, check, pending, paidTo } = await funded()
  FLAT_CHAIN_PARAMS[31337].confirmations = 3n
  // the transaction hash is the answer as soon as the receipt is verified
  const receipt = await flatPayment(env, local, tx())
  expect(receipt.status).toBe('success')
  expect(await paidTo()).toBe(100n)
  const { hash, included } = (await pending())!
  // with the outcome it will record, which the pending screen says (wallet-send.tsx, includedText)
  expect(included).toEqual({ transaction: receipt.transactionHash, block: receipt.blockNumber, status: 'paid' })
  expect(await lastFlatOutcome(db, local.chain, wallet.safe)).toBeUndefined()
  await expect(requireNoPayment(db)).rejects.toThrow('pending payment')
  await expect(check(hash)).rejects.toThrow(`in block ${receipt.blockNumber}, waiting for confirmation`)
  await mine(2)
  await expect(check(hash)).rejects.toBeInstanceOf(FlatWaitingError)
  // a check that waits keeps the hint and its outcome
  expect((await pending())?.included).toEqual(included)

  // an RPC that still has the block but not the transaction is behind: the hint stays
  vi.spyOn(local.client, 'getTransactionReceipt').mockRejectedValueOnce(new TransactionReceiptNotFoundError({ hash: receipt.transactionHash }))
  await expect(check(hash)).rejects.toThrow('did not return the transaction')
  expect((await pending())?.included?.transaction).toBe(receipt.transactionHash)

  await mine(1)
  const reads = vi.spyOn(local.client, 'readContract')
  const head = await local.client.getBlockNumber()
  expect(await check(hash)).toMatchObject({ status: 'paid', hash, transaction: receipt.transactionHash, winner: hash })
  // the included transaction needed no search through old state
  const nonces = reads.mock.calls.filter(([a]) => a.functionName === 'nonce')
  expect(nonces.length).toBeGreaterThan(0)
  expect(nonces.every(([a]) => a.blockNumber === head)).toBe(true)
  expect(await pending()).toBeUndefined()
  expect(await lastFlatOutcome(db, local.chain, wallet.safe)).toMatchObject({ status: 'paid', transaction: receipt.transactionHash })
  // the next payment goes ahead
  FLAT_CHAIN_PARAMS[31337].confirmations = 0n
  await flatPayment(env, local, tx(1n))
  expect(await pending()).toBeUndefined()
}, 120_000)

localTest('a reorganization returns an included payment to pending, never to lost, and only its bytes are sent again', async () => {
  const { env, local, reorg, mine, tx, check, pending, paidTo } = await funded()
  const { client } = local
  FLAT_CHAIN_PARAMS[31337].confirmations = 3n
  const first = await flatPayment(env, local, tx())
  const signed = (await client.getTransaction({ hash: first.transactionHash })).input
  const { hash } = (await pending())!

  // the payment's block is replaced: checking finds it gone, the approval is pending again
  await reorg()
  expect(await paidTo()).toBe(0n)
  await expect(check(hash)).rejects.toThrow('left the chain in a reorganization')
  expect(await pending()).toMatchObject({ hash, included: undefined })

  // "Hold to resend": the same signed bytes, after a new simulation
  const simulate = vi.spyOn(client, 'call')
  const second = await resumeFlatPayment(env, local, undefined, hash)
  expect(simulate).toHaveBeenCalledOnce()
  expect((await client.getTransaction({ hash: second.transactionHash })).input).toBe(signed)
  expect((await pending())?.included?.block).toBe(second.blockNumber)

  // gone again, and resent before any check: the stale hint is dropped, not trusted
  await reorg()
  const third = await resumeFlatPayment(env, local, undefined, hash)
  expect((await client.getTransaction({ hash: third.transactionHash })).input).toBe(signed)
  expect((await pending())?.included?.block).toBe(third.blockNumber)
  await mine(3)
  expect(await check(hash)).toMatchObject({ status: 'paid', transaction: third.transactionHash })
  expect(await pending()).toBeUndefined()
  expect(await paidTo()).toBe(100n)
}, 120_000)

localTest('an RPC without the old state finds the payment by the Safe’s event; without its logs too, it keeps the approval pending and says why', async () => {
  const { env, local, mine, tx, check, pending, paidTo } = await funded()
  const { client } = local
  const requests: Parameters<typeof local.send>[] = []
  const lost = { ...local, send: async (...args: Parameters<typeof local.send>) => {
    requests.push(args)
    throw new Error('no reply')
  } }
  await expect(flatPayment(env, lost, tx())).rejects.toThrow('no reply')
  const { hash } = (await pending())!
  await local.send(...requests[0])
  await mine(5)
  const head = await client.getBlockNumber()
  const real = client.readContract.bind(client)
  const reads = vi.spyOn(client, 'readContract').mockImplementation((async (args: any) => {
    if (args.functionName === 'nonce' && args.blockNumber !== undefined && args.blockNumber < head)
      throw new Error('missing trie node c767b9d1 (path ) state 0xc767b9d1 is not available, not found')
    return real(args)
  }) as any)
  // neither the Safe's events nor its state at past blocks: nothing names the transaction
  const logs = vi.spyOn(client, 'getLogs').mockResolvedValue([])
  await expect(check(hash)).rejects.toBeInstanceOf(HistoryUnavailableError)
  await expect(check(hash)).rejects.toThrow('archive node')
  expect((await pending())?.hash).toBe(hash)
  // with the chain's logs the Safe's own event names it, and no old state is read
  logs.mockRestore()
  reads.mockClear()
  expect(await check(hash)).toMatchObject({ status: 'paid', hash })
  expect(reads.mock.calls.every(([a]: any) => a.functionName !== 'nonce' || a.blockNumber === undefined || a.blockNumber >= head)).toBe(true)
  reads.mockRestore()
  expect(await paidTo()).toBe(100n)
}, 120_000)

localTest('a retired approval is recorded only once the retirement is final', async () => {
  const { env, manager, local, wallet, mine, tx, check, pending } = await funded()
  const refused = { ...local, send: async () => { throw new Error('permanently refused') } }
  await expect(flatPayment(env, refused, tx())).rejects.toThrow('refused')
  const { hash } = (await pending())!
  FLAT_CHAIN_PARAMS[31337].confirmations = 3n
  await retirePendingFlat(env, manager, local, wallet, hash)
  await expect(check(hash)).rejects.toThrow('not in a final block yet')
  expect((await pending())?.hash).toBe(hash)
  await mine(3)
  expect(await check(hash)).toMatchObject({ status: 'retired', hash })
  expect(await pending()).toBeUndefined()
}, 120_000)

localTest('a team Safe older than the wallet reads the bounded window without the wallet’s floor, and marks it incomplete', async () => {
  const { proc, url } = await startFlatLocal()
  onTestFinished(() => { proc.kill() })
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  onTestFinished(async () => {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    vi.restoreAllMocks()
  })
  const local = await connectFlat(url)
  const { client } = local
  // a team Safe created and funded before this wallet existed
  const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
  const made = { singleton: SAFE_141.singletonL2, owners: [randAddress()], threshold: 1, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: '12' }
  await local.send(SAFE_141.factory, encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [made.singleton, initializer(made), 12n] }))
  const team = creationAddress(made, proxyCode)
  const earlier = await local.send(team, '0x', parseEther('0.2'))
  // push the early transfer past the default 10,000-block window, then send another transfer that
  // is still older than the member's wallet yet inside the window
  await client.transport.request({ method: 'anvil_mine', params: [`0x${ACTIVITY_BLOCKS.toString(16)}`] })
  const beforeWallet = await local.send(team, '0x', parseEther('0.3'))
  await client.transport.request({ method: 'anvil_mine', params: ['0x1'] })
  await setupFlat(env, manager, local)
  const wallet = await readFlat(env, local)
  const ownIn = await local.send(wallet.safe, '0x', parseEther('0.1'))
  const since = BigInt((await stored(db)).since!)
  expect(earlier.blockNumber).toBeLessThan(beforeWallet.blockNumber)
  expect(beforeWallet.blockNumber).toBeLessThan(since)

  expect(await flatSafeHistoryStart(db, local, wallet.safe)).toBe(since)
  expect(await flatSafeHistoryStart(db, local, team)).toBeUndefined()

  // team Safe: reads the last 10,000 blocks (finding the transfer before the wallet's first block)
  // and counts as incomplete so Activity shows the "last 10,000 blocks" line
  const teamActivity = await readFlatActivity(db, local, team)
  expect(teamActivity).toMatchObject({ complete: false, blocks: ACTIVITY_BLOCKS })
  expect(teamActivity.entries.map((e) => [e.kind, e.amount?.value, e.hash])).toEqual([
    ['received', parseEther('0.3'), beforeWallet.transactionHash],
  ])

  // wallet's own Safe: still starts at its known first block and counts as complete
  const ownActivity = await readFlatActivity(db, local, wallet.safe)
  expect(ownActivity).toMatchObject({ complete: true, blocks: ACTIVITY_BLOCKS })
  expect(ownActivity.entries.map((e) => [e.kind, e.amount?.value, e.hash])).toEqual([
    ['received', parseEther('0.1'), ownIn.transactionHash],
  ])
}, 120_000)

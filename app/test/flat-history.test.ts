// The flat wallet's history reads on Anvil (#273): from the block the wallet recorded before its
// contracts existed, within the chain's log cap, keeping what is final.

import { existsSync } from 'node:fs'
import { type Hex, parseAbi } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { FLAT_CHAIN_PARAMS } from '../src/lib/flat-chain-params'
import { connectFlat, flatConfigurations, flatHistoryStart, readFlat, setupFlat, stored } from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { LongReadError } from '../src/lib/log-range'
import { directCore, freshDb, wasm } from './flat-helpers'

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
  return { db, env, local, wallet, mine }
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
  const first = { id: manifest.profiles.leanSphincsF.id as Hex, enabled: true }
  let head = await client.getBlockNumber()
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toEqual([first])
  expect(asked.mock.calls.map(([a]) => a.fromBlock)).toEqual([BigInt(k.since!)])

  await mine(10)
  asked.mockClear()
  head = await client.getBlockNumber()
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toEqual([first])
  expect(asked.mock.calls.map(([a]) => [a.fromBlock, a.toBlock])).toEqual([[head - 9n, head]])

  // a reorganization below what was kept: read everything again from the wallet's first block
  await local.send(wallet.safe, '0x', 1n)
  head = await client.getBlockNumber()
  await flatConfigurations(db, local, k, wallet.owner, head)
  await client.transport.request({ method: 'anvil_reorg', params: [1, []] })
  expect(await client.getBlockNumber()).toBe(head)
  asked.mockClear()
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toEqual([first])
  expect(asked.mock.calls.map(([a]) => a.fromBlock)).toEqual([BigInt(k.since!)])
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
  expect(await flatConfigurations(db, local, k, wallet.owner, head)).toHaveLength(1)
  const ranges = asked.mock.calls.map(([a]) => [a.fromBlock!, a.toBlock!] as [bigint, bigint])
  expect(ranges.every(([from, to]) => to - from + 1n <= 2n)).toBe(true)
  // each block read once, in order
  expect(ranges.map(([from]) => from)).toEqual([...ranges.map(([from]) => from)].sort((a, b) => Number(a - b)))
  expect(ranges[0][0]).toBe(head - 449n)
  expect(ranges.at(-1)![1]).toBe(head)
}, 120_000)

// The devices that can pay from a wallet (src/lib/flat-devices.ts): their blocks of rows, and on a
// local chain a wallet with several, one of them removed.
import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import {
  type Address, type Hex, createTestClient, encodeAbiParameters, encodeFunctionData, hexToBytes, http, keccak256, parseAbiParameters, toHex, zeroAddress, zeroHash,
} from 'viem'
import { describe, expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import multicall3 from '../e2e/multicall3.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { MULTICALL3 } from '../src/lib/chains'
import { flatBootstrap } from '../src/lib/flat-bootstrap'
import { flatDeadline } from '../src/lib/flat-deadline'
import { type PayingDevice, REMOVE_REFUSED, freeBlock, paysFrom, readDevices, removeDevice, walletDevices } from '../src/lib/flat-devices'
import { type StatelessRecord, all } from '../src/lib/db'
import { LEAN160_ID } from '../src/lib/flat-lean160'
import { BLOCK_ROWS, DEVICE, DEVICE_BLOCKS, OWNER_ABI, TEAM_ROW, blockRow, browserKeys, connectFlat, context, setupFlat, stored } from '../src/lib/flat-owner'
import { type Core, recordStatelessThen } from '../src/lib/keylog'
import { OwnCallReady, OwnNotSent, ownCallDeadline, ownLocal } from '../src/lib/own-manage'
import { MULTISEND } from '../src/lib/safe'
import { directCore, freshDb, rand, randAddress, wasm } from './flat-helpers'

await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})

const artifacts = existsSync(resolve('../contracts/out/LeanSphincs160Profile.sol/LeanSphincs160Profile.json'))
const localTest = it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')
const F = manifest.profiles.leanSphincsF.id as Hex
const OWNER = randAddress()
const SAFE = randAddress()
const SHARED = randAddress()

type Row = { profile?: Hex; scope?: Address; height?: number; rights?: number }
/** An owner with these live rows, and the rows asked of it. */
function chain(rows: Map<bigint, Row>, ended: Hex[] = []) {
  const asked: bigint[] = []
  const client = {
    getBlockNumber: async () => 7n,
    readContract: async ({ address, functionName, args: [id], blockNumber }: { address: Address; functionName: string; args: readonly [Hex]; blockNumber: bigint }) => {
      expect([address, functionName, blockNumber]).toEqual([OWNER, 'active', 7n])
      return !ended.includes(id)
    },
    multicall: async ({ contracts, blockNumber, allowFailure }: { contracts: { address: Address; functionName: string; args: readonly [bigint] }[]; blockNumber: bigint; allowFailure: boolean }) => {
      expect([blockNumber, allowFailure]).toEqual([7n, false])
      return contracts.map(({ address, functionName, args: [row] }) => {
        expect([address, functionName]).toEqual([OWNER, 'rowAt'])
        asked.push(row)
        const r = rows.get(row)
        if (!r) return { key: { profile: zeroHash, material: zeroHash, scope: zeroAddress, start: 0n, height: 0, rights: 0 }, stamp: zeroHash, era: 0n, epoch: 0n }
        const word = toHex(row, { size: 32 })
        return { key: { profile: LEAN160_ID, material: word, scope: SAFE, start: 0n, height: 0, rights: 24, ...r }, stamp: word, era: 1n, epoch: 0n }
      })
    },
  }
  return { asked, read: () => readDevices({ client, testnet: true } as never, OWNER) }
}
const brief = (devices: PayingDevice[]) => devices.map(d => [d.block, ...d.keys.map(k => k.row - blockRow(d.block))])

describe('the blocks of rows', () => {
  it('the first is where a wallet’s rows were before there were several, and all lie in group 1', () => {
    expect([blockRow(0), blockRow(0) + 2n]).toEqual([DEVICE, TEAM_ROW])
    expect(blockRow(1)).toBe((1n << 64n) + (1n << 32n))
    const last = blockRow(DEVICE_BLOCKS - 1) + BigInt(BLOCK_ROWS - 1)
    expect([DEVICE >> 64n, last >> 64n]).toEqual([1n, 1n])
    expect(blockRow(1) > blockRow(0) + BigInt(BLOCK_ROWS - 1)).toBe(true)
  })
})

describe('the devices of a wallet', () => {
  it('none before its setup; every row of every block is read, once', async () => {
    const c = chain(new Map())
    expect(await c.read()).toEqual([])
    expect([c.asked.length, new Set(c.asked).size, c.asked[0], c.asked.at(-1)]).toEqual([512, 512, DEVICE, blockRow(15) + 31n])
  })

  it('by block, each with every key it holds', async () => {
    const devices = await chain(new Map<bigint, Row>([
      [blockRow(0), { profile: F }], [blockRow(0) + 2n, { profile: F, scope: SHARED, rights: 8 }],
      [blockRow(1), {}],
      [blockRow(2), {}], [blockRow(2) + 1n, { profile: manifest.profiles.d6.id as Hex, height: 2, rights: 8 }],
    ])).read()
    expect(brief(devices)).toEqual([[0, 0n, 2n], [1, 0n], [2, 0n, 1n]])
    const word = (row: bigint) => toHex(row, { size: 32 })
    expect(devices[0].keys).toEqual([
      { row: DEVICE, stamp: word(DEVICE), material: word(DEVICE), type: 'leanSphincsF', safe: SAFE, rights: 24 },
      { row: TEAM_ROW, stamp: word(TEAM_ROW), material: word(TEAM_ROW), type: 'leanSphincsF', safe: SHARED, rights: 8 },
    ])
    expect(devices[1].keys[0].type).toBe('leanSphincs160')
    // a one-time tree has no reusable key's type
    expect(devices[2].keys[1]).not.toHaveProperty('type')
  })

  it('one whose removal isn’t finished stays in the list, and its block isn’t free', async () => {
    // its key for the wallet's own Safe is cleared, a shared Safe's in its last row isn't yet
    const devices = await chain(new Map<bigint, Row>([[blockRow(0), {}], [blockRow(1) + 31n, { scope: SHARED, rights: 8 }]])).read()
    expect(brief(devices)).toEqual([[0, 0n], [1, 31n]])
    expect(devices.map(d => [paysFrom(d, SAFE), paysFrom(d, SHARED)])).toEqual([[true, false], [false, true]])
    expect(freeBlock(devices)).toBe(2)
  })

  it('a key for any Safe pays from this one too; one for messages alone doesn’t', () => {
    const device = (safe: Address, rights: number): PayingDevice => ({ block: 0, keys: [{ row: DEVICE, stamp: zeroHash, material: zeroHash, safe, rights }] })
    expect(paysFrom(device(zeroAddress, 8), SAFE)).toBe(true)
    expect(paysFrom(device(SAFE, 16), SAFE)).toBe(false)
  })

  it('a key whose type was ended pays nowhere; its row stays, so its block isn’t free', async () => {
    const rows = new Map<bigint, Row>([[blockRow(0), {}], [blockRow(1), { profile: F }], [blockRow(2), { profile: F }], [blockRow(2) + 2n, {}]])
    const devices = await chain(rows, [F]).read()
    expect(brief(devices)).toEqual([[0, 0n], [1, 0n], [2, 0n, 2n]])
    expect(devices.map(d => d.keys.map(k => k.ended ?? false))).toEqual([[false], [true], [true, false]])
    expect(devices.map(d => paysFrom(d, SAFE))).toEqual([true, false, true])
    expect(freeBlock(devices)).toBe(3)
  })

  it('a new device takes the first free block, and none once all are taken', () => {
    const all = Array.from({ length: DEVICE_BLOCKS }, (_, block) => ({ block, keys: [] }))
    expect(freeBlock([])).toBe(0)
    expect(freeBlock(all.filter(d => d.block !== 3))).toBe(3)
    expect(freeBlock(all)).toBeUndefined()
  })
})

describe('a local chain', () => {
  localTest('a wallet with a second device, whose keys are then removed one by one', async () => {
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
    })
    const local = await connectFlat(url)
    const { owner, safe, registration } = await setupFlat(env, manager, local)
    const keys = browserKeys(await stored(db))
    const mine = { block: 0, keys: [{ row: DEVICE, stamp: registration, material: keys.publicKey, type: 'leanSphincs160', safe, rights: 24 }] }
    expect(await readDevices(local, owner)).toEqual([mine])

    const root = flatBootstrap(local.chain, owner, F, keys.manager)
    const ctx = context(local.chain, owner, root.plan, 0n, root.stamp)
    const member = { address: owner, abi: OWNER_ABI } as const
    await manager.call('openFlatManager', { seed: hexToBytes(keys.managerSeed!), derivation: keys.managerDerivation, expected: hexToBytes(keys.manager) })
    const blank = { profile: zeroHash, material: zeroHash, scope: zeroAddress, start: 0n, height: 0, rights: 0 }
    /** One edit by the manager: `made`'s key in the row, or none, which clears it. */
    const edit = async (row: bigint, made?: { entropy: Uint8Array; publicKey: Uint8Array; material: Uint8Array; keptNodes: Uint8Array }, scope = safe, rights = 24) => {
      const key = made ? { ...blank, profile: LEAN160_ID, material: toHex(made.material), scope, rights } : blank
      const [head, deadline] = [await local.client.readContract({ ...member, functionName: 'head', args: [row >> 64n] }), await flatDeadline(local.client)]
      const intent = { ctx, body: hexToBytes(encodeAbiParameters(
        parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
        [row, head.digest, head.epoch, head.writes, key.profile, key.material, key.scope, key.start, key.height, key.rights, deadline])) }
      const digest = await env.core.call<Uint8Array>('flatOperationDigest', { ...intent, op: 1 })
      const proof = toHex(await recordStatelessThen(db, env.core, { kind: 'flat', signer: 'member', publicKey: keys.manager }, digest,
        { kind: 'flat-grant', chain: local.chain, detail: safe }, records => manager.call<Uint8Array>('flatSignGrant', { ...intent, op: 1, records })))
      const possession = made ? toHex(await env.core.call<Uint8Array>('flatL160Possession', {
        ...made, ...intent, op: 2, records: await env.core.call<Uint8Array>('flatOperationDigest', { ...intent, op: 2 }),
      })) : '0x'
      await local.send(owner, encodeFunctionData({ ...member, functionName: 'edit', args: [0n, row, key, { deadline, proof }, possession, 0n] }))
    }
    const entropy = rand(32)
    const made = { entropy, ...await env.core.call<{ publicKey: Uint8Array; material: Uint8Array; keptNodes: Uint8Array }>('flatL160Key', { entropy }) }
    const [own, shared] = [blockRow(1), blockRow(1) + 2n]
    await edit(own, made)
    await edit(shared, made, SHARED, 8)
    const [first, second] = await readDevices(local, owner)
    expect(first).toEqual(mine)
    expect(second).toMatchObject({ block: 1, keys: [
      { row: own, material: toHex(made.material), type: 'leanSphincs160', rights: 24 },
      { row: shared, material: toHex(made.material), type: 'leanSphincs160', safe: SHARED, rights: 8 },
    ] })

    // as the wallet lists them: which is this browser's, when each was added, and a check code each
    const seen = vi.spyOn(globalThis, 'fetch')
    const logs = () => seen.mock.calls.filter(([, init]) => String(init?.body).includes('"eth_getLogs"')).length
    const list = await walletDevices(env, local)
    expect(list).toMatchObject({ chain: local.chain, safe, devices: [{ ...first, mine: true }, { ...second, mine: false }] })
    expect(list).not.toHaveProperty('holder')
    const [a, b] = list.devices
    expect([a.code, b.code].map(c => c.split(' ').length)).toEqual([8, 8])
    expect(a.code).not.toBe(b.code)
    for (const { added } of list.devices) expect(Math.abs(added! - Date.now() / 1000)).toBeLessThan(600)
    // dates once found are kept
    const before = logs()
    expect(before).toBeGreaterThan(0)
    expect(await walletDevices(env, local)).toEqual(list)
    expect(logs()).toBe(before)

    // The contract counts a key that is in none of the places read, and one that is gone no more.
    expect(list.others).toEqual({ guardian: false, unknown: 0 })
    const elsewhere = (9n << 64n) + 5n
    await edit(elsewhere, made)
    expect((await walletDevices(env, local))).toEqual({ ...list, others: { guardian: false, unknown: 1 } })
    await edit(elsewhere)
    expect((await walletDevices(env, local)).others.unknown).toBe(0)

    await edit(own)
    const half = await readDevices(local, owner)
    expect(half).toEqual([mine, { block: 1, keys: [second.keys[1]] }])
    expect(paysFrom(half[1], safe)).toBe(false)
    await edit(shared)
    expect(await readDevices(local, owner)).toEqual([mine])
    // as on a test network, through Multicall3
    expect([multicall3.address, multicall3.codeHash]).toEqual([MULTICALL3, keccak256(multicall3.code as Hex)])
    await createTestClient({ mode: 'anvil', transport: http(url) }).setCode({ address: MULTICALL3, bytecode: multicall3.code as Hex })
    seen.mockClear()
    expect(await readDevices({ client: local.client, testnet: true }, owner)).toEqual([mine])
    expect(seen.mock.calls.filter(([, init]) => String(init?.body).includes('"eth_call"'))).toHaveLength(3)
    seen.mockRestore()
    // the same key in the same row again is another registration: what it signed before stays dead
    await edit(own, made)
    const again = (await readDevices(local, owner))[1].keys[0]
    expect([again.material, again.stamp === second.keys[0].stamp]).toEqual([second.keys[0].material, false])

    // The wallet removes it, by now with five keys: at most four in a round.
    for (const at of [2n, 3n, 4n, 31n]) await edit(blockRow(1) + at, made, randAddress(), 8)
    const [here, device] = await readDevices(local, owner)
    expect(brief([device])).toEqual([[1, 0n, 2n, 3n, 4n, 31n]])
    const removals = async () => (await all<StatelessRecord>(db, 'stateless')).filter(r => r.kind === 'flat-remove').length
    const steps: string[] = []
    const remove = (d: PayingDevice, to = local) => removeDevice(env, manager, to, d, label => steps.push(label))
    // not this browser's own, and not one whose keys aren't those shown
    await expect(remove(here)).rejects.toThrow(REMOVE_REFUSED.mine)
    await expect(remove({ block: 1, keys: device.keys.slice(0, 4) })).rejects.toThrow(REMOVE_REFUSED.changed)
    expect([await removals(), steps]).toEqual([0, []])

    // Nothing sent: the same four proofs serve the next try.
    /** The chain, whose sends fail after the first `n`. */
    const stops = (n: number) => ({ ...local, send: async (...args: Parameters<typeof local.send>) => {
      if (n-- <= 0) throw new Error('Stopped.')
      return local.send(...args)
    } })
    await expect(remove(device, stops(0))).rejects.toThrow('Stopped.')
    expect(await removals()).toBe(4)
    // Stopped after two: the wallet's own Safe is first out of its reach, and the list still has it.
    await expect(remove(device, stops(2))).rejects.toThrow('Stopped.')
    expect(await removals()).toBe(4)
    const left = (await walletDevices(env, local)).devices[1]
    expect(brief([left])).toEqual([[1, 3n, 4n, 31n]])
    expect(paysFrom(left, safe)).toBe(false)
    // Asked again from the list that was open before, it goes on with the three left.
    await remove(device)
    expect(await removals()).toBe(7)
    expect(await readDevices(local, owner)).toEqual([mine])
    // Done already: nothing is signed or sent.
    steps.length = 0
    await remove(device, stops(0))
    expect([await removals(), steps]).toEqual([7, []])
    // five at once, in two rounds
    for (const at of [0n, 2n, 3n, 4n, 31n]) await edit(blockRow(1) + at, made, at ? randAddress() : safe, at ? 8 : 24)
    await remove((await readDevices(local, owner))[1])
    expect(await removals()).toBe(12)
    expect(steps).toEqual(['Signing the removal', 'Removing the device', 'Signing the removal', 'Removing the device'])
    expect(await readDevices(local, owner)).toEqual([mine])

    // For the person's own account (lib/own-manage.ts): five keys are two calls, four of them as one
    // batch. Each is handed out, not sent, and a look at the chain signs nothing.
    for (const at of [0n, 2n, 3n, 4n, 31n]) await edit(blockRow(1) + at, made, at ? randAddress() : safe, at ? 8 : 24)
    const five = (await readDevices(local, owner))[1]
    const idle: Core = { call: async () => { throw new Error('asked to sign') } }
    const handed = (flow: Promise<unknown>) => flow.then(() => { throw new Error('The flow ended without a call.') }, (e: unknown) => {
      if (!(e instanceof OwnCallReady)) throw e
      return e.call
    })
    const [mineToSend, look] = [ownLocal(local), ownLocal(local, true)]
    const batch = await handed(removeDevice(env, manager, mineToSend, five))
    expect(await removals()).toBe(16)
    expect(batch.to).toBe(MULTISEND.address)
    expect(brief([(await readDevices(local, owner))[1]])).toEqual([[1, 0n, 2n, 3n, 4n, 31n]])
    expect(await handed(removeDevice(env, idle, look, five))).toEqual(batch)
    // an ordinary account sends the batch: four keys are gone, and the look says that more is left
    await local.send(batch.to, batch.data)
    expect(brief([(await readDevices(local, owner))[1]])).toEqual([[1, 31n]])
    const more = await removeDevice(env, idle, look, five).catch((e: unknown) => e)
    expect(more).toBeInstanceOf(OwnNotSent)
    expect((more as OwnNotSent).moved).toBe(true)
    expect(await removals()).toBe(16)
    // the last key: one call of the signer contract itself
    const last = await handed(removeDevice(env, manager, mineToSend, five))
    expect([await removals(), last.to]).toEqual([17, owner])
    expect(ownCallDeadline(batch) <= ownCallDeadline(last)).toBe(true)
    await local.send(last.to, last.data)
    await removeDevice(env, idle, look, five)
    expect(await readDevices(local, owner)).toEqual([mine])
  }, 120_000)
})

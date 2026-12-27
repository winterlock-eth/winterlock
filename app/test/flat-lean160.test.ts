// The experimental leanSPHINCS:160-v1 profile (src/lib/flat-lean160.ts): its listing, its pins,
// and on a local chain its two contracts and a manager's `configure` that admits it. No key of
// the profile signs here.
import { existsSync, readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import {
  type Hex, encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes, keccak256, pad, parseAbiParameters, parseEventLogs, stringToHex, toHex,
} from 'viem'
import { describe, expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import listing from '../../contracts/flat-leansphincs-160.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { flatBootstrap } from '../src/lib/flat-bootstrap'
import { D6_ABI } from '../src/lib/flat-d6'
import { flatDeadline } from '../src/lib/flat-deadline'
import { LEAN160_ID, LEAN160_PINS, LEAN160_PROFILE, LEAN160_PROOF_BYTES, TESTNET_PINS_160 } from '../src/lib/flat-lean160'
import { TESTNET_PINS, checkTestnetCode, codeHashProbe } from '../src/lib/flat-networks'
import { OWNER_ABI, browserKeys, checkedCode, connectFlat, context, readFlat, setupFlat, stored } from '../src/lib/flat-owner'
import { type Core, recordStatelessThen } from '../src/lib/keylog'
import { directCore, freshDb, wasm } from './flat-helpers'

const artifacts = existsSync(resolve('../contracts/out/LeanSphincs160Profile.sol/LeanSphincs160Profile.json'))
const localTest = it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')
const CONFIGURED_ABI = [{ type: 'event', name: 'Configured', inputs: [{ name: 'id', type: 'bytes32', indexed: true }, { name: 'enabled', type: 'bool' }] }] as const

describe('the listing', () => {
  it('names a stored profile of its own, whose id is the hash of what configure takes', () => {
    const p = LEAN160_PROFILE
    expect(LEAN160_ID).toBe(keccak256(encodeAbiParameters(
      parseAbiParameters('bytes32,address,bytes32,address,bytes32,bytes32,bool'),
      [keccak256(stringToHex('Winterlock.profile.v1')), p.adapter, p.runtime, p.dependency, p.dependencyRuntime, p.parameters, p.oneTime],
    )))
    expect(Object.values(manifest.profiles).map(x => x.id)).not.toContain(LEAN160_ID)
    expect(p.oneTime).toBe(false)
    expect(LEAN160_PROOF_BYTES).toBe(6_812)
  })

  it('points the profile at the two contracts it lists, and the verifier at the vendored bytes', () => {
    const { LeanSphincs: verifier, LeanSphincs160Profile: adapter } = listing.contracts
    expect([LEAN160_PROFILE.adapter, LEAN160_PROFILE.runtime]).toEqual([getAddress(adapter.address), adapter.runtimeKeccak256])
    expect([LEAN160_PROFILE.dependency, LEAN160_PROFILE.dependencyRuntime]).toEqual([getAddress(verifier.address), verifier.runtimeKeccak256])
    const vendored = (path: string) => `0x${readFileSync(new URL(`../../contracts/${path}`, import.meta.url), 'utf8').trim()}` as Hex
    expect(keccak256(vendored(verifier.runtime))).toBe(verifier.runtimeKeccak256)
    expect(keccak256(vendored(verifier.source))).toBe(verifier.creationCodeKeccak256)
  })
})

describe('pinned code', () => {
  it('leaves the built-in wallet’s pins as they are, and adds the two for a wallet with the profile', async () => {
    expect(LEAN160_PINS.map(p => p.name)).toEqual(['LeanSphincs', 'LeanSphincs160Profile'])
    for (const p of LEAN160_PINS) expect(TESTNET_PINS.some(x => x.address === p.address)).toBe(false)
    expect(TESTNET_PINS).toHaveLength(12)
    expect(TESTNET_PINS_160).toEqual([...TESTNET_PINS, ...LEAN160_PINS])

    const answer = (hashes: readonly Hex[]) => `0x${[pad(toHex(84532)), ...hashes].map(h => h.slice(2)).join('')}` as Hex
    const asked: Hex[] = []
    const node = (hashes: readonly Hex[]) => ({ call: async ({ data }: { data: Hex }) => (asked.push(data), { data: answer(hashes) }) })
    const good = TESTNET_PINS_160.map(p => p.codeHash)
    await checkTestnetCode(node(good), 84532, TESTNET_PINS_160)
    await checkTestnetCode(node(good.slice(0, 12)), 84532)
    expect(asked).toEqual([codeHashProbe(TESTNET_PINS_160.map(p => p.address)), codeHashProbe(TESTNET_PINS.map(p => p.address))])
    // a network without the adapter: the built-in wallet goes on, a wallet with the profile doesn't
    const without = [...good.slice(0, 13), keccak256('0x')]
    await expect(checkTestnetCode(node(without), 84532, TESTNET_PINS_160)).rejects.toThrow(
      `Base Sepolia doesn’t have the expected LeanSphincs160Profile at ${LEAN160_PINS[1].address}. The wallet won’t sign or send there.`)
    await expect(checkTestnetCode(node(good.slice(0, 12)), 84532, TESTNET_PINS_160)).rejects.toThrow('answered the code check wrongly')
  })
})

describe('a local chain', () => {
  localTest('holds the verifier and the adapter, and the wallet’s manager admits the profile', async () => {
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
    for (const p of LEAN160_PINS) await checkedCode(local, p.address, p.codeHash)

    const wallet = await setupFlat(env, manager, local)
    const { owner } = wallet
    const { chain, client } = local
    const active = () => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'active', args: [LEAN160_ID] })
    expect(await active()).toBe(false)

    // The manager signs `configure` for the profile, as it does for the one-time tree's (flat-d6.ts).
    const keys = browserKeys(await stored(db))
    const root = flatBootstrap(chain, owner, manifest.profiles.leanSphincsF.id as Hex, keys.manager)
    const deadline = await flatDeadline(client)
    const intent = {
      ctx: context(chain, owner, root.plan, 0n, root.stamp), op: 0,
      body: hexToBytes(encodeAbiParameters(parseAbiParameters('bytes32,bool,uint64'), [LEAN160_ID, true, deadline])),
    }
    const digest = await env.core.call<Uint8Array>('flatOperationDigest', intent)
    expect(toHex(digest)).toBe(await client.readContract({ address: owner, abi: D6_ABI, functionName: 'configureDigest', args: [0n, LEAN160_ID, true, deadline] }))
    await manager.call('openFlatManager', { seed: hexToBytes(keys.managerSeed), derivation: keys.managerDerivation, expected: hexToBytes(keys.manager) })
    const proof = toHex(await recordStatelessThen(db, env.core, { kind: 'flat', signer: 'member', publicKey: keys.manager }, digest,
      { kind: 'flat-configure', chain, detail: wallet.safe }, records => manager.call<Uint8Array>('flatSignConfigure', { ...intent, records })))
    const configure = (profile: typeof LEAN160_PROFILE) => encodeFunctionData({
      abi: D6_ABI, functionName: 'configure', args: [0n, profile, true, { deadline, proof }, 0n],
    })

    // A profile that isn't the listed one has another id: the manager's proof doesn't admit it.
    await expect(local.send(owner, configure({ ...LEAN160_PROFILE, parameters: pad('0x01') }))).rejects.toThrow()
    expect(await active()).toBe(false)

    const receipt = await local.send(owner, configure(LEAN160_PROFILE))
    expect(parseEventLogs({ abi: CONFIGURED_ABI, logs: receipt.logs }).map(l => l.args)).toEqual([{ id: LEAN160_ID, enabled: true }])
    expect(await active()).toBe(true)
    // The wallet's own key and Safe are as before.
    expect(await readFlat(env, local)).toMatchObject({ owner, safe: wallet.safe, registration: wallet.registration })
  })
})

// The experimental leanSPHINCS:160-v1 profile (src/lib/flat-lean160.ts): its listing, its pins,
// the device worker's calls for a key of it, and on a local chain its two contracts, a manager's
// `configure` that admits it and a grant to a key of it that this browser's core made.
import { existsSync, readFileSync } from 'node:fs'
import { resolve } from 'node:path'
import {
  type Hex, createTestClient, encodeAbiParameters, encodeFunctionData, getAddress, hexToBytes, http, keccak256, pad, parseAbiParameters, parseEventLogs, stringToHex, toHex,
} from 'viem'
import { describe, expect, it, onTestFinished, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import listing from '../../contracts/flat-leansphincs-160.json'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { flatBootstrap } from '../src/lib/flat-bootstrap'
import { D6_ABI } from '../src/lib/flat-d6'
import { flatDeadline } from '../src/lib/flat-deadline'
import {
  LEAN160_ID, LEAN160_PINS, LEAN160_PROFILE, LEAN160_PROOF_BYTES, LEAN160_PUBLIC_KEY_BYTES, TESTNET_PINS_160,
} from '../src/lib/flat-lean160'
import { TESTNET_PINS, checkTestnetCode, codeHashProbe } from '../src/lib/flat-networks'
import { OWNER_ABI, TEAM_ROW, browserKeys, checkedCode, connectFlat, context, readFlat, setupFlat, stored } from '../src/lib/flat-owner'
import { type Core, recordStatelessThen } from '../src/lib/keylog'
import { directCore, freshDb, rand, randAddress, wasm } from './flat-helpers'

// The local browser wallet's build: Safe's code pinned from the local artifacts (scripts/wallet-local.ts).
await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})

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

describe('the device worker’s key', () => {
  const core = directCore()
  const word = (n: number) => pad(toHex(n), { size: 32 })
  const ctx = hexToBytes(`0x${[word(31337), word(1), toHex(rand(32)), word(1 << 16), toHex(rand(32))].map(h => h.slice(2)).join('')}`)
  type Made = { publicKey: Uint8Array; material: Uint8Array; keptNodes: Uint8Array }
  const make = async (entropy: Uint8Array) => ({ entropy, ...await core.call<Made>('flatL160Key', { entropy }) })
  /** A possession body: the edit's words, with the key's material as its sixth. */
  const possession = (material: Uint8Array) => hexToBytes(`0x${[
    word(1), word(0), word(0), word(0), LEAN160_ID, toHex(material), word(0), word(0), word(0), word(8), word(1_900_000_000),
  ].map(h => h.slice(2)).join('')}`)

  it('is made of 32 bytes of its own, and is named by the hash of its public key', async () => {
    const k = await make(Uint8Array.from({ length: 32 }, (_, i) => i))
    expect([k.publicKey.length, k.material.length, k.keptNodes.length]).toEqual([LEAN160_PUBLIC_KEY_BYTES, 32, 10_240])
    expect(toHex(k.material)).toBe(keccak256(k.publicKey))
    expect(await make(k.entropy)).toEqual(k)
    expect(toHex((await make(rand(32))).publicKey)).not.toBe(toHex(k.publicKey))
    await expect(core.call('flatL160Key', { entropy: k.entropy.slice(1) })).rejects.toThrow('expected 32 bytes')
  })

  it('has a check code of eight words, the same as on a phone and a board', async () => {
    const { cases } = JSON.parse(readFileSync(new URL('../../core/tests/vectors/key_check_code.json', import.meta.url), 'utf8'))
    expect(cases).toHaveLength(12)
    for (const c of cases) expect(await core.call('flatL160CheckCode', { material: hexToBytes(`0x${c.material}`) })).toBe(c.words)
    await expect(core.call('flatL160CheckCode', { material: new Uint8Array(40) })).rejects.toThrow('expected 32 bytes')
  })

  it('signs only what its records hold last, and its proof is the public key and the signature', async () => {
    const k = await make(rand(32))
    const { entropy, publicKey, keptNodes } = k
    const body = possession(k.material)
    const intent = { ctx, op: 2, body }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    const sign = (records: Uint8Array, change: object = {}) =>
      core.call<Uint8Array>('flatL160Possession', { entropy, publicKey, keptNodes, ...intent, records, ...change })
    // not on record yet: the step says to record first, and nothing signs
    expect(await core.call('flatL160Step', { records: new Uint8Array(), digest })).toBe(1)
    await expect(sign(new Uint8Array())).rejects.toThrow()
    expect(await core.call('flatL160Step', { records: digest, digest })).toBe(2)
    const proof = await sign(digest)
    expect(proof.length).toBe(LEAN160_PROOF_BYTES)
    expect(toHex(proof.subarray(0, LEAN160_PUBLIC_KEY_BYTES))).toBe(toHex(publicKey))
    const verify = (a: object) => core.call<boolean>('flatL160Verify', { publicKey, digest, proof, ...a })
    expect(await verify({})).toBe(true)
    expect(await verify({ digest: rand(32) })).toBe(false)
    expect(await verify({ proof: Uint8Array.from(proof, (b, i) => i === proof.length - 1 ? b ^ 1 : b) })).toBe(false)
    expect(await verify({ publicKey: (await make(rand(32))).publicKey })).toBe(false)
    // the same request again gives the same bytes and takes no further record
    expect(toHex(await sign(digest))).toBe(toHex(proof))

    // only possession, only this key, only with its own nodes and entropy
    await expect(sign(digest, { op: 1 })).rejects.toThrow('Expected a possession request.')
    await expect(sign(digest, { entropy: rand(32) })).rejects.toThrow('different public key')
    await expect(sign(digest, { keptNodes: Uint8Array.from(keptNodes, (b, i) => i === 0 ? b ^ 1 : b) })).rejects.toThrow('different public key')
    const other = possession(rand(32))
    const otherDigest = await core.call<Uint8Array>('flatOperationDigest', { ctx, op: 2, body: other })
    await expect(sign(otherDigest, { body: other })).rejects.toThrow()

    // a vote: the Safe's envelope, which ends with the proof
    const vote = { ctx, safe: hexToBytes(randAddress()), message: true, payload: rand(48) }
    const voteDigest = await core.call<Uint8Array>('flatVoteDigest', vote)
    const records = hexToBytes(`0x${toHex(digest).slice(2)}${toHex(voteDigest).slice(2)}`)
    expect(await core.call('flatL160Step', { records: digest, digest: voteDigest })).toBe(1)
    const envelope = await core.call<Uint8Array>('flatL160Vote', { entropy, publicKey, keptNodes, ...vote, records })
    expect(await verify({ digest: voteDigest, proof: envelope.slice(-LEAN160_PROOF_BYTES) })).toBe(true)
    // the possession's digest is no longer the last on record
    await expect(sign(records)).rejects.toThrow()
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

    // A wallet with a leanSPHINCS-f payment key: its member allows the profile only when asked.
    const wallet = await setupFlat(env, manager, local, undefined, 'leanSphincsF')
    expect((await readFlat(env, local)).verifiedQuorum).toBe(true)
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
    // The wallet's own key and Safe are as before. Its payment key is a leanSPHINCS-f one. The one
    // profile more is what another device's key needs, so the wallet stays verified, while that
    // profile's contracts have the pinned code.
    const after = await readFlat(env, local)
    expect(after).toMatchObject({ owner, safe: wallet.safe, registration: wallet.registration, verifiedQuorum: true })
    const [{ address }] = LEAN160_PINS
    const code = (await client.getCode({ address }))!
    const setCode = (bytecode: Hex) => createTestClient({ mode: 'anvil', transport: http(url) }).setCode({ address, bytecode })
    await setCode('0x00')
    expect((await readFlat(env, local)).verifiedQuorum).toBeUndefined()
    await setCode(code)
    expect((await readFlat(env, local)).verifiedQuorum).toBe(true)

    // A key of the profile that this browser's core made, granted by the manager at a row of a
    // shared Safe's payment key: the member checks the manager's grant and the key's possession.
    const entropy = rand(32)
    const made = await env.core.call<{ publicKey: Uint8Array; material: Uint8Array; keptNodes: Uint8Array }>('flatL160Key', { entropy })
    const key = { profile: LEAN160_ID, material: toHex(made.material), scope: randAddress(), start: 0n, height: 0, rights: 8 }
    const member = { address: owner, abi: OWNER_ABI } as const
    const head = await client.readContract({ ...member, functionName: 'head', args: [1n] })
    const until = await flatDeadline(client)
    const edit = {
      ctx: intent.ctx,
      body: hexToBytes(encodeAbiParameters(
        parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
        [TEAM_ROW, head.digest, head.epoch, head.writes, key.profile, key.material, key.scope, key.start, key.height, key.rights, until],
      )),
    }
    const statement = async (possession: boolean) => {
      const d = await env.core.call<Uint8Array>('flatOperationDigest', { ...edit, op: possession ? 2 : 1 })
      expect(toHex(d)).toBe(await client.readContract({ ...member, functionName: 'editDigest', args: [0n, TEAM_ROW, key, possession, until] }))
      return d
    }
    const grant = toHex(await recordStatelessThen(db, env.core, { kind: 'flat', signer: 'member', publicKey: keys.manager }, await statement(false),
      { kind: 'flat-grant', chain, detail: key.scope }, records => manager.call<Uint8Array>('flatSignGrant', { ...edit, op: 1, records })))
    const possessed = await statement(true)
    expect(await env.core.call('flatL160Step', { records: new Uint8Array(), digest: possessed })).toBe(1)
    const possession = await env.core.call<Uint8Array>('flatL160Possession', {
      entropy, publicKey: made.publicKey, keptNodes: made.keptNodes, ...edit, op: 2, records: possessed,
    })
    const install = (proof: Uint8Array) => local.send(owner, encodeFunctionData({
      abi: OWNER_ABI, functionName: 'edit', args: [0n, TEAM_ROW, key, { deadline: until, proof: grant }, toHex(proof), 0n],
    }))
    await expect(install(Uint8Array.from(possession, (b, i) => i === possession.length - 1 ? b ^ 1 : b))).rejects.toThrow()
    await install(possession)
    expect((await client.readContract({ ...member, functionName: 'rowAt', args: [TEAM_ROW] })).key).toEqual(key)
  })
})

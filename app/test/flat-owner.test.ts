import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Address, type Hex, InvalidInputRpcError, ResourceNotFoundRpcError, getAddress, keccak256, parseAbi, toHex, zeroHash } from 'viem'
import { afterEach, expect, it, vi } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { flatMember, flatMemberRuntime } from '../src/lib/flat-address'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { browserWallet } from '../src/lib/browser-profile'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { EVM } from '../src/lib/derivation'
import { LEAN160_ID, LEAN160_PROOF_BYTES } from '../src/lib/flat-lean160'
import {
  DEVICE, type Local, OWNER_ABI, SHOWN_TRIES, SHOWN_WAIT_MS, checkedMember, connectFlat, flatMessage, flatPayment, readFlat,
  readSafe, replaceFlatDevice, setupFlat, stored, whenShown,
} from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, batchCalls, multiSendData, safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
import { directCore, freshDb, TEST_PASSWORD, wasm } from './flat-helpers'

it('predicts the frozen CREATE2 member fixture and refuses invalid keys', () => {
  const { material, address } = manifest.member.example
  const result = flatMember(material as Hex)
  expect(result.owner).toBe(address)
  expect(result.data).toBe(manifest.member.salt + manifest.member.initCodePrefix.slice(2) + material.slice(2))
  expect(() => flatMember('0x01')).toThrow()
  expect(() => flatMember(zeroHash)).toThrow()
})

it('only connects the test sponsor to loopback', async () => {
  await expect(connectFlat('https://example.com')).rejects.toThrow('local Anvil')
})

afterEach(() => {
  vi.useRealTimers()
})

/** A network's endpoint whose nodes answer the member's code in turn: `answers`, then the last
 * again; each read observes the next block first, as live() does. */
function endpoint(answers: (Hex | undefined | Error)[], testnet = true, chain = testnet ? 11155111 : 31337) {
  const { material, address } = manifest.member.example
  let block = 100n
  const getCode = vi.fn(async (_: { address: Address; blockNumber?: bigint }) => {
    const answer = answers.length > 1 ? answers.shift() : answers[0]
    if (answer instanceof Error) throw answer
    return answer
  })
  const local = { chain, testnet, client: { getCode, getBlockNumber: async () => block++ } } as unknown as Local
  const read = () => whenShown(local, async () => checkedMember(local, getAddress(address), material as Hex, await local.client.getBlockNumber()))
  return { getCode, read }
}

it('reads the wallet’s contract again, at a newer block, until a test network’s endpoint shows it', async () => {
  vi.useFakeTimers()
  const behind = new ResourceNotFoundRpcError(new Error('block not found: 0x66'))
  const code = flatMemberRuntime(manifest.member.example.material as Hex)
  const { getCode, read } = endpoint([undefined, behind, undefined, code])
  const done = read()
  await vi.advanceTimersByTimeAsync(3 * SHOWN_WAIT_MS)
  await expect(done).resolves.toBeUndefined()
  expect(getCode.mock.calls.map(([a]) => a.blockNumber)).toEqual([100n, 101n, 102n, 103n])
})

it('handles Arbitrum Sepolia’s -32000 "unsupported block number" in whenShown', async () => {
  vi.useFakeTimers()
  const arbLag = () => new InvalidInputRpcError(new Error('unsupported block number'))
  const code = flatMemberRuntime(manifest.member.example.material as Hex)
  const recovers = endpoint([arbLag(), undefined, code], true, 421614)
  const ok = recovers.read()
  await vi.advanceTimersByTimeAsync(2 * SHOWN_WAIT_MS)
  await expect(ok).resolves.toBeUndefined()
  expect(recovers.getCode.mock.calls.map(([a]) => a.blockNumber)).toEqual([100n, 101n, 102n])

  const stuck = endpoint([arbLag()], true, 421614)
  const refused = expect(stuck.read()).rejects.toThrow('Arbitrum Sepolia’s endpoint doesn’t show the wallet’s contract yet. Try again in a moment.')
  await vi.advanceTimersByTimeAsync((SHOWN_TRIES - 1) * SHOWN_WAIT_MS)
  await refused
  expect(stuck.getCode).toHaveBeenCalledTimes(SHOWN_TRIES)
})

it('refuses wrong code at once, and says so when the endpoint never shows the contract', async () => {
  vi.useFakeTimers()
  const other = endpoint([flatMemberRuntime(keccak256(toHex('another manager')))])
  await expect(other.read()).rejects.toThrow(`Unexpected flat contract code at ${manifest.member.example.address}.`)
  expect(other.getCode).toHaveBeenCalledTimes(1)
  const never = endpoint([undefined])
  const refused = expect(never.read()).rejects.toThrow('Sepolia’s endpoint doesn’t show the wallet’s contract yet. Try again in a moment.')
  await vi.advanceTimersByTimeAsync(SHOWN_TRIES * SHOWN_WAIT_MS)
  await refused
  expect(never.getCode).toHaveBeenCalledTimes(SHOWN_TRIES)
  // a local chain's node is the relayer's own: no code there is never a lag
  const local = endpoint([undefined], false)
  await expect(local.read()).rejects.toThrow(`Unexpected flat contract code at ${manifest.member.example.address}.`)
  expect(local.getCode).toHaveBeenCalledTimes(1)
  if (browserWallet) {
    const getCode = vi.fn(async () => undefined)
    const getStorageAt = vi.fn(async () => zeroHash)
    const localSafe = { chain: 31337, testnet: false, client: { getCode, getStorageAt } } as unknown as Local
    await expect(readSafe(localSafe, getAddress('0x0000000000000000000000000000000000000002'), getAddress(manifest.member.example.address), 100n))
      .rejects.toThrow('The local Safe proxy or singleton changed.')
    expect(getCode).toHaveBeenCalledTimes(1)
  }
})

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
// Once with a leanSPHINCS-f payment key, and once with one of the leanSPHINCS:160-v1 type, which
// the manager allows in the member in the setup's own transaction.
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1').each([
  ['leanSphincsF', manifest.profiles.leanSphincsF.id, 4_660],
  ['leanSphincs160', LEAN160_ID, LEAN160_PROOF_BYTES],
] as const)('installs a scoped key, signs an ERC-1271 message and executes a Safe payment on Anvil (%s)', async (type, profile, proofBytes) => {
  const lean = type === 'leanSphincs160'
  const allowed = lean ? ['flat-configure' as const] : []
  const { proc, url } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  expect(() => session.flatSignRetire({ op: 1 }, () => {})).toThrow('retirement request')
  const member: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  try {
    const local = await connectFlat(url)
    const { client } = local
    const state = await setupFlat(env, member, local, undefined, type)
    expect(state.nonce).toBe(0n)
    expect(state.registration).not.toBe(zeroHash)
    const raw = await get<Record<string, unknown>>(db, 'settings', 'flat-owner.v1')
    expect(raw?.sealed).toBeDefined()
    expect(raw?.value).toBeUndefined()
    expect((await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)).toEqual([...allowed, 'flat-grant', 'flat-possession'])
    // The key's row names its type's profile, and the member allows the 160 profile only for such a key.
    const member160 = { address: state.owner, abi: OWNER_ABI } as const
    const row = await client.readContract({ ...member160, functionName: 'rowAt', args: [DEVICE] })
    expect(row.key).toMatchObject({ profile, scope: state.safe, rights: 24 })
    expect(await client.readContract({ ...member160, functionName: 'active', args: [LEAN160_ID] })).toBe(lean)
    // Its signatures are on record under the key's material, as its row holds it.
    expect((await all<StatelessRecord>(db, 'stateless')).at(-1)).toMatchObject({ signer: 'device', key: row.key.material })
    // A one-time tree made of the key's bytes takes the same path for either type (flat-tree.ts).
    expect(await stored(db)).toMatchObject({ publicKey: row.key.material, deviceDerivation: EVM, managerDerivation: EVM })
    expect(await setupFlat(env, member, local)).toEqual(state)
    await lock(db)
    await expect(readFlat(env, local)).rejects.toThrow(/locked/)
    await unlock(db, TEST_PASSWORD)
    expect(await readFlat(env, local)).toEqual(state)
    await member.call('forget')
    await env.core.call('forgetKeys')
    const message = keccak256(toHex('Flat owner'))
    const sig = await flatMessage(env, local, message)
    expect(sig).toMatch(/^0x/)
    // the Safe's contract signature of a message's vote: 97 bytes, the vote's 4 words, the key's proof
    expect((sig.length - 2) / 2).toBe(97 + 4 * 32 + proofBytes)
    expect(await flatMessage(env, local, message)).toEqual(sig)
    const to = getAddress('0x0000000000000000000000000000000000005678')
    await local.send(state.safe, '0x', 55n)
    const tx = safeTx({ to, nonce: 0n, value: 42n })
    const before = await client.getBalance({ address: to })
    const receipt = await flatPayment(env, local, tx)
    expect(receipt.status).toBe('success')
    expect(await client.getBalance({ address: to })).toBe(before + 42n)
    await expect(flatPayment(env, local, { ...tx, nonce: 1n, value: 1n, operation: 1 })).rejects.toThrow(/direct local/)
    await expect(flatPayment(env, local, { ...tx, nonce: 1n })).rejects.toThrow(/Insufficient/)
    expect(await readFlat(env, local)).toEqual({ ...state, nonce: 1n, balance: 13n })
    await expect(flatPayment(env, local, tx)).rejects.toThrow(/nonce changed/)
    expect((await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)).toEqual([...allowed, 'flat-grant', 'flat-possession', 'message', 'flat-payment'])
    const beforeSwap = await readFlat(env, local)
    const head = () => client.readContract({ address: state.owner, abi: OWNER_ABI, functionName: 'head', args: [1n] })
    const group = await head()
    expect(group).toMatchObject({ epoch: 0n, writes: 1n })
    const lostReceipt = { ...local, send: async (...args: Parameters<typeof local.send>) => {
      const [to, data] = args
      expect(to).toBe(MULTISEND.address)
      const calls = batchCalls(safeTx({ to, data, operation: 1, nonce: 0n }))!
      expect(calls.map(c => c.to)).toEqual([state.owner, state.owner])
      // A broken replacement call must roll the entire retirement back.
      await expect(local.send(to, multiSendData([calls[0], calls[0]]))).rejects.toThrow()
      expect(await head()).toEqual(group)
      await local.send(...args)
      throw new Error('lost receipt')
    } }
    await expect(replaceFlatDevice(env, member, lostReceipt, beforeSwap)).rejects.toThrow('lost receipt')
    await expect(flatMessage(env, local, message)).rejects.toThrow('finish device replacement')
    await lock(db)
    await unlock(db, TEST_PASSWORD)
    const after = await setupFlat(env, member, local)
    expect(after.registration).not.toBe(beforeSwap.registration)
    expect(await head()).toMatchObject({ epoch: 1n, writes: 1n })
    expect((await all<StatelessRecord>(db, 'stateless')).slice(-3).map(r => r.kind))
      .toEqual(['flat-retire', 'flat-grant', 'flat-possession'])
    expect(after).toEqual({ ...beforeSwap, registration: after.registration })
    // the replacement is a key of the same type, and of other key material
    const replaced = await client.readContract({ ...member160, functionName: 'rowAt', args: [DEVICE] })
    expect(replaced.key.profile).toBe(profile)
    expect(replaced.key.material).not.toBe(row.key.material)
    await expect(replaceFlatDevice(env, member, local, beforeSwap)).rejects.toThrow('registration changed')
    const check = () => client.readContract({
      address: state.safe, abi: parseAbi(['function isValidSignature(bytes32,bytes) view returns (bytes4)']),
      functionName: 'isValidSignature', args: [message, sig],
    })
    await expect(check()).rejects.toThrow(/GS024|revert/i)
    expect(await flatMessage(env, local, message)).not.toBe(sig)
    await flatPayment(env, local, { ...tx, nonce: 1n, value: 1n })
    expect(await readFlat(env, local)).toEqual({ ...after, nonce: 2n, balance: 12n })
    await client.transport.request({ method: 'anvil_setCode', params: [state.owner, '0x00'] })
    await expect(flatMessage(env, local, message)).rejects.toThrow(/Unexpected flat contract code/)
  } finally {
    await member.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)

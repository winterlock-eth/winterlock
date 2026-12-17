import { existsSync } from 'node:fs'
import { type Address, type Hex, encodeAbiParameters, encodeFunctionData, getAddress, keccak256, padHex, parseAbi, parseAbiParameters, toHex, zeroHash } from 'viem'
import { expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { safeTxData } from '../src/lib/confirmations'
import { type StatelessRecord, all, get } from '../src/lib/db'
import {
  FACTORY_ABI, type Local, OWNER_ABI, TEAM_ROW, connectFlat, grantTeamKey, readFlat, replaceFlatDevice, setupFlat, stored,
  teamState, teamVote,
} from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { type SafeTx, execCalldata, pack, parseSignature, safeTx } from '../src/lib/safe'
import { SENTINEL, SLOTS } from '../src/lib/safe-settings'
import { SAFE_141, creationAddress, initializer } from '../src/lib/solo'
import { directCore, freshDb, randAddress, wasm } from './flat-helpers'

// The local browser wallet's build: Safe's code pinned from the local artifacts (scripts/wallet-local.ts).
await vi.hoisted(async () => {
  const { existsSync } = await import('node:fs')
  const { walletPins } = await import('../scripts/wallet-local')
  const built = existsSync(new URL('../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/SafeProxy.sol/SafeProxy.json', import.meta.url))
  vi.stubGlobal('__LOCAL_SAFE_PINS__', built ? walletPins({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545/' }, 'development') : null)
})

const CHECK_ABI = parseAbi(['function checkNSignatures(bytes32 dataHash, bytes data, bytes signatures, uint256 requiredSignatures) view'])

async function wallet(local: Local) {
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  return { env, manager, ...await setupFlat(env, manager, local) }
}

const artifacts = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json')
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('reads a 2-of-3 team Safe, grants a payment key per Safe and signs votes the Safe counts on Anvil', async () => {
  const { proc, url, client, token } = await startFlatLocal()
  const wallets: Awaited<ReturnType<typeof wallet>>[] = []
  try {
    const local = await connectFlat(url)
    const a = await wallet(local)
    wallets.push(a)
    const b = await wallet(local)
    wallets.push(b)
    const kinds = async (db: IDBDatabase) => (await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)
    const rowOf = (owner: Address, row: bigint) => client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [row] })
    const proxyCode = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
    const create = async (owners: Address[], threshold: number, salt: bigint) => {
      const c = { singleton: SAFE_141.singletonL2, owners, threshold, fallbackHandler: SAFE_141.fallbackHandler, saltNonce: String(salt) }
      await local.send(SAFE_141.factory, encodeFunctionData({ abi: FACTORY_ABI, functionName: 'createProxyWithNonce', args: [c.singleton, initializer(c), salt] }))
      return creationAddress(c, proxyCode)
    }

    // A 2-of-3 Safe: two Winterlock signers and an ordinary key.
    const key = randAddress()
    const team = await create([a.owner, b.owner, key], 2, 1n)
    expect(await teamState(a.env, local, team)).toEqual({
      owner: a.owner, safe: team, threshold: 2n, nonce: 0n, balance: 0n,
      owners: [{ address: a.owner, kind: 'winterlock' }, { address: b.owner, kind: 'winterlock' }, { address: key, kind: 'key' }],
    })

    // A payment key for the team Safe, sealed with the wallet's keys, in row DEVICE + 2.
    const before = await kinds(a.env.db)
    const granted = await grantTeamKey(a.env, a.manager, local, team)
    expect(granted.registration).toMatch(/^0x[0-9a-f]{64}$/)
    expect(await rowOf(a.owner, TEAM_ROW)).toMatchObject({ stamp: granted.registration, key: { scope: team, rights: 8, height: 0 } })
    expect(await kinds(a.env.db)).toEqual([...before, 'flat-grant', 'flat-possession'])
    expect(await grantTeamKey(a.env, a.manager, local, team)).toEqual(granted)
    expect(await kinds(a.env.db)).toEqual([...before, 'flat-grant', 'flat-possession'])
    const raw = await get<Record<string, unknown>>(a.env.db, 'settings', 'flat-owner.v1')
    expect(raw?.sealed).toBeDefined()
    expect(raw?.value).toBeUndefined()
    const [entry] = (await stored(a.env.db)).teams!
    expect(entry).toMatchObject({ chain: local.chain, safe: team, row: String(TEAM_ROW), registration: granted.registration })
    expect(entry.key?.publicKey).toBe((await rowOf(a.owner, TEAM_ROW)).key.material)

    // B's send never answers: the sealed key is granted on the next attempt, at the same row.
    const silent = { ...local, send: async (): Promise<never> => { throw new Error('no answer') } }
    await expect(grantTeamKey(b.env, b.manager, silent, team)).rejects.toThrow('no answer')
    const waiting = (await stored(b.env.db)).teams!
    expect(waiting).toHaveLength(1)
    expect((await rowOf(b.owner, TEAM_ROW)).stamp).toBe(zeroHash)
    const grantedB = await grantTeamKey(b.env, b.manager, local, team)
    expect((await stored(b.env.db)).teams).toEqual([{ ...waiting[0], registration: grantedB.registration }])
    expect((await rowOf(b.owner, TEAM_ROW)).key.material).toBe(waiting[0].key!.publicKey)

    // Each vote passes the Safe's checkNSignatures once the nonce is the transaction's + 1, as in
    // execTransaction; together they execute it.
    await local.send(team, '0x', 10n)
    const to = getAddress(toHex(0x5678, { size: 20 }))
    const tx = safeTx({ to, value: 3n, nonce: 0n })
    const va = await teamVote(a.env, local, team, tx)
    const vb = await teamVote(b.env, local, team, tx)
    expect(keccak256(safeTxData(local.chain, team, tx))).toBe(va.hash)
    expect(vb.hash).toBe(va.hash)
    // The Safe's own check, with its nonce slot (5) set to `nonce`.
    const check = (t: SafeTx, signatures: Hex, required: bigint, nonce: bigint) => {
      const data = safeTxData(local.chain, team, t)
      return client.call({
        to: team, data: encodeFunctionData({ abi: CHECK_ABI, functionName: 'checkNSignatures', args: [keccak256(data), data, signatures, required] }),
        stateOverride: [{ address: team, stateDiff: [{ slot: toHex(5n, { size: 32 }), value: toHex(nonce, { size: 32 }) }] }],
      })
    }
    await check(tx, va.signature, 1n, 1n)
    await check(tx, vb.signature, 1n, 1n)
    await expect(check(tx, va.signature, 1n, 0n)).rejects.toThrow()
    await expect(check(tx, va.signature, 2n, 1n)).rejects.toThrow()
    const both = pack([va, vb].map(v => ({ ...parseSignature(v.signature) as { owner: Address; data: Uint8Array }, contract: true })))
    await check(tx, both, 2n, 1n)
    const paid = await client.getBalance({ address: to })
    await local.send(team, execCalldata(tx, both))
    expect(await client.getBalance({ address: to })).toBe(paid + 3n)
    expect(await teamState(a.env, local, team)).toMatchObject({ nonce: 1n, balance: 7n, registration: granted.registration })
    await expect(teamVote(a.env, local, team, tx)).rejects.toThrow('nonce changed')

    // Refused: a Safe without this signer, the wallet's own Safe, and a team Safe whose setup changed.
    const other = await create([b.owner, token], 1, 2n)
    expect((await teamState(b.env, local, other)).owners).toEqual([{ address: b.owner, kind: 'winterlock' }, { address: token, kind: 'contract' }])
    await expect(teamState(a.env, local, other)).rejects.toThrow('isn’t an owner')
    await expect(grantTeamKey(a.env, a.manager, local, other)).rejects.toThrow('isn’t an owner')
    await expect(teamState(a.env, local, a.safe)).rejects.toThrow('own Safe')
    const next = safeTx({ to, value: 1n, nonce: 1n })
    const signed = await kinds(a.env.db)
    const word = (x: Address) => padHex(x, { size: 32 })
    const moduleSlot = keccak256(encodeAbiParameters(parseAbiParameters('address, uint256'), [SENTINEL, 1n]))
    for (const [slot, error] of [
      [moduleSlot, 'guard, modules or fallback handler'],
      [SLOTS.guard, 'guard, modules or fallback handler'],
      [SLOTS.fallbackHandler, 'guard, modules or fallback handler'],
      [toHex(0n, { size: 32 }), 'proxy or singleton'],
    ] as const) {
      const kept = await client.getStorageAt({ address: team, slot })
      const set = (value: Hex) => client.transport.request({ method: 'anvil_setStorageAt', params: [team, slot, value] })
      await set(word(randAddress()))
      await expect(teamState(a.env, local, team)).rejects.toThrow(error)
      await expect(teamVote(a.env, local, team, next)).rejects.toThrow(error)
      await set(kept!)
    }
    expect(await kinds(a.env.db)).toEqual(signed)
    expect((await teamState(a.env, local, team)).registration).toBe(granted.registration)

    // A device replacement retires group 1: no team key stays live, here or on chain.
    await replaceFlatDevice(a.env, a.manager, local, await readFlat(a.env, local))
    expect((await rowOf(a.owner, TEAM_ROW)).stamp).toBe(zeroHash)
    expect((await teamState(a.env, local, team)).registration).toBeUndefined()
    await expect(teamVote(a.env, local, team, next)).rejects.toThrow('no payment key')
    expect((await stored(a.env.db)).teams).toEqual([{ chain: local.chain, safe: team, row: String(TEAM_ROW), registration: granted.registration, retired: true }])
    // A fresh grant takes the next row.
    const regranted = await grantTeamKey(a.env, a.manager, local, team)
    expect((await rowOf(a.owner, TEAM_ROW + 1n)).stamp).toBe(regranted.registration)
    const again = await teamVote(a.env, local, team, next)
    await check(next, again.signature, 1n, 2n)
  } finally {
    for (const w of wallets) {
      await w.manager.call('forget')
      await w.env.core.call('forgetKeys')
      w.env.db.close()
    }
    proc.kill()
  }
}, 300_000)

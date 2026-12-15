import { existsSync } from 'node:fs'
import { bytesToHex, hexToBytes, parseEther, zeroHash } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { pairTestSafe } from './flat-pair'
import { parseFlatRequest } from '../src/lib/flat-request'
import {
  connectFlat, flatPayment, readPendingFlat, resumeFlatPayment, reviewFlatRequest, sendFlatRequest, setupFlat,
} from '../src/lib/flat-owner'
import { type Core } from '../src/lib/keylog'
import { encodeForCore, safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
import { directCore, freshDb, randAddress, TEST_PASSWORD, wasm } from './flat-helpers'

it('accepts a single exact request for this Safe and chain and refuses dropped fields', () => {
  const safe = randAddress()
  const to = randAddress()
  const parse = (method: string, ...params: unknown[]) => parseFlatRequest(JSON.stringify({ method, params }), 31337, safe)
  const base = { chainId: '0x7a69', to, from: safe, value: '0x64' }
  const method = 'eth_sendTransaction'
  expect(parse(method, base).payment(3n)).toEqual(safeTx({ to, nonce: 3n, value: 100n }))
  for (const change of [{ from: to }, { chainId: 1 }, { chainId: undefined }, { data: '0x12' }, { operation: 1 },
    { to: safe }, { value: '0' }, { from: undefined }, { input: '0x1234' }, { gasPrice: 1 }, { nonce: 5 }]) {
    expect(() => parse(method, { ...base, ...change })).toThrow()
  }
  expect(() => parse(method, base, base)).toThrow()
  expect(() => parse('wallet_sendCalls', base)).toThrow()
})

it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')(
  'co-signs an independently approved 2-of-2 payment, recovers the exact signatures and refuses replay', async () => {
    const { proc, url } = await startFlatLocal()
    onTestFinished(() => { proc.kill() })
    const { db } = await freshDb()
    const core = directCore()
    const env = { db, core }
    const session = flatManagerOps(wasm)
    const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
    onTestFinished(async () => {
      await manager.call('forget')
      await core.call('forgetKeys')
      db.close()
      vi.restoreAllMocks()
    })
    const local = await connectFlat(url)
    const { chain } = local
    const { safe } = await setupFlat(env, manager, local)
    await local.send(safe, '0x', parseEther('1'))
    const to = randAddress()
    const request = { method: 'eth_sendTransaction', params: [{ chainId: chain, to, from: safe, value: '0x64' }] }
    const review = (extra = {}) => reviewFlatRequest(env, local, JSON.stringify({ ...request, ...extra }))
    const solo = await review()
    expect(solo.approval).toBeUndefined()
    await expect(sendFlatRequest(env, local, { ...solo, hash: zeroHash })).rejects.toThrow('Review this payment')
    await sendFlatRequest(env, local, solo)
    expect(await local.client.getBalance({ address: to })).toBe(100n)

    // Test setup only. Use a real owner vote to turn this very Safe into
    // a 2-of-2. The request adapter refuses this self-call.
    const eoa = privateKeyToAccount(generatePrivateKey())
    await pairTestSafe(env, local, eoa.address)
    const tx = safeTx({ to, value: 100n, nonce: 2n })
    const hash = bytesToHex(await core.call<Uint8Array>('safeTxHash', { chain, safe: hexToBytes(safe), tx: encodeForCore(tx) }))
    const second = { cosigner: eoa.address, signature: await eoa.sign({ hash }) }
    await expect(flatPayment(env, local, tx)).rejects.toThrow('threshold')
    await expect(review()).rejects.toThrow('threshold')
    await expect(review({ ...second, cosigner: randAddress() })).rejects.toThrow('threshold')
    await expect(review({ ...second, signature: await eoa.sign({ hash: zeroHash }) })).rejects.toThrow('co-signature')
    const reviewed = await review(second)
    expect(reviewed.hash).toBe(hash)
    expect(reviewed.approval?.owner).toBe(eoa.address)
    const call = vi.spyOn(core, 'call')
    await expect(sendFlatRequest(env, local, { ...reviewed, tx: { ...tx, value: 101n } })).rejects.toThrow('Review')
    expect(call.mock.calls.filter(([name]) => name === 'flatSignVote')).toHaveLength(0)
    const refused = { ...local, send: async () => { throw new Error('RPC refused') } }
    await expect(sendFlatRequest(env, refused, reviewed)).rejects.toThrow('RPC refused')
    expect(await readPendingFlat(env, local)).toMatchObject({ safe, hash, cosigner: eoa.address })
    await lock(db)
    await unlock(db, TEST_PASSWORD)
    await resumeFlatPayment(env, local, undefined, hash)
    expect(call.mock.calls.filter(([name]) => name === 'flatSignVote')).toHaveLength(1)
    expect(await local.client.getBalance({ address: to })).toBe(200n)
    expect(await readPendingFlat(env, local)).toBeUndefined()
    await expect(review(second)).rejects.toThrow('co-signature')
    await expect(sendFlatRequest(env, local, reviewed)).rejects.toThrow('nonce changed')
  }, 120_000)

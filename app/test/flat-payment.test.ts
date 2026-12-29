import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Hex, getAddress, parseEther, parseEventLogs, toHex, zeroHash } from 'viem'
import { expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, get } from '../src/lib/db'
import {
  connectFlat, flatNotices, flatPayment, readPendingFlat, replaceFlatDevice, resolveFlatPayment, resumeFlatPayment, setupFlat,
  simulatePayment,
} from '../src/lib/flat-owner'
import { withFlatRefund } from '../src/lib/flat-relay'
import type { Core } from '../src/lib/keylog'
import { SAFE_ABI, execCalldata, fromService, safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
import { directCore, freshDb, TEST_PASSWORD, wasm } from './flat-helpers'

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('is simulated also where the gas price rises between the two reads', async () => {
  const { proc, url, client } = await startFlatLocal()
  try {
    vi.stubEnv('VITE_FLAT_RELAYER', 'http://127.0.0.1:8547')
    const local = await connectFlat(url)
    // answers as a Safe's execTransaction does, and only where the call has a gas price
    const safe = getAddress(toHex(0x9abc, { size: 20 }))
    const anvil = (method: string, params: unknown[]) => client.transport.request({ method, params })
    await anvil('anvil_setCode', [safe, '0x3a15155f5260205ff3'])
    const later = Object.assign(Object.create(local.client), { getGasPrice: async () => {
      const price = await local.client.getGasPrice()
      // the most a block can raise it
      const { baseFeePerGas } = await client.getBlock()
      await anvil('anvil_setNextBlockBaseFeePerGas', [toHex(baseFeePerGas! * 9n / 8n > price ? baseFeePerGas! * 9n / 8n : price + price / 8n)])
      await anvil('evm_mine', [])
      return price
    } })
    await simulatePayment({ ...local, client: later }, safe, '0x')
  } finally {
    vi.unstubAllEnvs()
    proc.kill()
  }
}, 60_000)

it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('recovers the exact sealed payment across lost submissions, lost status and restart', async () => {
  const { proc, url, client, account, factory } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const relay = 'http://127.0.0.1:8547'
  const posts: string[] = []
  const raw = () => get<{ value?: unknown; sealed?: unknown }>(db, 'settings', 'flat-payment.v1')
  const fetch = globalThis.fetch
  try {
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    const direct = await connectFlat(url)
    const state = await setupFlat(env, manager, direct)
    const { safe, registration } = state
    await direct.send(safe, '0x', parseEther('1'))
    vi.stubEnv('VITE_FLAT_RELAYER', relay)
    const local = await connectFlat(url)
    const to = getAddress(toHex(0x5678, { size: 20 }))
    const receiver = getAddress(toHex(0x8765, { size: 20 }))
    const balance = await client.getBalance({ address: to })
    let status = 503
    let response: Record<string, unknown> = {}
    vi.stubGlobal('fetch', async (input: string, init: RequestInit) => {
      if (!String(input).startsWith(relay)) return fetch(input, init)
      const pending = await readPendingFlat(env, local)
      expect(pending).toBeDefined()
      if (init.method !== 'POST') {
        expect(input).toBe(relay + '/transactions/' + pending!.hash)
        return Response.json(status === 200 ? response : { error: 'unavailable' }, { status })
      }
      expect(await raw()).toHaveProperty('sealed')
      expect(await raw()).not.toHaveProperty('value')
      posts.push(String(init.body))
      if (posts.length === 1) throw new Error('dropped before delivery')
      const { safeTx, signatures, chainId } = JSON.parse(String(init.body))
      const data = execCalldata(fromService(safeTx), signatures)
      if (safeTx.nonce === '2') {
        // After successful simulation the recipient acquires code that
        // rejects ETH. The outer transaction still pays the Safe refund.
        const code = await client.getCode({ address: factory })
        await client.transport.request({ method: 'anvil_setCode', params: [to, code] })
      }
      const txHash = await client.sendTransaction({ chain: null, account, to: safe, data, gas: 10_000_000n })
      const receipt = await client.waitForTransactionReceipt({ hash: txHash })
      if (safeTx.nonce === '2') {
        const [failure] = parseEventLogs({ abi: SAFE_ABI, eventName: 'ExecutionFailure', logs: receipt.logs })
        expect(failure.args.payment).toBeGreaterThan(0n)
        response = { txHash, payment: String(failure.args.payment) }
        throw new Error('dropped after execution')
      }
      const [success] = parseEventLogs({ abi: SAFE_ABI, eventName: 'ExecutionSuccess', logs: receipt.logs })
      response = {
        id: success.args.txHash, chainId, safe, nonce: safeTx.nonce, safeTx, status: 'included', currency: 'ETH',
        callSuccess: true, payment: success.args.payment.toString(), txHash,
      }
      throw new Error('dropped after execution')
    })
    for (const nonce of [0n, 1n, 2n]) {
      const intent = safeTx({ to, nonce, value: 100n })
      const quote = {
        chain: local.chain, safe, registration, receiver, hash: zeroHash as Hex,
        url: relay, safeTxGas: 60_000n, baseGas: 40_000n, total: 100_000n,
      }
      const tx = withFlatRefund(intent, quote)
      quote.hash = await client.readContract({
        address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
        args: [to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, receiver, nonce],
      })
      const reviewed = { ...state, nonce, balance: parseEther('1') }
      if (!nonce) {
        for (const change of [{ nonce: 1n }, { safe: to }, { owner: to }, { registration: zeroHash }])
          await expect(flatPayment(env, local, intent, undefined, quote, undefined, { ...reviewed, ...change })).rejects.toThrow(/nonce|registration/)
        expect(await raw()).toBeUndefined()
      }
      const send = () => flatPayment(env, local, intent, undefined, quote, undefined, reviewed)
      await expect(send()).rejects.toThrow(nonce ? 'dropped after execution' : 'dropped before delivery')
      await lock(db)
      await expect(readPendingFlat(env, local)).rejects.toThrow('locked')
      await unlock(db, TEST_PASSWORD)
      expect(await readPendingFlat(env, local)).toEqual({
        safe, to, value: 100n, nonce, hash: quote.hash, receiver: quote.receiver, total: 100_000n,
        intent: { kind: 'eth', nonce, to, value: 100n },
      })
      await expect(send()).rejects.toThrow('pending payment')
      await expect(replaceFlatDevice(env, manager, local, state)).rejects.toThrow('pending payment')
      if (nonce === 2n) {
        expect(await resolveFlatPayment(env, local, quote.hash)).toMatchObject({
          status: 'failed', hash: quote.hash, transaction: response.txHash, refund: response.payment,
        })
        expect(await flatNotices(db, local.chain, safe)).toMatchObject([{ status: 'failed', hash: quote.hash }])
        expect(await raw()).toBeUndefined()
        continue
      }
      if (!nonce) {
        await expect(resumeFlatPayment(env, local)).rejects.toThrow('unavailable')
        expect(posts).toHaveLength(1)
        status = 404
        await expect(resumeFlatPayment(env, local)).rejects.toThrow('dropped after execution')
        expect(posts[1]).toBe(posts[0])
        // The Safe's indexed log recovers inclusion even with no relayer record.
      } else {
        status = 200
        const saved = response.payment
        response.payment = '1'
        await expect(resumeFlatPayment(env, local)).rejects.toThrow('receipt')
        expect(await raw()).toBeDefined()
        response.payment = saved
      }
      const receipt = await resumeFlatPayment(env, local)
      expect(receipt.transactionHash).toBe(response.txHash)
      expect(await raw()).toBeUndefined()
      expect((await all<StatelessRecord>(db, 'stateless')).filter(r => r.kind === 'flat-payment')).toHaveLength(Number(nonce) + 1)
    }
    expect(posts).toHaveLength(4)
    expect(await client.getBalance({ address: to, blockTag: 'latest' })).toBe(balance + 200n)
    // Reject plaintext injection, including plaintext shadowing a seal.
    for (const sealed of [undefined, { v: 1 }]) {
      const t = db.transaction('settings', 'readwrite')
      t.objectStore('settings').put({ key: 'flat-payment.v1', value: {}, sealed })
      await expect(readPendingFlat(env, local)).rejects.toThrow('seal')
      await expect(resumeFlatPayment(env, local)).rejects.toThrow('seal')
    }
    expect(posts).toHaveLength(4)
  } finally {
    vi.unstubAllEnvs()
    vi.unstubAllGlobals()
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)

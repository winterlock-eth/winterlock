// How a signed payment ended is read from the Safe's own event for it (flat-receipt.ts), whoever
// called the Safe and however: through a contract, with ETH attached, or with bytes after the
// call. On a local chain where the configured relayer never answers, another account of the chain
// sends what the wallet signed in each of those ways, and the wallet records the outcome and goes
// on to the next payment.
import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Address, type Hex, concatHex, getAddress, parseEther, toHex, zeroHash } from 'viem'
import { expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { get } from '../src/lib/db'
import {
  connectFlat, flatPayment, lastFlatOutcome, ownSendCall, readFlat, readPendingFlat, requireNextPayment, resolveFlatPayment,
  resumeFlatPayment, setupFlat, signOwnCancel, signOwnPayment,
} from '../src/lib/flat-owner'
import { consumedNonce, executionOf, executionsIn } from '../src/lib/flat-receipt'
import { withFlatRefund } from '../src/lib/flat-relay'
import { reviewTransfer } from '../src/lib/flat-transfer'
import type { Core } from '../src/lib/keylog'
import { MULTISEND, SAFE_ABI, multiSendData, safeTx } from '../src/lib/safe'
import { directCore, freshDb, wasm } from './flat-helpers'

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))

it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('a payment that reached the Safe in another way than a plain call is recorded, and the next one goes on', async () => {
  const { proc, url, client } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const relay = 'http://127.0.0.1:8547'
  const raw = () => get<{ value?: unknown; sealed?: unknown }>(db, 'settings', 'flat-payment.v1')
  const fetch = globalThis.fetch
  try {
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    const direct = await connectFlat(url)
    const state = await setupFlat(env, manager, direct)
    const { safe, registration } = state
    await direct.send(safe, '0x', parseEther('1'))
    vi.stubEnv('VITE_FLAT_RELAYER', relay)
    vi.stubGlobal('fetch', async (input: string, init: RequestInit) => {
      if (!String(input).startsWith(relay)) return fetch(input, init)
      throw new TypeError('fetch failed')
    })
    const local = await connectFlat(url)
    const own = (await client.getAddresses())[1]
    const to = getAddress(toHex(0x5678, { size: 20 }))
    const before = await client.getBalance({ address: to })
    const mined = async ({ to, data, value, gasPrice }: { to: Address; data: Hex; value?: bigint; gasPrice?: bigint }) =>
      client.waitForTransactionReceipt({ hash: await client.sendTransaction({ chain: null, account: own, gas: 10_000_000n, to, data, ...(value ? { value } : {}), ...(gasPrice ? { gasPrice } : {}) }) })
    /** A payment of 100 wei signed for the own account, and the call the wallet hands out for it. */
    const signed = async () => {
      const review = await reviewTransfer(db, local, await readFlat(env, local), to, '0.0000000000000001', undefined, true)
      const hash = await signOwnPayment(env, local, review.intent, undefined, review.tree, review.wallet)
      return { hash, call: await ownSendCall(env, local, hash) }
    }
    const throughContract = (call: { to: Address; data: Hex }) => ({ to: MULTISEND.address, data: multiSendData([{ to: call.to, value: 0n, data: call.data }]) })

    // 1. Through a contract: the Safe's caller is the batch contract, and the transaction's own
    // data is not the Safe's call.
    const first = await signed()
    const one = await mined(throughContract(first.call))
    expect(one.status).toBe('success')
    expect(getAddress(one.to!)).toBe(MULTISEND.address)
    expect(await client.getBalance({ address: to })).toBe(before + 100n)
    // the Safe's event in that transaction names the payment, and nothing else
    expect(await executionsIn(local, safe, one.transactionHash)).toMatchObject([{ safeHash: first.hash, success: true, refund: 0n }])
    expect(await executionOf(local, safe, zeroHash, one.transactionHash)).toBeUndefined()
    // by the Safe's state at past blocks alone, too: the event at this nonce in the block it was used
    expect(await consumedNonce(local, safe, 0n, one.blockNumber - 1n, one.blockNumber)).toMatchObject({ safeHash: first.hash, success: true, receipt: { transactionHash: one.transactionHash } })
    expect(await resolveFlatPayment(env, local, first.hash)).toMatchObject({ status: 'paid', hash: first.hash, transaction: one.transactionHash, refund: '0' })
    expect(await raw()).toBeUndefined()
    await requireNextPayment(env, local, 1n)

    // 2. With ETH attached to the call: the Safe keeps the wei and runs the payment.
    const second = await signed()
    const two = await mined({ ...second.call, value: 1n })
    expect(await resolveFlatPayment(env, local, second.hash)).toMatchObject({ status: 'paid', hash: second.hash, transaction: two.transactionHash })
    expect(await raw()).toBeUndefined()

    // 3. With a byte after the call, which the Safe ignores.
    const third = await signed()
    const three = await mined({ to: third.call.to, data: concatHex([third.call.data, '0x00']) })
    expect(await resolveFlatPayment(env, local, third.hash)).toMatchObject({ status: 'paid', hash: third.hash, transaction: three.transactionHash })
    expect(await client.getBalance({ address: to })).toBe(before + 300n)

    // 4. A payment signed for the relayer, which then doesn't take it, run through a contract by
    // someone else: handing it in again finds it paid, with the fee the Safe paid, and signs nothing.
    const receiver = getAddress(toHex(0x8765, { size: 20 }))
    const nonce = 3n
    const quote = { chain: local.chain, safe, registration, receiver, hash: zeroHash as Hex, url: relay, safeTxGas: 60_000n, baseGas: 40_000n, total: 100_000n }
    const tx = withFlatRefund(safeTx({ to, nonce, value: 100n }), quote)
    quote.hash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, receiver, nonce],
    })
    const reviewed = { ...state, nonce, balance: await client.getBalance({ address: safe }) }
    await expect(flatPayment(env, local, { kind: 'eth', nonce, to, value: 100n }, undefined, quote, undefined, reviewed)).rejects.toThrow('can’t be reached')
    const relayed = await ownSendCall(env, local, quote.hash)
    const fees = await client.getBalance({ address: receiver })
    const four = await mined({ ...throughContract(relayed), gasPrice: parseEther('0.000000003') })
    expect(four.status).toBe('success')
    // the wallet's own resend (it asks the chain before the relayer) takes the transaction as the payment
    const receipt = await resumeFlatPayment(env, local)
    expect(receipt.transactionHash).toBe(four.transactionHash)
    const outcome = await lastFlatOutcome(db, local.chain, safe)
    expect(outcome).toMatchObject({ status: 'paid', hash: quote.hash, transaction: four.transactionHash })
    expect(await client.getBalance({ address: receiver })).toBe(fees + BigInt(outcome!.refund!))
    expect(await raw()).toBeUndefined()

    // 5. A cancellation run through a contract, while the payment it cancels waits too: the
    // cancellation won, and the record says so.
    const kept = await signed()
    const cancel = await signOwnCancel(env, local, kept.hash)
    const cancelCall = await ownSendCall(env, local, cancel)
    const five = await mined(throughContract(cancelCall))
    expect(await resolveFlatPayment(env, local, cancel)).toMatchObject({ status: 'cancelled', hash: kept.hash, winner: cancel, transaction: five.transactionHash })
    expect(await readPendingFlat(env, local)).toBeUndefined()
    expect(await client.getBalance({ address: to })).toBe(before + 400n)

    // 6. A payment signed for the relayer that fails inside the Safe when someone else sends it
    // (the Safe holds less by then than it pays): the Safe's own event says that it failed. The
    // nonce is used, the Safe paid its signed fee, and nothing arrived.
    const last = 5n
    const half = parseEther('0.5')
    const failing = { chain: local.chain, safe, registration, receiver, hash: zeroHash as Hex, url: relay, safeTxGas: 60_000n, baseGas: 40_000n, total: 100_000n }
    const failingTx = withFlatRefund(safeTx({ to, nonce: last, value: half }), failing)
    failing.hash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [to, failingTx.value, failingTx.data, failingTx.operation, failingTx.safeTxGas, failingTx.baseGas, failingTx.gasPrice, failingTx.gasToken, receiver, last],
    })
    await expect(flatPayment(env, local, { kind: 'eth', nonce: last, to, value: half }, undefined, failing, undefined,
      { ...state, nonce: last, balance: await client.getBalance({ address: safe }) })).rejects.toThrow('can’t be reached')
    const failingCall = await ownSendCall(env, local, failing.hash)
    await client.request({ method: 'anvil_setBalance' as never, params: [safe, toHex(parseEther('0.1'))] as never })
    const feesBefore = await client.getBalance({ address: receiver })
    const six = await mined({ ...failingCall, gasPrice: parseEther('0.000000003') })
    expect(six.status).toBe('success')
    expect(await executionsIn(local, safe, six.transactionHash)).toMatchObject([{ safeHash: failing.hash, success: false }])
    const failed = await resolveFlatPayment(env, local, failing.hash)
    expect(failed).toMatchObject({ status: 'failed', hash: failing.hash, transaction: six.transactionHash })
    expect(BigInt(failed.refund!)).toBeGreaterThan(40_000n)
    expect(await client.getBalance({ address: receiver })).toBe(feesBefore + BigInt(failed.refund!))
    expect(await client.getBalance({ address: to })).toBe(before + 400n)
    expect(await client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })).toBe(last + 1n)
    expect(await raw()).toBeUndefined()
  } finally {
    vi.unstubAllGlobals()
    vi.unstubAllEnvs()
    await manager.call('forget').catch(() => {})
    await env.core.call('forgetKeys').catch(() => {})
    db.close()
    proc.kill()
  }
}, 180_000)

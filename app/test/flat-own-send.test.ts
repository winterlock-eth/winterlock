// Sending from the person's own account in place of a relayer (flat-owner.ts: signOwnPayment,
// ownSendCall, signOwnCancel), on a local chain where the configured relayer never answers. Another
// account of the chain plays the person's own: it sends the bytes the wallet hands out, and the
// wallet reads the outcome from the chain.
import { existsSync } from 'node:fs'
import { resolve } from 'node:path'
import { type Address, type Hex, getAddress, parseEther, toHex, zeroAddress, zeroHash } from 'viem'
import { expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { get } from '../src/lib/db'
import {
  OWN_SEND_WAITS, cancelPendingFlat, connectFlat, flatPayment, ownSendCall, readFlat, readPendingFlat, resolveFlatPayment,
  resumeFlatPayment, setupFlat, signOwnCancel, signOwnPayment,
} from '../src/lib/flat-owner'
import { withFlatRefund } from '../src/lib/flat-relay'
import { reviewTransfer } from '../src/lib/flat-transfer'
import type { Core } from '../src/lib/keylog'
import { SAFE_ABI, cancelTx, safeTx } from '../src/lib/safe'
import { callJson, sendPageLink } from '../src/lib/own-send'
import { directCore, freshDb, wasm } from './flat-helpers'
import { plain, sendPage } from './send-page-script'

const artifacts = existsSync(resolve('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json'))

it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('a payment goes out from the person’s own account while the relayer is away', async () => {
  const { proc, url, client } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const relay = 'http://127.0.0.1:8547'
  const asked: string[] = []
  const raw = () => get<{ value?: unknown; sealed?: unknown }>(db, 'settings', 'flat-payment.v1')
  const fetch = globalThis.fetch
  try {
    vi.stubEnv('VITE_FLAT_RELAYER', '')
    const direct = await connectFlat(url)
    const state = await setupFlat(env, manager, direct)
    const { safe, registration } = state
    await direct.send(safe, '0x', parseEther('1'))
    // from here on a relayer is configured, and it is away
    vi.stubEnv('VITE_FLAT_RELAYER', relay)
    vi.stubGlobal('fetch', async (input: string, init: RequestInit) => {
      if (!String(input).startsWith(relay)) return fetch(input, init)
      asked.push(`${init?.method ?? 'GET'} ${String(input).slice(relay.length)}`)
      throw new TypeError('fetch failed')
    })
    const local = await connectFlat(url)
    expect(local.relayer).toBe(relay)
    // the person's own account: another one of the chain's, which is no owner of the Safe
    const own = (await client.getAddresses())[1]
    const sendOwn = async (call: { to: Address; data: Hex }, gasPrice?: bigint) => {
      const hash = await client.sendTransaction({ chain: null, account: own, to: call.to, data: call.data, gas: 10_000_000n, ...(gasPrice ? { gasPrice } : {}) })
      return client.waitForTransactionReceipt({ hash })
    }
    const nonceNow = () => client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce' })
    const to = getAddress(toHex(0x5678, { size: 20 }))
    const before = await client.getBalance({ address: to })

    // 1. A new payment for the own account: its review asks no relayer.
    const wallet = await readFlat(env, local)
    await expect(reviewTransfer(db, local, wallet, to, '0.0000000000000001')).rejects.toThrow()
    expect(asked).toEqual(['GET /'])
    asked.length = 0
    const review = await reviewTransfer(db, local, wallet, to, '0.0000000000000001', undefined, true)
    expect(review.quote).toBeUndefined()
    expect(asked).toEqual([])
    // without the person's choice, a payment with no quote is refused as before: nothing is signed
    await expect(flatPayment(env, local, review.intent, undefined, undefined, review.tree, review.wallet)).rejects.toThrow('The relayer or wallet changed')
    expect(await raw()).toBeUndefined()

    const hash = await signOwnPayment(env, local, review.intent, undefined, review.tree, review.wallet)
    expect(await raw()).toHaveProperty('sealed')
    expect(await raw()).not.toHaveProperty('value')
    expect(await readPendingFlat(env, local)).toEqual({
      safe, to, value: 100n, nonce: 0n, hash, receiver: zeroAddress, total: 0n, intent: { kind: 'eth', nonce: 0n, to, value: 100n },
    })
    // signed, it blocks the next payment like any other, and nothing sends it from here
    await expect(signOwnPayment(env, local, review.intent, undefined, review.tree, review.wallet)).rejects.toThrow('pending payment')
    await expect(resumeFlatPayment(env, local)).rejects.toThrow(OWN_SEND_WAITS)
    expect(await nonceNow()).toBe(0n)
    expect(asked).toEqual([])

    // 2. Its bytes, handed out after the checks, and sent by the own account.
    const call = await ownSendCall(env, local, hash)
    expect(call).toEqual({ chain: local.chain, to: safe, data: call.data, hash })
    expect(call.data.startsWith('0x6a761202')).toBe(true)
    // the site's sending page reads this call, from the link and from the copied text alike, and
    // says what it does (send/send.js)
    const onPage = (c: { chain: number; to: Address; data: Hex }) => {
      const read = sendPage.parseInput(sendPageLink('https://site.example/send/', c))
      expect(plain(sendPage.parseInput(callJson(c)))).toEqual(plain(read))
      expect(plain(read)).toEqual({ chain: c.chain, to: c.to.toLowerCase(), data: c.data })
      return plain(sendPage.describe(read))
    }
    expect(onPage(call)).toEqual({
      kind: 'safe', target: safe.toLowerCase(), targets: [{ address: safe.toLowerCase(), is: 'safe' }],
      lines: [{ text: `The Safe pays 0.0000000000000001 ETH to ${to.toLowerCase()}.` }], fee: null, deadline: null,
    })
    // its checks of the targets, on this chain's contracts: the wallet's signer contract has the
    // pinned code. The Safe here is a local build, whose proxy differs from the released one in
    // the compiler's metadata (the last 53 bytes) and whose singleton is at another address: the
    // page, which knows the released Safe alone, refuses it
    const code = (await client.getCode({ address: safe }))!
    const slot0 = await client.getStorageAt({ address: safe, slot: '0x0' })
    const released = Object.entries(sendPage.SAFE_PROXIES).find(([, version]) => version === '1.4.1')![0]
    expect(code.slice(0, -106)).toBe(released.slice(0, -106))
    expect(() => sendPage.checkTarget({ address: safe.toLowerCase(), is: 'safe' }, code, slot0)).toThrow('is not a Safe this page knows')
    expect(sendPage.checkTarget({ address: state.owner.toLowerCase(), is: 'signer' }, await client.getCode({ address: state.owner }))).toContain('is a Winterlock signer contract')
    const receipt = await sendOwn(call)
    expect(receipt.status).toBe('success')
    expect(await client.getBalance({ address: to })).toBe(before + 100n)
    // the wallet reads the outcome from the chain, whoever sent it
    expect(await resolveFlatPayment(env, local, hash)).toMatchObject({ status: 'paid', hash, transaction: receipt.transactionHash, refund: '0' })
    expect(await raw()).toBeUndefined()
    await expect(ownSendCall(env, local, hash)).rejects.toThrow('No matching pending payment')

    // 3. A payment signed for the relayer, which then doesn't take it: the same bytes from the own
    // account, with no second signature. The Safe pays the fee it signed to the relayer's account.
    const receiver = getAddress(toHex(0x8765, { size: 20 }))
    const intent = { kind: 'eth' as const, nonce: 1n, to, value: 100n }
    const quote = { chain: local.chain, safe, registration, receiver, hash: zeroHash as Hex, url: relay, safeTxGas: 60_000n, baseGas: 40_000n, total: 100_000n }
    const tx = withFlatRefund(safeTx({ to, nonce: 1n, value: 100n }), quote)
    quote.hash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, receiver, 1n],
    })
    const reviewed = { ...state, nonce: 1n, balance: await client.getBalance({ address: safe }) }
    await expect(flatPayment(env, local, intent, undefined, quote, undefined, reviewed)).rejects.toThrow('fetch failed')
    expect(asked).toEqual(['POST /transactions'])
    const relayed = await ownSendCall(env, local, quote.hash)
    expect(relayed.fee).toEqual({ total: 100_000n, receiver })
    // the page says the fee the Safe pays, as the wallet does
    expect(onPage(relayed).fee).toEqual({ text: `The Safe pays a fee of up to 0.0000000000001 ETH to ${receiver.toLowerCase()}, as it was signed, whoever sends it.` })
    const feeBefore = await client.getBalance({ address: receiver })
    const second = await sendOwn(relayed, parseEther('0.000000003'))
    const paid = await resolveFlatPayment(env, local, quote.hash)
    expect(paid).toMatchObject({ status: 'paid', hash: quote.hash, transaction: second.transactionHash })
    const refund = BigInt(paid.refund!)
    expect(refund).toBeGreaterThan(40_000n)
    expect(refund).toBeLessThanOrEqual(100_000n)
    expect(await client.getBalance({ address: receiver })).toBe(feeBefore + refund)
    expect(await client.getBalance({ address: to })).toBe(before + 200n)

    // 4. A cancellation for the own account, of a payment signed for it: either can use the nonce,
    // and the one that is sent does.
    const third = await reviewTransfer(db, local, await readFlat(env, local), to, '0.0000000000000001', undefined, true)
    const kept = await signOwnPayment(env, local, third.intent, undefined, third.tree, third.wallet)
    const keptCall = await ownSendCall(env, local, kept)
    const cancel = await signOwnCancel(env, local, kept)
    expect(cancel).not.toBe(kept)
    const pending = await readPendingFlat(env, local)
    expect(pending).toMatchObject({ hash: cancel, nonce: 2n, receiver: zeroAddress, total: 0n, intent: { kind: 'cancel' }, original: { hash: kept } })
    const cancelCall = await ownSendCall(env, local, cancel)
    expect(cancelCall.to).toBe(safe)
    expect(cancelCall.fee).toBeUndefined()
    expect(onPage(cancelCall).lines).toEqual([{ text: 'A cancellation: it uses up the Safe’s next transaction number and does nothing else.' }])
    await sendOwn(cancelCall)
    expect(await resolveFlatPayment(env, local, cancel)).toMatchObject({ status: 'cancelled' })
    // the payment it cancelled can't run any more
    expect((await sendOwn(keptCall)).status).toBe('reverted')
    expect(await client.getBalance({ address: to })).toBe(before + 200n)

    // 5. A payment for the own account can be cancelled through a relayer too, once one answers:
    // the route of a cancellation is its own.
    const fourth = await reviewTransfer(db, local, await readFlat(env, local), to, '0.0000000000000001', undefined, true)
    const open = await signOwnPayment(env, local, fourth.intent, undefined, fourth.tree, fourth.wallet)
    const cancelQuote = { ...quote, hash: zeroHash as Hex }
    const c = withFlatRefund(cancelTx(safe, 3n), cancelQuote)
    cancelQuote.hash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [c.to, c.value, c.data, c.operation, c.safeTxGas, c.baseGas, c.gasPrice, c.gasToken, receiver, 3n],
    })
    asked.length = 0
    await expect(cancelPendingFlat(env, local, open, undefined, cancelQuote)).rejects.toThrow('fetch failed')
    expect(asked).toEqual(['POST /transactions'])
    expect(await readPendingFlat(env, local)).toMatchObject({ hash: cancelQuote.hash, receiver, original: { hash: open } })
  } finally {
    vi.unstubAllEnvs()
    vi.unstubAllGlobals()
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 180_000)

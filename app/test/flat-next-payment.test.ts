// The next payment on Anvil, once the earlier one is in a block (#364, #358): never before, never
// two payments at one nonce, at most one unconfirmed payment behind a new one, and both signed
// payments kept where a reorganization drops the earlier one's block.
import { existsSync } from 'node:fs'
import { type Hex, WaitForTransactionReceiptTimeoutError, getAddress, parseEther, parseEventLogs, toHex, zeroHash } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type UseRecord, all, get, remove, setting, writeStrict } from '../src/lib/db'
import { FLAT_CHAIN_PARAMS } from '../src/lib/flat-chain-params'
import { enrollFlatTree } from '../src/lib/flat-d6'
import { type FlatAsk, flatDapps } from '../src/lib/flat-dapps'
import {
  type Local, cancelPendingFlat, closeFlatNotice, connectFlat, doneInBlock, flatNotices, flatPayment, holdFlatPayment, lastFlatOutcome, readFlat, readPendingFlat,
  replaceFlatDevice, resolveFlatPayment, resumeFlatPayment, retirePendingFlat, setupFlat,
} from '../src/lib/flat-owner'
import { flatRecords, readFlatActivity } from '../src/lib/flat-home'
import type { Core } from '../src/lib/keylog'
import { withFlatRefund } from '../src/lib/flat-relay'
import { SAFE_ABI, type SafeTx, cancelTx, execCalldata, fromService, safeTx } from '../src/lib/safe'
import { createVault, deleteEverything, lock, unlock } from '../src/lib/vault'
import { TEST_PASSWORD, directCore, freshDb, randAddress, wasm } from './flat-helpers'

// the wallet's own connection, for the checks it runs by itself (screens/wallet-send.tsx)
const own = vi.hoisted(() => ({ local: undefined as unknown }))
vi.mock('../src/lib/flat-owner', async (orig) => {
  const mod = await orig<typeof import('../src/lib/flat-owner')>()
  return { ...mod, connectFlat: (async (target) => (target === undefined && own.local) || mod.connectFlat(target)) as typeof mod.connectFlat }
})
const { checkWaiting, maySettle, waitingPayments } = await import('../src/screens/wallet-send')

const localTest = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')

/** A funded wallet on a fresh Anvil whose blocks are final three blocks later. */
async function fixture() {
  const params = structuredClone(FLAT_CHAIN_PARAMS[31337])
  onTestFinished(() => { FLAT_CHAIN_PARAMS[31337] = params })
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
  const { client } = local
  const { safe } = await setupFlat(env, manager, local)
  await local.send(safe, '0x', parseEther('1'))
  const wallet = await readFlat(env, local)
  FLAT_CHAIN_PARAMS[31337].confirmations = 3n
  const to = randAddress()
  // delivery that keeps what would be sent, and sends nothing
  const kept: Hex[] = []
  const lost = { ...local, send: (async (_to, data) => { kept.push(data); throw new Error('no reply') }) as Local['send'] }
  return {
    db, env, manager, local, lost, kept, wallet, safe, to,
    tx: (nonce: bigint, value = 100n) => safeTx({ to, nonce, value }),
    mine: (n: number) => client.transport.request({ method: 'anvil_mine', params: [`0x${n.toString(16)}`] }),
    // replaces the last `depth` blocks with empty ones: their transactions leave the chain
    reorg: (depth = 1) => client.transport.request({ method: 'anvil_reorg', params: [depth, []] }),
    inputOf: async (hash: Hex) => (await client.getTransaction({ hash })).input,
    pending: () => readPendingFlat(env, local),
    check: (hash: Hex) => resolveFlatPayment(env, local, hash),
    paidTo: () => client.getBalance({ address: to }),
    // the sealed records as stored
    records: async () => Promise.all(['flat-payment.v1', 'flat-payment.v1:2'].map(key => get<{ sealed?: unknown; value?: unknown }>(db, 'settings', key))),
  }
}

localTest('the next payment is refused until the earlier one is in a block, then signed at the next nonce; a third waits for the first to be final', async () => {
  const f = await fixture()
  const { env, local, lost, tx, pending, check, mine, records } = f
  await expect(flatPayment(env, lost, tx(0n))).rejects.toThrow('no reply')
  const first = (await pending())!.hash
  // handed over, but in no block: the same nonce and the next are both refused
  for (const nonce of [0n, 1n]) await expect(flatPayment(env, local, tx(nonce, 5n))).rejects.toThrow('Check the pending payment first')
  await resumeFlatPayment(env, local, undefined, first)
  expect((await pending())?.included).toBeDefined()

  const [before] = await records()
  // the earlier nonce stays refused; the next one, on the state with the earlier payment in it
  await expect(flatPayment(env, local, tx(0n, 5n))).rejects.toThrow('nonce changed')
  await expect(flatPayment(env, local, tx(1n, parseEther('1')))).rejects.toThrow('Insufficient')
  await expect(flatPayment(env, lost, tx(1n))).rejects.toThrow('no reply')
  const second = (await pending())!
  expect(second).toMatchObject({ nonce: 1n, included: undefined, other: { hash: first, nonce: 0n, included: { status: 'paid' } } })
  // the earlier record is as it was, and the new one is sealed beside it
  const after = await records()
  expect(after[0]).toEqual(before)
  expect(after[1]).toHaveProperty('sealed')
  expect(after[1]).not.toHaveProperty('value')
  await expect(flatPayment(env, local, tx(1n, 5n))).rejects.toThrow('Check the pending payment first')

  // both in a block, neither final: the bound, in plain words
  await resumeFlatPayment(env, local, undefined, second.hash)
  await expect(flatPayment(env, local, tx(2n))).rejects.toThrow('Two payments from this Safe are waiting for the network to confirm them.')
  await expect(check(second.hash)).rejects.toThrow('waiting for confirmation')

  // once the first is final and recorded, the third goes, in the first's record
  await mine(2)
  expect(await check(first)).toMatchObject({ status: 'paid', hash: first })
  expect(await pending()).toMatchObject({ hash: second.hash, included: { status: 'paid' } })
  await flatPayment(env, local, tx(2n))
  expect(await pending()).toMatchObject({ nonce: 2n, other: { hash: second.hash } })
  // checking the last one records the earlier one first, so the last outcome is the last payment's
  await mine(3)
  const third = (await pending())!.hash
  expect(await check(third)).toMatchObject({ status: 'paid', hash: third })
  expect(await pending()).toBeUndefined()
  expect(await records()).toEqual([undefined, undefined])
  expect(await lastFlatOutcome(env.db, local.chain, f.safe)).toMatchObject({ hash: third })
  expect(await f.paidTo()).toBe(300n)
}, 120_000)

localTest('a reorganization that drops the earlier block: its bytes are resent unchanged, the later payment is kept and goes after it, nothing is signed again', async () => {
  const f = await fixture()
  const { db, env, local, lost, kept, tx, pending, check, mine, reorg, inputOf, records } = f
  const first = await flatPayment(env, local, tx(0n))
  const { hash } = (await pending())!
  await expect(flatPayment(env, lost, tx(1n))).rejects.toThrow('no reply')
  const later = (await pending())!.hash
  const signs = vi.spyOn(env.core, 'call')
  const saved = (await records())[1]

  const input = await inputOf(first.transactionHash)
  await reorg()
  // checking the later one says what became of the earlier one
  await expect(check(later)).rejects.toThrow('left the chain in a reorganization')
  expect(await pending()).toMatchObject({ hash, nonce: 0n, included: undefined, other: { hash: later, nonce: 1n } })

  // a restart between the two keeps both
  await lock(db)
  await unlock(db, TEST_PASSWORD)
  expect(await pending()).toMatchObject({ hash, other: { hash: later } })
  // no new payment at either nonce, and the later one can't go first
  for (const nonce of [0n, 1n]) await expect(flatPayment(env, local, tx(nonce, 5n))).rejects.toThrow('Check the pending payment first')
  await expect(resumeFlatPayment(env, local, undefined, later)).rejects.toThrow('remains pending')
  await expect(retirePendingFlat(env, {} as Core, local, await readFlat(env, local), hash)).rejects.toThrow('receipt')

  const again = await resumeFlatPayment(env, local)
  expect(await inputOf(again.transactionHash)).toBe(input)
  expect((await records())[1]).toEqual(saved)
  expect(await pending()).toMatchObject({ hash: later, included: undefined, other: { hash } })
  const last = await resumeFlatPayment(env, local)
  expect(await inputOf(last.transactionHash)).toBe(kept[0])
  expect(signs.mock.calls.filter(([method]) => method.startsWith('flatSign'))).toEqual([])
  await mine(3)
  expect(await check(later)).toMatchObject({ status: 'paid', hash: later })
  expect(await pending()).toBeUndefined()
  expect(await f.paidTo()).toBe(200n)
}, 120_000)

localTest('after a reorganization the later payment is found on chain where its signing block had the earlier nonce, both in one block too', async () => {
  const f = await fixture()
  const { env, local, lost, kept, tx, pending, check, mine, reorg, inputOf } = f
  const { client } = local
  const first = await flatPayment(env, local, tx(0n))
  const input = await inputOf(first.transactionHash)
  await expect(flatPayment(env, lost, tx(1n))).rejects.toThrow('no reply')
  const later = (await pending())!.hash
  await reorg()
  await mine(2)
  const rpc = (method: string, params: unknown[]) => client.transport.request({ method, params } as never)
  await rpc('evm_setAutomine', [false])
  for (const data of [input, kept[0]]) await client.sendTransaction({ chain: null, account: local.account, to: f.safe, data, gas: 5_000_000n })
  await rpc('evm_setAutomine', [true])
  await mine(1)
  expect((await readFlat(env, local)).nonce).toBe(2n)
  await mine(3)
  expect(await check(later)).toMatchObject({ status: 'paid', hash: later })
  expect(await pending()).toBeUndefined()
}, 120_000)

localTest('the hint alone allows nothing: a block that left the chain before any check refuses the next payment', async () => {
  const { env, local, tx, pending, reorg } = await fixture()
  await flatPayment(env, local, tx(0n))
  await reorg()
  expect((await pending())?.included).toBeDefined()
  for (const nonce of [0n, 1n]) await expect(flatPayment(env, local, tx(nonce, 5n))).rejects.toThrow('Check the pending payment first')
  expect((await pending())?.other).toBeUndefined()
}, 120_000)

localTest('a payment saved before this version, with no status in its hint, loads and lets the next one through once it is in a block', async () => {
  const { db, env, local, tx, pending, check, mine } = await fixture()
  await flatPayment(env, local, tx(0n))
  const { signed: _, included, ...old } = (await setting<{ signed: string; included: { status?: string }; hash: Hex }>(db, 'flat-payment.v1'))!
  delete included.status
  await writeStrict(db, 'settings', [{ key: 'flat-payment.v1', value: { ...old, included } }])
  expect(await pending()).toMatchObject({ hash: old.hash, nonce: 0n, included: { status: undefined } })
  await flatPayment(env, local, tx(1n))
  const second = await pending()
  expect(second).toMatchObject({ nonce: 1n, other: { hash: old.hash } })
  await mine(3)
  expect(await check(second!.hash)).toMatchObject({ status: 'paid', nonce: '1' })
  expect(await pending()).toBeUndefined()
}, 120_000)

localTest('the checks by itself with two saved: the first settles alone, the second, superseded, only after it, and nothing is signed or sent', async () => {
  const f = await fixture()
  const { db, env, local, lost, tx, pending, mine, safe } = f
  own.local = local
  onTestFinished(() => { own.local = undefined })
  await flatPayment(env, local, tx(0n))
  const first = (await pending())!.hash
  await expect(flatPayment(env, lost, tx(1n))).rejects.toThrow('no reply')
  const second = (await pending())!.hash
  // another transaction uses the second one's nonce: signed with its record set aside
  const SECOND = 'flat-payment.v1:2'
  const aside = await setting(db, SECOND)
  await remove(db, 'settings', SECOND)
  await flatPayment(env, local, tx(1n, 7n))
  await writeStrict(db, 'settings', [{ key: SECOND, value: aside }])

  const signs = vi.spyOn(env.core, 'call')
  const sends = vi.spyOn(local, 'send')
  const wallet = await readFlat(env, local)
  const round = async () => {
    const all = waitingPayments(await pending())
    return Promise.all(all.map(async p => [p.hash, maySettle(wallet, p) && await checkWaiting(env, { chain: local.chain, account: wallet }, p)]))
  }
  // both nonces used, neither block final: the second's block is found, so the wallet is read again
  const start = await round()
  expect(start.map(([hash]) => hash)).toEqual([first, second])
  expect(start[1][1]).toBe('changed')
  expect(await pending()).toMatchObject({ hash: second, included: { status: 'superseded' }, other: { hash: first, included: { status: 'paid' } } })
  expect(await round()).toEqual([[first, false], [second, false]])
  // the first is final, the second not: only the first is recorded, whichever check gets there
  await mine(2)
  expect(await round()).toEqual([[first, 'recorded'], [second, 'changed']])
  expect(await lastFlatOutcome(db, local.chain, safe)).toMatchObject({ hash: first, status: 'paid' })
  expect(await pending()).toMatchObject({ hash: second })
  expect((await pending())!.other).toBeUndefined()
  await mine(1)
  expect(await round()).toEqual([[second, 'recorded']])
  expect(await lastFlatOutcome(db, local.chain, safe)).toMatchObject({ hash: second, status: 'superseded' })
  // kept to be told of, sealed, whatever is recorded after it; a paid one isn't
  expect(await flatNotices(db, local.chain, safe)).toMatchObject([{ hash: second, status: 'superseded' }])
  expect(await get(db, 'settings', `flat-notices.v1:${local.chain}:${safe}`)).not.toHaveProperty('value')
  expect(await pending()).toBeUndefined()
  expect(signs.mock.calls.filter(([method]) => method.startsWith('flatSign'))).toEqual([])
  expect(sends).not.toHaveBeenCalled()
}, 120_000)

localTest('both blocks dropped by a reorganization: the check of the first finds it, and the second no longer says it is in a block', async () => {
  const f = await fixture()
  const { env, local, tx, pending, reorg } = f
  own.local = local
  onTestFinished(() => { own.local = undefined })
  await flatPayment(env, local, tx(0n))
  await flatPayment(env, local, tx(1n))
  const [first, second] = waitingPayments(await pending())
  expect([first.included, second.included]).toEqual([expect.anything(), expect.anything()])
  await reorg(2)
  const account = await readFlat(env, local)
  expect(await checkWaiting(env, { chain: local.chain, account }, first)).toBe('changed')
  const now = (await pending())!
  expect(now).toMatchObject({ hash: first.hash, included: undefined, other: { hash: second.hash, included: undefined } })
  // neither may settle now, so no check runs; and no new payment is signed
  expect(waitingPayments(now).map(p => maySettle(account, p))).toEqual([false, false])
  for (const nonce of [0n, 1n, 2n]) await expect(flatPayment(env, local, tx(nonce, 5n))).rejects.toThrow('Check the pending payment first')
}, 120_000)

localTest('one-time keys: each nonce has its own two, a payment’s and its cancellation’s, across both payments and a reorganization', async () => {
  const f = await fixture()
  const { db, env, manager, local, lost, tx, pending, check, mine, reorg } = f
  const { wallet } = f
  FLAT_CHAIN_PARAMS[31337].confirmations = 0n
  const tree = (await enrollFlatTree(env, manager, local, wallet)).tree!
  FLAT_CHAIN_PARAMS[31337].confirmations = 3n
  const used = async () => (await all<UseRecord>(db, 'uses')).map(u => [u.keyIndex, u.nonce, u.slot])
  await flatPayment(env, local, tx(0n), undefined, undefined, tree)
  const first = (await pending())!.hash
  // what replaces keys or holds a payment still waits for every outcome
  await expect(holdFlatPayment(env, local, tx(1n), undefined, undefined, tree)).rejects.toThrow('pending payment')
  await expect(replaceFlatDevice(env, manager, local, wallet)).rejects.toThrow('pending payment')
  await expect(flatPayment(env, lost, tx(1n), undefined, undefined, tree)).rejects.toThrow('no reply')
  const second = (await pending())!.hash
  expect(await used()).toEqual([[0, 0, 0], [2, 1, 0]])
  // the later one's own cancellation, in its record
  await expect(cancelPendingFlat(env, lost, second, undefined, undefined, tree)).rejects.toThrow('no reply')
  const cancel = (await pending())!
  expect(cancel).toMatchObject({ nonce: 1n, original: { hash: second }, other: { hash: first } })
  expect(await used()).toEqual([[0, 0, 0], [2, 1, 0], [3, 1, 1]])

  // the earlier one dropped: it can be cancelled at its nonce with that nonce's second key, no other
  await reorg()
  await expect(check(cancel.hash)).rejects.toThrow('left the chain')
  await expect(cancelPendingFlat(env, local, cancel.hash, undefined, undefined, tree)).rejects.toThrow()
  await cancelPendingFlat(env, local, first, undefined, undefined, tree)
  expect(await used()).toEqual([[0, 0, 0], [1, 0, 1], [2, 1, 0], [3, 1, 1]])
  expect(await pending()).toMatchObject({ hash: cancel.hash, other: { original: { hash: first }, included: { status: 'cancelled' } } })
  await resumeFlatPayment(env, local)
  await mine(3)
  expect(await check(cancel.hash)).toMatchObject({ status: 'cancelled', hash: second })
  expect(await f.paidTo()).toBe(0n)
}, 120_000)

localTest('a site’s second transaction right after the first is in a block; a third is told what it waits for', async () => {
  const { env, local, wallet, to, pending } = await fixture()
  let ask: FlatAsk | undefined
  const site = flatDapps(env, local, wallet, request => { ask = request })
  const send = (method: string, params: unknown[] = []) => site.answer('https://local.example', 7, method, params)
  const join = send('eth_requestAccounts')
  await ask!.approve()
  await join
  const pay = async () => {
    const answer = send('eth_sendTransaction', [{ from: wallet.safe, to, value: '0x64' }])
    answer.catch(() => {})
    await vi.waitFor(() => expect(ask?.refused || (ask?.tx && ask.tx !== 'checking')).toBeTruthy(), 10_000)
    if (!ask!.refused) await ask!.approve()
    return answer
  }
  await pay()
  expect(await pending()).toMatchObject({ nonce: 0n, included: { status: 'paid' } })
  await pay()
  expect(await pending()).toMatchObject({ nonce: 1n, included: { status: 'paid' }, other: { nonce: 0n } })
  await expect(pay()).rejects.toMatchObject({ code: -32002, message: expect.stringContaining('Two payments from this Safe are waiting') })
  site.close()
}, 120_000)

/** The device key replaced from another copy of this wallet: this one isn't told. */
async function replaceElsewhere({ db, manager, local }: Awaited<ReturnType<typeof fixture>>) {
  const { db: other } = await freshDb()
  onTestFinished(() => other.close())
  await writeStrict(other, 'settings', [{ key: 'flat-owner.v1', value: await setting(db, 'flat-owner.v1') }])
  const env = { db: other, core: directCore() }
  return replaceFlatDevice(env, manager, local, await readFlat(env, local))
}

localTest('a reorganization drops the first payment and the device key is replaced elsewhere: both end retired once that is final, not before', async () => {
  const f = await fixture()
  const { env, db, local, lost, tx, pending, check, mine, reorg, safe } = f
  await flatPayment(env, local, tx(0n))
  await expect(flatPayment(env, lost, tx(1n))).rejects.toThrow('no reply')
  const { hash: later, other } = (await pending())!
  const first = other!.hash
  await reorg()
  // the key still signs: both can execute
  await mine(3)
  await expect(check(later)).rejects.toThrow('left the chain in a reorganization')
  await expect(check(later)).rejects.toThrow('may execute')
  await replaceElsewhere(f)
  // replaced, but a reorganization could still bring the key back
  await expect(check(later)).rejects.toThrow('not in a final block yet')
  expect(await pending()).toMatchObject({ hash: first, other: { hash: later } })
  await mine(3)
  expect(await check(later)).toMatchObject({ status: 'retired', hash: later, nonce: '1' })
  expect(await pending()).toBeUndefined()
  expect(await setting(db, `flat-outcome.v1:${local.chain}:${safe}:${first}:${f.wallet.registration}`)).toMatchObject({ summary: { status: 'retired' } })
  expect(await f.paidTo()).toBe(0n)
  // both are told of, the first one not replaced by the second's outcome, each until it is closed
  const notices = await flatNotices(db, local.chain, safe)
  expect(notices).toMatchObject([{ hash: later, status: 'retired' }, { hash: first, status: 'retired' }])
  await closeFlatNotice(db, local.chain, safe, notices[0])
  expect(await flatNotices(db, local.chain, safe)).toEqual([notices[1]])
}, 120_000)

localTest('the later payment alone, over the Safe’s nonce: retired with its cancellation only once every key that signed either is gone', async () => {
  const f = await fixture()
  const { env, manager, local, lost, tx, pending, check, mine, reorg } = f
  const tree = (await enrollFlatTree(env, manager, local, f.wallet)).tree!
  await flatPayment(env, local, tx(0n), undefined, undefined, tree)
  await expect(flatPayment(env, lost, tx(1n), undefined, undefined, tree)).rejects.toThrow('no reply')
  await expect(cancelPendingFlat(env, lost, (await pending())!.hash, undefined, undefined, tree)).rejects.toThrow('no reply')
  const cancel = (await pending())!
  await mine(3)
  await check(cancel.other!.hash)
  // the payment before it is final and recorded; a deeper reorganization drops it all the same
  await reorg(4)
  await mine(5)
  expect((await readFlat(env, local)).nonce).toBe(0n)
  await expect(check(cancel.hash)).rejects.toThrow('moved backwards')
  // a device key gone by itself leaves the one-time keys, which signed these, in place
  const read = local.client.readContract
  const rows = vi.spyOn(local.client, 'readContract').mockImplementation((async (a: { functionName: string; args?: unknown[] }) => {
    const r = await read(a as never) as any
    return a.functionName === 'rowAt' && a.args![0] === 1n << 64n ? { ...r, stamp: `0x${'00'.repeat(32)}` } : r
  }) as never)
  await expect(check(cancel.hash)).rejects.toThrow('moved backwards')
  rows.mockRestore()
  expect(await pending()).toMatchObject({ hash: cancel.hash, original: { hash: cancel.original!.hash } })
  await replaceElsewhere(f)
  await expect(check(cancel.hash)).rejects.toThrow('not in a final block yet')
  await mine(3)
  expect(await check(cancel.hash)).toMatchObject({ status: 'retired', hash: cancel.original!.hash })
}, 120_000)

localTest('a reorganization drops the device key’s own registration too: nothing is retired, as it can be written again, and both payments then execute', async () => {
  const f = await fixture()
  const { env, manager, local, lost, tx, pending, check, mine, reorg } = f
  let grant: Parameters<Local['send']> | undefined
  const sending = { ...local, send: (async (...a: Parameters<Local['send']>) => { grant = a; return local.send(...a) }) as Local['send'] }
  const replaced = await replaceFlatDevice(env, manager, sending, f.wallet)
  await expect(flatPayment(env, lost, tx(0n))).rejects.toThrow('no reply')
  await resumeFlatPayment(env, local)
  await expect(flatPayment(env, lost, tx(1n))).rejects.toThrow('no reply')
  const { hash: later, other } = (await pending())!
  await reorg(2)
  await mine(8)
  // final, and the key isn't registered: never was, on this chain
  await expect(check(other!.hash)).rejects.toThrow('may be registered again')
  await expect(check(later)).rejects.toThrow('may be registered again')
  expect(await pending()).toMatchObject({ hash: other!.hash, other: { hash: later } })
  await local.send(...grant!)
  expect((await readFlat(env, local)).registration).toBe(replaced.registration)
  await resumeFlatPayment(env, local)
  await resumeFlatPayment(env, local)
  expect(await f.paidTo()).toBe(200n)
}, 120_000)

localTest('the relayer still has a payment as included that a reorganization dropped: a resend sends nothing and says so, a cancellation goes, and one back in another transaction is found', async () => {
  const f = await fixture()
  const { env, safe, to, wallet, pending, mine, reorg, inputOf } = f
  const relay = 'http://127.0.0.1:8547'
  vi.stubEnv('VITE_FLAT_RELAYER', relay)
  const local = await connectFlat(f.local.client.transport.url!)
  const { client } = local
  // As the relayer keeps its records (handin.ts, sender.ts): an included one is answered as it is,
  // read or handed in again.
  const records = new Map<string, { txHash: Hex }>()
  let sent = 0
  const fetch = globalThis.fetch
  vi.stubGlobal('fetch', async (input: string, init: RequestInit) => {
    if (!String(input).startsWith(relay)) return fetch(input, init)
    if (init?.method !== 'POST') {
      const known = records.get(String(input).split('/').at(-1)!)
      return Response.json(known ?? { error: 'not found' }, { status: known ? 200 : 404 })
    }
    const { safeTx: tx, signatures, chainId } = JSON.parse(String(init.body))
    const id = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [tx.to, BigInt(tx.value), tx.data ?? '0x', tx.operation, BigInt(tx.safeTxGas), BigInt(tx.baseGas), BigInt(tx.gasPrice), tx.gasToken, tx.refundReceiver, BigInt(tx.nonce)],
    })
    const known = records.get(id)
    if (known) return Response.json(known)
    sent++
    const txHash = await client.sendTransaction({ chain: null, account: f.local.account, to: safe, data: execCalldata(fromService(tx), signatures), gas: 10_000_000n })
    const receipt = await client.waitForTransactionReceipt({ hash: txHash })
    const [success] = parseEventLogs({ abi: SAFE_ABI, eventName: 'ExecutionSuccess', logs: receipt.logs })
    const rec = { id, chainId, safe, nonce: tx.nonce, safeTx: tx, status: 'included', currency: 'ETH', callSuccess: true, payment: String(success.args.payment), txHash }
    records.set(id, rec)
    return Response.json(rec)
  })
  onTestFinished(() => { vi.unstubAllGlobals(); vi.unstubAllEnvs() })
  const quoted = async (intent: SafeTx) => {
    const quote = {
      chain: local.chain, safe, registration: wallet.registration, receiver: getAddress(toHex(0x8765, { size: 20 })), hash: zeroHash as Hex,
      url: relay, safeTxGas: 60_000n, baseGas: 40_000n, total: 100_000n,
    }
    const tx = withFlatRefund(intent, quote)
    quote.hash = await client.readContract({
      address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
      args: [tx.to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, tx.nonce],
    })
    return quote
  }
  const gone = (hash: Hex) => vi.spyOn(client, 'waitForTransactionReceipt').mockImplementationOnce(async (a) => {
    expect(a.hash).toBe(hash)
    throw new WaitForTransactionReceiptTimeoutError({ hash })
  })

  const first = await flatPayment(env, local, f.tx(0n), undefined, await quoted(f.tx(0n)))
  const data = await inputOf(first.transactionHash)
  await reorg()
  await mine(1)
  expect(sent).toBe(1)
  gone(first.transactionHash)
  const told = await resumeFlatPayment(env, local).then(() => '', e => (e as Error).message)
  expect(told).toMatch(/reorganization/)
  expect(told).toMatch(/does not send it again/)
  expect(told).toMatch(/may still execute/)
  expect(sent).toBe(1)
  expect(await pending()).toMatchObject({ hash: expect.any(String), nonce: 0n })

  // The same bytes back in another transaction, not the one the relayer names: found, not waited for.
  const snapshot = await client.transport.request({ method: 'evm_snapshot' })
  const by = { chain: null, account: f.local.account, gas: 5_000_000n }
  await client.sendTransaction({ ...by, to, value: 1n })
  const back = await client.sendTransaction({ ...by, to: safe, data })
  gone(first.transactionHash)
  expect((await resumeFlatPayment(env, local)).transactionHash).toBe(back)
  await client.transport.request({ method: 'evm_revert', params: [snapshot] })

  // What the text offers works: the relayer doesn't know the cancellation, and sends it.
  const cancel = await quoted(cancelTx(safe, 0n))
  await cancelPendingFlat(env, local, (await pending())!.hash, undefined, cancel)
  expect(sent).toBe(2)
  expect((await readFlat(env, local)).nonce).toBe(1n)
}, 120_000)

localTest('Activity lists a payment from its block on, final in a few minutes; a reorganization takes it off again and leaves it pending', async () => {
  const f = await fixture()
  await flatPayment(f.env, f.local, f.tx(0n))
  const paid = (await f.pending())!
  expect(doneInBlock(paid)).toBe(true)
  // nothing is recorded: the approval is kept, and the outcome isn't
  expect(await lastFlatOutcome(f.db, f.local.chain, f.safe)).toBeUndefined()
  expect(await flatRecords(f.db, f.local.chain, f.safe)).toEqual([])
  const sent = async () => (await readFlatActivity(f.db, f.local, f.safe)).entries.filter(e => e.kind !== 'received')
  expect(await sent()).toMatchObject([{ id: paid.hash, kind: 'sent', ok: true, settling: true, hash: paid.included!.transaction }])

  await f.reorg()
  expect(await sent()).toEqual([])
  await expect(f.check(paid.hash)).rejects.toThrow()
  expect((await f.pending())!.included).toBeUndefined()
  expect(await sent()).toEqual([])

  await resumeFlatPayment(f.env, f.local, () => {}, paid.hash)
  expect(doneInBlock((await f.pending())!)).toBe(true)
  await f.mine(3)
  expect(await f.check(paid.hash)).toMatchObject({ status: 'paid' })
  const listed = await sent()
  expect(listed).toMatchObject([{ id: paid.hash, ok: true }])
  expect(listed[0].settling).toBeUndefined()
}, 120_000)

localTest('a wallet deleted while its payment is signed or delivered leaves nothing in the next one of this browser (#387)', async () => {
  const f = await fixture()
  const { db, env, local, tx, kept, lost } = f
  const next = async () => {
    await deleteEverything(db)
    await createVault(db, TEST_PASSWORD, 1)
  }
  const keys = async () => (await all<{ key: string }>(db, 'settings')).map(r => r.key)
  const wallet = await all<{ key: string }>(db, 'settings')

  // delivered: the transaction is in a block, and the next wallet's records don't name it
  const sent = { ...local, send: (async (...a) => {
    expect((await f.records())[0]).toHaveProperty('sealed')
    const receipt = await local.send(...a)
    await next()
    return receipt
  }) as Local['send'] }
  await expect(flatPayment(env, sent, tx(0n))).rejects.toThrow('This wallet was deleted from this browser.')
  expect(await f.paidTo()).toBe(100n)
  expect(await keys()).toEqual(['vault'])

  // signed: the first wallet's keys again, deleted before the signed bytes are saved. Nothing is sent
  await deleteEverything(db)
  await writeStrict(db, 'settings', wallet)
  await unlock(db, TEST_PASSWORD)
  const call = env.core.call
  const core: Core = { call: (async (op: string, ...rest: any[]) => {
    const out = await (call as any)(op, ...rest)
    if (op === 'safeTxHash') await next()
    return out
  }) as Core['call'] }
  await expect(flatPayment({ db, core }, lost, tx(1n))).rejects.toThrow('This wallet was deleted from this browser.')
  expect(kept).toEqual([])
  expect(await keys()).toEqual(['vault'])
}, 120_000)

// The next payment on Anvil, once the earlier one is in a block (#364, #358): never before, never
// two payments at one nonce, at most one unconfirmed payment behind a new one, and both signed
// payments kept where a reorganization drops the earlier one's block.
import { existsSync } from 'node:fs'
import { type Hex, parseEther } from 'viem'
import { expect, it, onTestFinished, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type UseRecord, all, get, remove, setting, writeStrict } from '../src/lib/db'
import { FLAT_CHAIN_PARAMS } from '../src/lib/flat-chain-params'
import { enrollFlatTree } from '../src/lib/flat-d6'
import { type FlatAsk, flatDapps } from '../src/lib/flat-dapps'
import {
  type Local, cancelPendingFlat, connectFlat, flatPayment, holdFlatPayment, lastFlatOutcome, readFlat, readPendingFlat,
  replaceFlatDevice, resolveFlatPayment, resumeFlatPayment, retirePendingFlat, setupFlat,
} from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { safeTx } from '../src/lib/safe'
import { lock, unlock } from '../src/lib/vault'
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

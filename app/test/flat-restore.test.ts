// The recovery words of a wallet, for real (lib/flat-owner.ts; #274, #279): a new wallet's 24 or 12
// words come from its manager's seed; on a local chain they bring back the same address in another
// browser, with a fresh payment key, and that browser pays, while the first one's key is retired.
import { existsSync } from 'node:fs'
import { bytesToHex, getAddress, hexToBytes, parseEther, toHex } from 'viem'
import { afterAll, beforeAll, describe, expect, it, vi } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { EVM } from '../src/lib/derivation'
import {
  type Enrollment, type Found, type Local, type WordCount, WordsError, chooseWords, confirmEnrollment, connectFlat, findFromWords, finishRestore,
  browserKeys, flatPayment, markWordsChecked, prepareEnrollment, readFlat, recoveryWords, restoreWallet, restoringWallet, setupFlat, stored, walletKeys,
} from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { safeTx } from '../src/lib/safe'
import { lock } from '../src/lib/vault'
import { directCore, freshDb, wasm } from './flat-helpers'

const artifacts = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json')
const session = (): Core => {
  const ops = flatManagerOps(wasm)
  return { call: async (method, args, progress) => ops[method](args, progress ?? (() => {})) as any }
}
const browser = async () => ({ db: (await freshDb()).db, core: directCore() })
/** The record of a wallet whose keys are in this browser. */
const keysOf = async (db: IDBDatabase) => browserKeys(await stored(db))

/** Every string in the browser's database, as stored: sealed records as their ciphertext. */
async function onDisk(db: IDBDatabase): Promise<string> {
  const rows = await Promise.all([...db.objectStoreNames].map((name) => new Promise<unknown[]>((resolve, reject) => {
    const r = db.transaction(name).objectStore(name).getAll()
    r.onsuccess = () => resolve(r.result)
    r.onerror = () => reject(r.error)
  })))
  return JSON.stringify(rows, (_, v) => typeof v === 'bigint' ? String(v) : v instanceof Uint8Array ? bytesToHex(v) : v)
}

describe.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('recovery words on Anvil', () => {
  let chain: Awaited<ReturnType<typeof startFlatLocal>>
  let local: Local
  beforeAll(async () => {
    chain = await startFlatLocal()
    local = await connectFlat(chain.url)
  }, 60_000)
  afterAll(() => chain?.proc.kill())
  const pay = async (env: Awaited<ReturnType<typeof browser>>) => {
    const { nonce } = await readFlat(env, local)
    return flatPayment(env, local, safeTx({ to: getAddress(toHex(0x5678, { size: 20 })), nonce, value: 1n }))
  }

  it.each([24, 12] as WordCount[])('a new wallet with %i words comes back in another browser and pays', async (count) => {
    const first = await browser(), manager = session()
    // 24 unless the person chooses 12, before the address is shown
    let review = await prepareEnrollment(first, manager, local)
    expect(await walletKeys(first.db)).toMatchObject({ words: 24, checked: false, unwritten: true })
    const before = await recoveryWords(first, manager)
    if (count === 12) {
      await chooseWords(first, manager, local, 12)
      const stale = review
      review = await prepareEnrollment(first, manager, local)
      expect(review.safe).not.toBe(stale.safe)
      await expect(confirmEnrollment(first, manager, local, stale)).rejects.toThrow('address changed')
      // the refused attempt fixed the seed, as anything sent would have
      expect((await recoveryWords(first, manager)).replaceable).toBe(false)
    }
    const { words } = await recoveryWords(first, manager)
    expect(words).toHaveLength(count)
    if (count === 24) expect(words).toEqual(before.words)
    await markWordsChecked(first.db)
    // checked: the length stays, and so does the address
    await expect(chooseWords(first, manager, local, count === 24 ? 12 : 24)).rejects.toThrow('can’t be changed')
    const { safe, owner } = await confirmEnrollment(first, manager, local, review)
    expect(await walletKeys(first.db)).toMatchObject({ words: count, checked: true, enrolling: false, unwritten: false })
    await local.send(safe, '0x', parseEther('1'))
    expect((await pay(first)).status).toBe('success')

    const second = await browser(), other = session()
    const found = await findFromWords(second, other, local, words.map((w, i) => `${i + 1}. ${w}`).join('\n'))
    expect(found).toEqual({ chain: local.chain, owner, safe, words: count, state: 'live' })
    // only read so far
    expect(await walletKeys(second.db)).toBeNull()
    const back = await restoreWallet(second, other, local, found)
    expect(back).toMatchObject({ owner, safe })
    const [a, b] = await Promise.all([keysOf(first.db), keysOf(second.db)])
    expect(b.manager).toBe(a.manager)
    expect(b.publicKey).not.toBe(a.publicKey)
    expect(b.seed === a.seed).toBe(false)
    expect(await walletKeys(second.db)).toMatchObject({ checked: true, restoring: false })
    expect((await pay(second)).status).toBe('success')
    // the first browser's payment key is retired
    await expect(pay(first)).rejects.toThrow('no longer authorized')

    // neither the words nor the seed are on disk unsealed, nor on the object the screen holds
    for (const env of [first, second]) {
      await lock(env.db)
      const disk = await onDisk(env.db) + JSON.stringify(found)
      for (const secret of [a.managerSeed.slice(2), words.slice(0, 3).join(' '), words.slice(0, 3).join('","')]) expect(disk.includes(secret)).toBe(false)
    }
  }, 120_000)

  it('a wallet never created here is said to be absent, and is made from its words with the same address', async () => {
    const env = await browser(), manager = session()
    const words = (await manager.call<string[]>('managerWords', { seed: new Uint8Array(32).fill(0x7f) })).join(' ')
    const found = await findFromWords(env, manager, local, words)
    expect(found.state).toBe('absent')
    const review = await restoreWallet(env, manager, local, found) as Enrollment
    expect(await walletKeys(env.db)).toMatchObject({ enrolling: true, checked: true, unwritten: false })
    const made = await confirmEnrollment(env, manager, local, review)
    expect(made.safe).toBe(found.safe)
    // the seed behind a found wallet is used once
    await expect(restoreWallet(env, manager, local, found)).rejects.toThrow('Type your recovery words again')
    // a browser with a wallet takes no other in its place
    const again = await findFromWords(env, manager, local, words)
    await expect(restoreWallet(env, manager, local, again)).rejects.toThrow('already has a wallet')
  }, 60_000)

  it('a restoring that stopped midway goes on, also after another browser restored the wallet', async () => {
    const first = await browser(), manager = session()
    const { safe } = await setupFlat(first, manager, local)
    const text = (await recoveryWords(first, manager)).words.join(' ')
    const second = await browser(), third = await browser()
    const found = await findFromWords(second, manager, local, text)
    const cut = { ...local, send: async () => { throw new Error('cut') } } as Local
    const batch = vi.spyOn(cut, 'send')
    await expect(restoreWallet(second, manager, cut, found)).rejects.toThrow('cut')
    expect(batch).toHaveBeenCalledOnce()
    expect(await walletKeys(second.db)).toMatchObject({ restoring: true, checked: true })
    await expect(readFlat(second, local)).rejects.toThrow('finish device replacement')
    expect((await restoringWallet(second.db, local)).safe).toBe(safe)
    const kept = (await keysOf(second.db)).pending!.device.publicKey

    expect(await restoreWallet(third, manager, local, await findFromWords(third, manager, local, text))).toMatchObject({ safe })
    expect(await finishRestore(second, manager, local)).toMatchObject({ safe })
    const { publicKey, pending, restoring } = await keysOf(second.db)
    expect([publicKey, pending === undefined, restoring === undefined]).toEqual([kept, true, true])
    await expect(readFlat(third, local)).rejects.toThrow('no longer authorized')
    await expect(finishRestore(second, manager, local)).rejects.toThrow('no wallet to finish')
  }, 120_000)

  it('refuses a wallet whose manager or signers were changed since', async () => {
    const first = await browser(), manager = session(), env = await browser()
    const { safe, owner } = await setupFlat(first, manager, local)
    const text = (await recoveryWords(first, manager)).words.join(' ')
    const set = (address: string, slot: string, word: string) => chain.client.transport.request({ method: 'anvil_setStorageAt', params: [address, slot, word] })
    // the Safe's threshold (slot 4) is no longer its one signer's
    await set(safe, toHex(4, { size: 32 }), toHex(2, { size: 32 }))
    const found = await findFromWords(env, manager, local, text)
    expect(found.state).toBe('safe')
    await expect(restoreWallet(env, manager, local, found)).rejects.toThrow('Type your recovery words again')
    await set(safe, toHex(4, { size: 32 }), toHex(1, { size: 32 }))
    // a reset put the signer in its second era (slot 0's low word), where the words' key manages nothing
    const word = BigInt((await chain.client.getStorageAt({ address: owner, slot: toHex(0, { size: 32 }) }))!)
    await set(owner, toHex(0, { size: 32 }), toHex((word >> 64n << 64n) | 2n, { size: 32 }))
    expect((await findFromWords(env, manager, local, text)).state).toBe('manager')
    expect(await walletKeys(env.db)).toBeNull()
  }, 60_000)

  it('keeps an earlier wallet of 12 words as it was, and never says its words are checked', async () => {
    const seed = hexToBytes('0x9e885d952ad362caeb4efe34a8e91bd2')
    const spy = vi.spyOn(crypto, 'getRandomValues').mockImplementationOnce(((b: Uint8Array) => (b.set(seed), b)) as typeof crypto.getRandomValues)
    const env = await browser(), manager = session()
    spy.mockRestore()
    const key = bytesToHex(await manager.call<Uint8Array>('openFlatManager', { seed, derivation: EVM }))
    const found: Found = await findFromWords(env, manager, local, 'ozone drill grab fiber curtain grace pudding thank cruise elder eight picnic')
    const review = await restoreWallet(env, manager, local, found) as Enrollment
    // as an earlier version saved it: no marks beside the seed
    const { writeStrict } = await import('../src/lib/db')
    const { wordsChecked: _, ...old } = await keysOf(env.db)
    await writeStrict(env.db, 'settings', [{ key: 'flat-owner.v1', value: old }])
    expect(old.manager).toBe(key)
    const { words, checked, replaceable } = await recoveryWords(env, manager)
    expect([words.length, checked, replaceable]).toEqual([12, false, false])
    const again = await prepareEnrollment(env, manager, local)
    expect(again).toEqual(review)
    await confirmEnrollment(env, manager, local, again)
    expect((await keysOf(env.db)).managerSeed === bytesToHex(seed)).toBe(true)
    expect((await walletKeys(env.db))!.checked).toBe(false)
    await markWordsChecked(env.db)
    expect((await walletKeys(env.db))!.checked).toBe(true)
  }, 60_000)

  it('refuses a wrong count, a wrong word and a wrong checksum, repeating none of the words', async () => {
    const env = await browser(), manager = session()
    const refused = async (text: string) => findFromWords(env, manager, local, text).then(() => null, (e: unknown) => e as WordsError)
    for (const [text, reason, n] of [
      ['ozone drill grab', 'count', 3],
      ['ozone '.repeat(15), 'count', 15],
      ['ozone drill hunter2x ' + 'grab '.repeat(9), 'word', 3],
      ['drill ozone grab fiber curtain grace pudding thank cruise elder eight picnic', 'checksum', 0],
    ] as const) {
      const e = await refused(text)
      expect(e).toBeInstanceOf(WordsError)
      expect([e!.reason, e!.n]).toEqual([reason, n])
      expect(`${e} ${e!.stack}`).not.toMatch(/ozone|hunter2x|picnic/)
    }
    expect(await walletKeys(env.db)).toBeNull()
  })
})

// Record, then sign: every one-time signature goes through here.
//
// The core's KeyLogStore is synchronous and IndexedDB isn't, so the core's rules run twice around
// a durable write (core-wasm/src/lib.rs):
//   1. the core picks the slot from the uses the log holds and says which use to record
//   2. that use is written in a strict-durability transaction, and this waits until it completes;
//      the store refuses a second use of the same key (its key is chain, Safe, root, key index)
//   3. the uses are read back, and the core signs only if its rules find this use among them:
//      its store can't append, so a use missing from the durable log means no signature
// All three steps run under a Web Lock for the device key (its owner and slot), so two tabs can't
// pick the same key. The core reads the uses into the one-time machine (device/src/onetime.rs,
// which formal/device proves things about) and acts on its decision.
//
// The device key's stateless signatures (enrolments, Safe messages) go the same way, against its
// budget (`recordStatelessThen`, device/src/stateless.rs): the digest is recorded first, and the
// core signs only if the budget machine, over the records read back, says sign it.

import { treeDerivation } from './derivation'
import { bytesToHex, hexToBytes } from 'viem'
import { type AdminDeviceRecord, type Hex, type StatelessRecord, type TreeRecord, type UseRecord, signaturesOf, txDeviceOf, usesOf, writeStrict } from './db'
import { assertUnlocked } from './sealed'

export interface Core {
  call<T>(op: string, args?: unknown, progress?: (done: number, total: number) => void): Promise<T>
}

/** The uses of one tree as the core reads them: key index (8 bytes, big-endian) ‖ hash (32). */
export function encodeUses(uses: UseRecord[]): Uint8Array {
  const out = new Uint8Array(40 * uses.length)
  const dv = new DataView(out.buffer)
  uses.forEach((u, i) => {
    dv.setBigUint64(40 * i, BigInt(u.keyIndex))
    out.set(hexToBytes(u.hash), 40 * i + 8)
  })
  return out
}

export function lockName(device: Pick<AdminDeviceRecord, 'owner' | 'slot'>): string {
  return `winterlock-device-${device.owner.toLowerCase()}-${device.slot}`
}

export interface Signed {
  /** The owner signature data (slot, device, Safe, SafeTx words, WOTS signature, path). */
  data: Uint8Array
  slot: number
  keyIndex: number
  /** This key had already signed this same hash: the same signature again. */
  already: boolean
}

export class Refused extends Error {}

/**
 * Signs `tx` (the core's SafeTx encoding, whose hash is `hash` at `nonce`) with the tree's next
 * one-time key, recording the use durably first.
 */
export async function recordThenSign(
  db: IDBDatabase,
  core: Core,
  device: AdminDeviceRecord,
  tree: TreeRecord,
  tx: Uint8Array,
  nonce: number,
  hash: Hex,
  locks: LockManager = navigator.locks,
  beforeLast?: () => Promise<void>,
): Promise<Signed> {
  // a tree belongs to a slot and its setting (TreeRecord's device and generation)
  const at = { chain: tree.chain, safe: hexToBytes(tree.safe), root: hexToBytes(tree.root) }
  return locks.request(lockName(device), { mode: 'exclusive' }, async () => {
    // locked (lib/vault.ts): nothing is recorded or signed
    assertUnlocked(db)
    if (txDeviceOf(device) !== 'browser' || !device.seed || !tree.salt || !tree.cache) throw new Refused('A browser key and its tree are required to sign locally.')
    const derivation = treeDerivation(device, tree)
    // 1. pick
    const before = await usesOf(db, tree.chain, tree.safe, tree.root)
    let pick: { slot: number; already: boolean; keyIndex: number }
    try {
      pick = await core.call('pickUse', { ...at, start: tree.start, height: tree.height, nonce, hash: hexToBytes(hash), uses: encodeUses(before) })
    } catch (e) {
      throw new Refused((e as Error).message)
    }
    // 2. record, durably
    if (!pick.already) {
      // Check inside the same lock as the durable write, even if another tab
      // spent the first key after review. Retrying an existing hash is free.
      if (beforeLast && before.some(u => Math.floor(u.keyIndex / 2) === nonce - tree.start)) {
        await beforeLast()
        assertUnlocked(db)
      }
      const use: UseRecord = {
        chain: tree.chain,
        safe: tree.safe.toLowerCase(),
        root: tree.root.toLowerCase() as Hex,
        keyIndex: pick.keyIndex,
        nonce,
        slot: pick.slot,
        start: tree.start,
        hash: hash.toLowerCase() as Hex,
        at: Date.now(),
      }
      try {
        await writeStrict(db, 'uses', [use], 'add')
      } catch (e) {
        throw new Refused(`the key log refused to record one-time key ${pick.keyIndex}: ${(e as Error)?.message ?? e}. Nothing was signed.`)
      }
    }
    // 3. sign from what the durable log holds
    const after = await usesOf(db, tree.chain, tree.safe, tree.root)
    const common = { derivation, seed: hexToBytes(device.seed), chain: tree.chain, owner: hexToBytes(tree.owner), safe: at.safe, start: tree.start, salt: hexToBytes(tree.salt), cache: hexToBytes(tree.cache), uses: encodeUses(after), tx }
    const data = await core.call<Uint8Array>('adminSignTransaction', { ...common, slot: tree.device, setting: tree.generation })
    return { data, slot: pick.slot, keyIndex: pick.keyIndex, already: pick.already }
  })
}

/** A device key's stateless signatures as the core reads them: their digests (32 bytes each), in order. A record
 * whose digest isn't 32 bytes is damage: nothing signs from it. */
export function encodeDigests(records: StatelessRecord[]): Uint8Array {
  const out = new Uint8Array(32 * records.length)
  records.forEach((r, i) => {
    if (!r.digest || !/^0x[0-9a-f]{64}$/i.test(r.digest)) throw new Refused('the record of this key’s signatures is damaged: a record’s digest isn’t 32 bytes. Nothing was signed.')
    out.set(hexToBytes(r.digest), 32 * i)
  })
  return out
}

/** Display only. The core decides every signature, including retries at the limit. A phone
 * owns its own log: the browser cannot calculate a remaining budget for it. */
export async function deviceBudget(db: IDBDatabase, device: AdminDeviceRecord) {
  if (txDeviceOf(device) !== 'browser') return null
  const used = (await signaturesOf(db, device.publicKey)).length
  const left = Math.max(0, 20_000 - used)
  return { left, low: left <= 200 }
}

/** The lock over a device key's budget: its public key's, as the budget is the key's. */
export function budgetLockName(device: Pick<AdminDeviceRecord, 'publicKey'>): string {
  return `winterlock-budget-${device.publicKey.toLowerCase()}`
}

/**
 * A stateless signature of `digest` by this browser's device key, within its budget: under the
 * key's Web Lock, the core's budget machine says whether to record the digest first (refused
 * when the budget is spent); the record is written durably; `sign` gets the records read back and
 * signs only if the machine says sign over them.
 */
export async function recordStatelessThen<T>(
  db: IDBDatabase,
  core: Core,
  device: AdminDeviceRecord | { kind: 'flat'; publicKey: Hex; signer: 'device' | 'member' },
  digest: Uint8Array,
  rec: Pick<StatelessRecord, 'kind' | 'chain' | 'detail'>,
  sign: (records: Uint8Array) => Promise<T>,
  locks: LockManager = navigator.locks,
): Promise<T> {
  return locks.request(budgetLockName(device), { mode: 'exclusive' }, async () => {
    assertUnlocked(db)
    if (device.kind !== 'flat' && txDeviceOf(device) !== 'browser') throw new Refused('Offline keys cannot sign in this browser.')
    const before = encodeDigests(await signaturesOf(db, device.publicKey))
    let step: number
    try {
      step = await core.call<number>('statelessStep', { records: before, digest })
    } catch (e) {
      throw new Refused((e as Error).message)
    }
    if (step === 0 && device.kind === 'flat') throw new Refused('This key has reached its signature limit. Use a fresh key.')
    if (step === 0 && device.kind !== 'flat')
      throw new Refused(
        `This browser’s device key has given the 20,000 signatures it is rated for. It can’t sign new Safe messages or enrol new payment keys. Existing payment keys still work while they last. Pair a new browser profile in a free slot with your admin key. Verify it works on every Safe before you take this browser’s key out of slot ${device.slot} under “Your Winterlock signer’s slots”.`,
      )
    if (step !== 1 && step !== 2) throw new Refused(`the core answered step ${step} for this signature, which this app doesn’t know. Nothing was signed.`)
    if (step === 1) {
      const record: StatelessRecord = { ...rec, signer: device.kind === 'flat' ? device.signer : 'device', key: device.publicKey.toLowerCase() as Hex, digest: bytesToHex(digest), at: Date.now() }
      try {
        await writeStrict(db, 'stateless', [record], 'add')
      } catch (e) {
        throw new Refused(`the record of this key's signatures refused the signature: ${(e as Error)?.message ?? e}. Nothing was signed.`)
      }
    }
    const records = encodeDigests(await signaturesOf(db, device.publicKey))
    assertUnlocked(db)
    return sign(records)
  })
}

export const toHex = (b: Uint8Array) => bytesToHex(b)

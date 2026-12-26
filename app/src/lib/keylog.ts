// Reserve each stateless digest under its key's lock before signing.
import { bytesToHex, hexToBytes } from 'viem'
import { type Hex, type StatelessRecord, type UseRecord, signaturesOf, writeStrict } from './db'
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

export interface Signed {
  /** The owner signature data (D6 proof). */
  data: Uint8Array
  slot: number
  keyIndex: number
  /** This key had already signed this same hash: the same signature again. */
  already: boolean
}

export class Refused extends Error {}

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

/** The lock over a device key's budget: its public key's, as the budget is the key's. */
export function budgetLockName(device: { publicKey: Hex }): string {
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
  device: { kind: 'flat'; publicKey: Hex; signer: 'device' | 'member'; type?: 'leanSphincs160' },
  digest: Uint8Array,
  rec: Pick<StatelessRecord, 'kind' | 'chain' | 'detail'>,
  sign: (records: Uint8Array) => Promise<T>,
  locks: LockManager = navigator.locks,
): Promise<T> {
  return locks.request(budgetLockName(device), { mode: 'exclusive' }, async () => {
    assertUnlocked(db)
    if (device.kind !== 'flat') throw new Refused('Offline keys cannot sign in this browser.')
    const before = encodeDigests(await signaturesOf(db, device.publicKey))
    let step: number
    try {
      // A leanSPHINCS:160-v1 key has its own limit, which its own step carries.
      step = await core.call<number>(device.type === 'leanSphincs160' ? 'flatL160Step' : 'statelessStep', { records: before, digest })
    } catch (e) {
      throw new Refused((e as Error).message)
    }
    if (step === 0) throw new Refused('This key has reached its signature limit. Use a fresh key.')
    if (step !== 1 && step !== 2) throw new Refused(`the core answered step ${step} for this signature, which this app doesn’t know. Nothing was signed.`)
    if (step === 1) {
      const record: StatelessRecord = { ...rec, signer: device.signer, key: device.publicKey.toLowerCase() as Hex, digest: bytesToHex(digest), at: Date.now() }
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

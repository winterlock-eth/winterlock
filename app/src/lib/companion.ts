// The offline device owns the transaction seed, tree salts, budget and authoritative use log.
// The companion stores a verified public certificate and mirrors signed uses for stale-log checks.
import { type Hex, bytesToHex, concatBytes, hashMessage, hexToBytes, numberToBytes, stringToBytes } from 'viem'
import type { MessageView } from './dapp-ext'
import { adminWasm } from './admin'
import { type AdminDeviceRecord, type TreeRecord, treeId, txDeviceOf, usesOf, writeStrict } from './db'
import type { Env } from './flows'
import { Refused, lockName } from './keylog'
import { assertUnlocked } from './sealed'
import { treeUse } from './stale'
import type { CompanionAnswer } from '../wasm/admin'

type Exchange = (answer: CompanionAnswer, action: 'enroll' | 'sign' | 'message') => Promise<Uint8Array>
export const exchanges = new WeakMap<IDBDatabase, Exchange>()

export function requireCompanion(dev: AdminDeviceRecord) {
  if (!__COMPANION_PHONE__ || txDeviceOf(dev) !== 'phone' || dev.adminDevice !== 'phone' || dev.seed || dev.adminSeed || dev.keptLeaves)
    throw new Refused('This profile requires a compatible offline signer. No browser key can sign for it.')
}

/** Public coordinates are known before the first pairing has a device record. */
export type PhoneKey = Pick<AdminDeviceRecord, 'publicKey' | 'owner' | 'slot' | 'setting'>

export function phoneRequest(dev: PhoneKey, chain: number, safe: Hex, start: number, op: 0 | 1 | 2 | 3 = 0, payload: Uint8Array = new Uint8Array()) {
  // v1, a single outbound QR. Keep in sync with android/testtool/src/companion.rs.
  const u32 = (n: number) => numberToBytes(n, { size: 4 })
  const raw = concatBytes([
    Uint8Array.of(1, op), hexToBytes(dev.publicKey), u32(chain), hexToBytes(dev.owner), hexToBytes(safe),
    numberToBytes(dev.slot, { size: 1 }), u32(dev.setting), u32(start), payload,
  ])
  if (raw.length > 800) throw new Refused('This request is too large for a single phone QR code.')
  return raw
}

async function ask(db: IDBDatabase, dev: AdminDeviceRecord, chain: number, safe: Hex, start: number, op: 0 | 1 | 2 | 3 = 0, payload: Uint8Array = new Uint8Array()) {
  requireCompanion(dev)
  assertUnlocked(db)
  const exchange = exchanges.get(db)
  if (!exchange) throw new Refused('Open and unlock the companion to scan the phone’s answer.')
  const raw = phoneRequest(dev, chain, safe, start, op, payload)
  const answer = new (await adminWasm()).CompanionAnswer(raw)
  try {
    assertUnlocked(db)
    const result = await exchange(answer, op >= 2 ? 'message' : op === 1 ? 'sign' : 'enroll')
    assertUnlocked(db)
    return result
  } finally {
    answer.free()
  }
}

export async function phoneTree(db: IDBDatabase, dev: AdminDeviceRecord, chain: number, safe: Hex, start: number): Promise<TreeRecord> {
  const result = await ask(db, dev, chain, safe, start)
  return phoneTreeRecord(dev, chain, safe, start, result)
}

/** Both QR exchanges return the same verified root and public enrollment call. */
export function phoneTreeRecord(dev: PhoneKey, chain: number, safe: Hex, start: number, result: Uint8Array): TreeRecord {
  const root = bytesToHex(result.slice(0, 24))
  return {
    id: treeId(chain, safe, root), chain, safe, owner: dev.owner, device: dev.slot, generation: dev.setting,
    start, height: 10, root, phoneEnroll: bytesToHex(result.slice(24)), createdAt: Date.now(), relayerFirst: true,
  }
}

export function phoneSign(env: Env, dev: AdminDeviceRecord, tree: TreeRecord, fields: Uint8Array, nonce: number, hash: Hex, beforeLast?: () => Promise<void>) {
  return navigator.locks.request(lockName(dev), { mode: 'exclusive' }, async () => {
    // Refuse before displaying a QR request. Only returned signatures are
    // mirrored here. The phone owns the authoritative log.
    if (beforeLast) {
      const known = (await usesOf(env.db, tree.chain, tree.safe, tree.root)).filter(u => Math.floor(u.keyIndex / 2) === nonce - tree.start)
      if (known.length && !known.some(u => u.hash.toLowerCase() === hash.toLowerCase())) await beforeLast()
    }
    const data = await ask(env.db, dev, tree.chain, tree.safe, tree.start, 1, concatBytes([hexToBytes(tree.root), fields]))
    const use = await treeUse(env.core, tree, data)
    if (!use || use.nonce !== nonce || use.hash.toLowerCase() !== hash.toLowerCase())
      throw new Refused('The phone signature does not match the reviewed transaction and enrolled tree.')
    const prior = (await usesOf(env.db, tree.chain, tree.safe, tree.root)).find((u) => u.keyIndex === use.keyIndex)
    assertUnlocked(env.db)
    if (prior && prior.hash.toLowerCase() !== hash.toLowerCase()) throw new Refused('The phone and browser disagree about a one-time key. Stop using this slot.')
    if (!prior) await writeStrict(env.db, 'uses', [{
      ...use, chain: tree.chain, safe: tree.safe.toLowerCase(), root: tree.root.toLowerCase(), start: tree.start, at: Date.now(),
    }], 'add')
    assertUnlocked(env.db)
    return { data, slot: use.slot }
  })
}

// Send the content for independent hashing and review. A digest alone is never a request.
export function messageFields(chain: number, site: string, hash: Hex, view: MessageView) {
  const origin = stringToBytes(site)
  if (!/^[!-~]{1,255}$/.test(site)) throw new Refused('A readable site name is required for phone signing.')
  let body: Uint8Array
  if (view.typed?.data) {
    const { domain, types, message, primaryType } = view.typed.data
    const scalar = (name: string, type: string, value: unknown) => {
      if (typeof value === 'number' && !Number.isSafeInteger(value)) throw new Refused('Use exact integers for phone signing.')
      if (value == null || typeof value === 'object' || !/^(?:address|string|bool|bytes[0-9]*|uint[0-9]+)$/.test(type))
        throw new Refused('This phone supports flat EIP-712 messages with scalar fields only.')
      return [name, type, String(value)]
    }
    const fields = types[primaryType]
    if (!Array.isArray(fields) || !fields.length || !message || fields.length !== Object.keys(message).length)
      throw new Refused('Check all typed message fields before signing on the phone.')
    const allowed = { name: 'string', version: 'string', chainId: 'uint256', verifyingContract: 'address', salt: 'bytes32' }
    if (String(domain.chainId) !== String(chain) || Object.keys(domain).some(k => !Object.hasOwn(allowed, k)))
      throw new Refused('Phone signing requires a matching chain ID and a standard EIP-712 domain.')
    const domainFields = Object.entries(allowed).filter(([k]) => Object.hasOwn(domain, k)).map(([k, type]) => scalar(k, type, domain[k]))
    const values = fields.map(({ name, type }) => scalar(name, type, message[name]))
    body = stringToBytes(JSON.stringify([primaryType, domainFields, values]))
  } else {
    const text = view.text
    if (!text?.trim() || !/^[ -~\n]+$/.test(text) || text.length === 32 || hashMessage(text).toLowerCase() !== hash.toLowerCase())
      throw new Refused('Only complete, printable text messages are supported on the phone. Binary and 32-byte messages are refused.')
    body = stringToBytes(text)
  }
  return concatBytes([hexToBytes(hash), Uint8Array.of(origin.length), origin, body])
}

export function phoneMessage(env: Env, dev: AdminDeviceRecord, chain: number, safe: Hex, hash: Hex, site: string, view: MessageView) {
  const payload = messageFields(chain, site, hash, view)
  return navigator.locks.request(lockName(dev), { mode: 'exclusive' }, () =>
    ask(env.db, dev, chain, safe, 0, view.typed ? 3 : 2, payload))
}

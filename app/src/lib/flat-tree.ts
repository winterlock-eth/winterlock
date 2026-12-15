// Local D6 signing for a single live browser profile. A Web Lock serializes all
// tabs, IndexedDB commits the typed approval before signing, and the sealed
// descriptor detects missing or altered use records. A coherent rollback or
// a copied profile defeats this check. Never back up or restore signing trees.
import { type Address, type Hex, bytesToHex, bytesToNumber, hexToBytes, keccak256, numberToBytes } from 'viem'
import { type UseRecord, get, reserveFlatUse, setting, usesOf, writeStrict } from './db'
import { type Derivation, derivation, treeDerivation } from './derivation'
import { type Core, type Signed, Refused, encodeUses } from './keylog'
import { type SafeTx, encodeForCore } from './safe'
import { FLAT_TREE_PREFIX, PHONE_PROFILE, type Sealed, keyOf, openRecord } from './sealed'

type Env = { db: IDBDatabase; core: Core; phoneTree?: true }
type Placement = { safe: Address; start: number; height: number }
type Tree = Placement & { material: Hex }
type Device = { deviceDerivation?: Derivation; seed: Hex; publicKey: Hex; chain: number; pending?: unknown }

type Descriptor = Placement & {
  derivation?: Derivation
  chain: number
  issuerCtx: Hex
  device: Hex
  row: Hex
  salt: Hex
  root: Hex
  cacheHash: Hex
  logHash: Hex
  registration?: Hex
}

const cacheKey = (material: Hex) => 'flat-cache.v1:' + material

async function localDevice(db: IDBDatabase, phoneTree?: true) {
  if (!keyOf(db)) throw new Refused('Unlock this wallet first.')
  const device = phoneTree
    ? (await setting<{ device?: Device }>(db, PHONE_PROFILE))?.device
    : await setting<Device>(db, 'flat-owner.v1')
  if (!device?.seed || !device.publicKey || device.pending) throw new Refused('No active local device.')
  return device
}

/** Persist a fresh tree before asking the issuing device to register its material.
 * issuerCtx is the five-word ABI context of the issuing device, row the target. */
export async function createFlatTree(
  { db, core }: Env,
  placement: Placement & { issuerCtx: Uint8Array; row: bigint },
  progress?: (done: number, total: number) => void,
) {
  const built = await buildFlatTree(core, await localDevice(db), placement, progress)
  await writeStrict(db, 'settings', built.records, 'add')
  return built.tree
}

/** The companion commits the tree, cache and encrypted browser seed together. */
export async function buildFlatTree(
  core: Core, device: Device,
  { issuerCtx, row, safe, start, height }: Placement & { issuerCtx: Uint8Array; row: bigint },
  progress?: (done: number, total: number) => void,
) {
  issuerCtx = new Uint8Array(issuerCtx)
  if (bytesToNumber(issuerCtx.slice(0, 32)) !== device.chain) throw new Refused('Different device chain.')
  if (!Number.isSafeInteger(start) || start < 0 || start >= 2 ** 32 || !Number.isInteger(height) || height < 1 || height > 20)
    throw new Refused('Invalid tree start or height.')
  const salt = crypto.getRandomValues(new Uint8Array(32))
  const target = numberToBytes(row, { size: 16 })
  const built = await core.call<{ cache: Uint8Array; root: Uint8Array; material: Uint8Array }>('flatBuildTree', {
    derivation: derivation(device.deviceDerivation), seed: hexToBytes(device.seed), issuerCtx, row: target, safe: hexToBytes(safe), start, salt, height,
  }, progress)
  const material = bytesToHex(built.material)
  const root = bytesToHex(built.root)
  const value: Descriptor = {
    derivation: derivation(device.deviceDerivation), chain: device.chain, device: device.publicKey, issuerCtx: bytesToHex(issuerCtx), row: bytesToHex(target),
    safe, start, height, salt: bytesToHex(salt), root, cacheHash: keccak256(built.cache), logHash: keccak256('0x'),
  }
  // Keep the large public cache separate so each reservation rewrites only the small sealed descriptor.
  const records = [
    { key: FLAT_TREE_PREFIX + material, value },
    { key: cacheKey(material), value: built.cache },
  ]
  return { records, tree: { material, root, safe, start, height } }
}

function logHash(records: UseRecord[]) {
  for (const r of records) {
    if (!Number.isSafeInteger(r.keyIndex) || r.keyIndex < 0 || !/^0x[0-9a-f]{64}$/.test(r.hash))
      throw new Refused('Damaged one-time key record.')
  }
  // IndexedDB returns this range in ascending index order, even for out-of-order nonces.
  return keccak256(encodeUses(records))
}

/** The caller checks the live D6 row, profile and permissions. ctx is that
 * row's context, including its registration stamp, which we pin on first use.
 * Recheck the live issuer and slot policy under the lock before reserving.
 * Never accept a digest or a log from the caller. */
export async function signFlatTree(
  { db, core, phoneTree }: Env,
  { material, safe, start, height, ctx }: Tree & { ctx: Uint8Array },
  payment: SafeTx,
  validate: (issuer: Hex, slot: number) => Promise<void>,
): Promise<Signed> {
  const tx = encodeForCore(payment)
  const nonce = Number(payment.nonce)
  ctx = new Uint8Array(ctx)
  material = material.toLowerCase() as Hex
  const key = FLAT_TREE_PREFIX + material
  if (!navigator.locks) throw new Refused('Web Locks are required for one-time keys.')
  return navigator.locks.request('winterlock-' + key, { mode: 'exclusive' }, async () => {
    const device = await localDevice(db, phoneTree)
    const raw = await get<{ key: string; sealed: Sealed; value?: Descriptor }>(db, 'settings', key)
    if (!raw?.sealed || raw.value !== undefined) throw new Refused('Missing sealed local tree.')
    const { value: tree } = await openRecord(db, 'settings', raw)
    const registration = bytesToHex(ctx)
    // ABI context words 0..2 are chain, member and plan. Word 3 is the row.
    if (!tree || tree.device !== device.publicKey || tree.chain !== device.chain ||
        tree.safe.toLowerCase() !== safe.toLowerCase() || tree.start !== start || tree.height !== height ||
        bytesToHex(hexToBytes(tree.issuerCtx).slice(0, 96)) !== bytesToHex(ctx.slice(0, 96)) || tree.row !== bytesToHex(ctx.slice(112, 128)) ||
        (tree.registration !== undefined && tree.registration !== registration))
      throw new Refused('Tree placement or registration changed.')
    const path = treeDerivation(device, tree)
    const cache = await setting<Uint8Array>(db, cacheKey(material))
    if (!cache || keccak256(cache) !== tree.cacheHash) throw new Refused('Missing or damaged local tree cache.')
    const { chain, root } = tree
    const before = await usesOf(db, chain, safe, root)
    if (logHash(before) !== tree.logHash) throw new Refused('Missing or altered one-time key history.')
    const common = { ctx, safe: hexToBytes(safe), start, cache, tx }
    const pick = await core.call<{ already: boolean; keyIndex: number; digest: Uint8Array }>('flatTreeUse', { ...common, uses: encodeUses(before) })
    const { already, keyIndex } = pick
    const slot = keyIndex % 2
    // Check inside the same lock as the durable reservation, including on
    // exact retries. No untrusted network call can undo a committed use.
    await validate(tree.issuerCtx, slot)
    const hash = bytesToHex(pick.digest)
    if (!already) {
      const use = { chain, safe: safe.toLowerCase(), root, keyIndex, nonce, slot, start, hash, at: Date.now() }
      tree.registration = registration
      tree.logHash = logHash([...before, use].sort((a, b) => a.keyIndex - b.keyIndex))
      await reserveFlatUse(db, key, raw.sealed, tree, use)
    }
    const after = await usesOf(db, chain, safe, root)
    if (logHash(after) !== tree.logHash || !after.some(u => u.keyIndex === keyIndex && u.hash === hash))
      throw new Refused('The one-time key reservation was not read back.')
    if (!keyOf(db)) throw new Refused('Unlock this wallet first.')
    // WASM independently recomputes the typed vote and refuses absent reservations.
    const data = await core.call<Uint8Array>('flatSignTree', {
      ...common, derivation: path, seed: hexToBytes(device.seed), issuerCtx: hexToBytes(tree.issuerCtx), salt: hexToBytes(tree.salt), uses: encodeUses(after),
    })
    return { data, slot, keyIndex, already }
  })
}

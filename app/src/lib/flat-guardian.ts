// Independent, local-only recovery custody. The only input across origins is
// public JSON. Never accept a caller's digest, operation number or ABI bytes.
import {
  type Address, type Hex, bytesToHex, encodeAbiParameters, getAddress, hexToBytes,
  isAddress, parseAbiParameters, zeroAddress, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { flatMember } from './flat-address'
import { get, writeStrict } from './db'
import { EVM } from './derivation'
import { EMPTY_HEAD, INITIAL_ERA, RECOVERY_ERA, flatRotation, writeDigest } from './flat-bootstrap'
import { FLAT_DEADLINE_WINDOW, parseDeadline } from './flat-deadline'
import { FLAT_VAULT_LOCK, type Env, context } from './flat-owner'
import { recordStatelessThen } from './keylog'
import { type Sealed, assertUnlocked, keyOf, openRecord } from './sealed'

const SETTING = 'flat-guardian.v1'
const ROW = 2n << 64n
const ORIGINAL = manifest.profiles.leanSphincsOriginal.id as Hex
// The requester names each chain's deadline from its latest block. The guardian
// has no chain view: it refuses only a deadline further ahead of its own clock
// than one window, with this much allowance for clocks that differ.
const CLOCK_ALLOWANCE = 600n

interface Guardian {
  seed: Hex
  derivation: typeof EVM
  publicKey: Hex
  owner?: Address
  rotated?: Hex
  chains: number[]
  successor?: Hex
}

function word(value: unknown): Hex {
  if (typeof value !== 'string' || !/^0x[0-9a-fA-F]{64}$/.test(value) || value === zeroHash)
    throw new Error('Expected a nonzero 32-byte value.')
  return value.toLowerCase() as Hex
}

async function load(db: IDBDatabase) {
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the guardian first.')
  for (const key of ['flat-chains.v1', 'flat-owner.v1', 'flat-phone.v1']) {
    if (await get(db, 'settings', key)) throw new Error('Use a separate browser profile for the guardian.')
  }
  const raw = await get<{ key: string; sealed?: Sealed; value?: Guardian }>(db, 'settings', SETTING)
  if (!raw) return
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid guardian seal.')
  const { value } = await openRecord(db, 'settings', raw)
  if (!value || value.derivation !== EVM || !Array.isArray(value.chains)) throw new Error('Invalid guardian record.')
  return value
}

export async function openGuardian({ db, core }: Env): Promise<Hex> {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const saved = await load(db)
    const seed = saved ? hexToBytes(word(saved.seed)) : crypto.getRandomValues(new Uint8Array(32))
    try {
      const publicKey = word(bytesToHex(await core.call<Uint8Array>('flatOriginalKey', { seed })))
      if (saved) {
        if (saved.publicKey !== publicKey) throw new Error('Guardian key mismatch.')
      } else {
        const value: Guardian = { seed: bytesToHex(seed), derivation: EVM, publicKey, chains: [] }
        await writeStrict(db, 'settings', [{ key: SETTING, value }], 'add')
      }
      return publicKey
    } finally {
      seed.fill(0)
    }
  })
}

function recoveryKey(guardian: Hex) {
  return { profile: ORIGINAL, material: guardian, scope: zeroAddress, start: 0n, height: 0, rights: 32 }
}

function requestedDeadline(value: unknown) {
  const deadline = parseDeadline(value)
  if (deadline > BigInt(Math.floor(Date.now() / 1000)) + FLAT_DEADLINE_WINDOW + CLOCK_ALLOWANCE)
    throw new Error('The request deadline is too far ahead. Check the clocks on both computers.')
  return deadline
}

// The verified bootstrap plan determines the prior era. The request names
// only its proposed successor era, with no JSON number rounding.
function proposedEra(value: unknown) {
  if (typeof value !== 'string' || !/^[1-9][0-9]{0,19}$/.test(value)) throw new Error('Invalid reset era.')
  const era = BigInt(value)
  if (era >= (1n << 64n) || era <= INITIAL_ERA || era - INITIAL_ERA > (1n << 32n))
    throw new Error('Reset era must advance by 1 to 4,294,967,296.')
  return era
}

function parseRequest(item: Record<string, unknown>, publicKey: Hex) {
  const { kind, chain } = item
  if (kind !== 'enroll' && kind !== 'release') throw new Error('Unknown guardian operation.')
  const fields = ['kind', 'chain', 'owner', 'manager', 'rotated', 'plan', 'stamp', 'guardian', 'deadline']
  if (kind === 'release') fields.push('successor', 'nextEra')
  if (Object.keys(item).length !== fields.length || !fields.every(k => Object.hasOwn(item, k)))
    throw new Error('Unexpected guardian request fields.')
  if (chain !== 31337 && chain !== 31338) throw new Error('Expected a local Anvil chain.')
  if (typeof item.owner !== 'string' || !isAddress(item.owner)) throw new Error('Invalid member address.')
  const owner = getAddress(item.owner)
  const guardian = word(item.guardian)
  if (guardian !== publicKey) throw new Error('This request names a different guardian.')
  const manager = word(item.manager)
  const rotated = word(item.rotated)
  const successor = kind === 'release' ? word(item.successor) : undefined
  const nextEra = kind === 'release' ? proposedEra(item.nextEra) : undefined
  const deadline = requestedDeadline(item.deadline)
  const keys = [manager, rotated, guardian]
  if (successor) keys.push(successor)
  if (new Set(keys).size !== keys.length) throw new Error('The manager, guardian and successor keys must all be distinct.')
  if (flatMember(manager).owner !== owner) throw new Error('The initial manager does not match the member.')
  const root = flatRotation(chain, owner, manifest.profiles.leanSphincsF.id as Hex, manager, ORIGINAL, rotated)
  const stamp = successor ? root.grantStamp(ROW, EMPTY_HEAD, recoveryKey(guardian)) : root.stamp
  if (word(item.plan) !== root.plan || word(item.stamp) !== stamp) throw new Error('Unexpected plan or registration.')
  return { chain, owner, rotated, guardian, successor, nextEra, deadline, plan: root.plan, stamp }
}

function parse(request: string, publicKey: Hex) {
  if (request.length > 4096) throw new Error('Guardian request too long.')
  const input: unknown = JSON.parse(request)
  if (!Array.isArray(input) || !input.length || input.length > 2) throw new Error('Expected one or two local requests.')
  const requests = input.map(item => {
    if (!item || typeof item !== 'object') throw new Error('Invalid guardian request.')
    return parseRequest(item, publicKey)
  })
  const { owner, rotated, successor, nextEra } = requests[0]
  if (requests.some(r => r.owner !== owner || r.rotated !== rotated || r.successor !== successor || r.nextEra !== nextEra))
    throw new Error('All chains must request the same operation, member, successor and era.')
  const chains = requests.map(r => r.chain)
  if (new Set(chains).size !== chains.length) throw new Error('Duplicate chain.')
  return { owner, rotated, successor, nextEra, chains, requests }
}

export function reviewGuardian(request: string, publicKey: Hex) {
  const { owner, rotated, successor, nextEra, chains } = parse(request, publicKey)
  return { owner, rotated, successor, nextEra, chains, request }
}

function intent({ chain, owner, guardian, successor, nextEra, deadline, plan, stamp }: ReturnType<typeof parseRequest>) {
  const ctx = context(chain, owner, plan, successor ? ROW : 0n, stamp)
  const key = recoveryKey(guardian)
  if (!successor) {
    const body = encodeAbiParameters(parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'),
      [ROW, zeroHash, 0n, 0n, key.profile, key.material, key.scope, key.start, key.height, key.rights, deadline])
    return { ctx, op: 2, body: hexToBytes(body) }
  }
  // The head after the first write to group 2. A later write or retirement
  // makes this release unusable, even with the same key.
  const head = writeDigest(ROW, EMPTY_HEAD, key)
  const body = encodeAbiParameters(parseAbiParameters('bytes32,uint64,uint64,uint64,uint128,bytes32,bytes32,uint64'),
    [head, 0n, 1n, nextEra!, 0n, ORIGINAL, successor, deadline])
  return { ctx, op: 4, body: hexToBytes(body) }
}

export async function signGuardian({ db, core }: Env, request: string): Promise<string> {
  return navigator.locks.request(FLAT_VAULT_LOCK, { mode: 'exclusive' }, async () => {
    const key = await load(db)
    if (!key) throw new Error('Open the guardian first.')
    const { publicKey } = key
    const { owner, rotated, successor, nextEra, chains, requests } = parse(request, publicKey)
    if (key.owner && (key.owner !== owner || key.rotated !== rotated)) throw new Error('This guardian already serves a different member or manager.')
    if (successor) {
      if (nextEra !== RECOVERY_ERA) throw new Error('This guardian cannot skip reset eras.')
      if (chains.some(chain => !key.chains.includes(chain))) throw new Error('This guardian has not enrolled on that chain.')
      if (key.successor && key.successor !== successor) throw new Error('This guardian already chose a different successor.')
      key.successor = successor
    } else {
      key.owner = owner
      key.rotated = rotated
      key.chains = [...new Set([...key.chains, ...chains])]
    }
    // Reserve the choice before producing even the first signature. A crash
    // or a retry on only the lagging chain must keep the same successor.
    await writeStrict(db, 'settings', [{ key: SETTING, value: key }])
    const replies = []
    const seed = hexToBytes(word(key.seed))
    try {
      for (const item of requests) {
        const { chain, deadline } = item
        const operation = intent(item)
        const digest = await core.call<Uint8Array>('flatOperationDigest', operation)
        const proof = await recordStatelessThen(
          db, core, { kind: 'flat', signer: 'member', publicKey }, digest,
          { kind: successor ? 'flat-release' : 'flat-possession', chain, detail: owner },
          records => core.call<Uint8Array>('flatOriginalOperation', { seed, publicKey: hexToBytes(publicKey), ...operation, records }),
        )
        replies.push({ chain, deadline: String(deadline), digest: bytesToHex(digest), proof: bytesToHex(proof) })
      }
      return JSON.stringify(replies)
    } finally {
      seed.fill(0)
    }
  })
}

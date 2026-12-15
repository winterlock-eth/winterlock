import { type Hex, concatHex, hexToBytes, keccak256, padHex, stringToHex, toHex, zeroAddress, zeroHash } from 'viem'
import { expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { flatMember } from '../src/lib/flat-address'
import { type StatelessRecord, all, get, writeStrict } from '../src/lib/db'
import { EMPTY_HEAD, flatRotation } from '../src/lib/flat-bootstrap'
import { openGuardian, reviewGuardian, signGuardian } from '../src/lib/flat-guardian'
import { lock, unlock } from '../src/lib/vault'
import { directCore, freshDb, rand, TEST_PASSWORD, wasm } from './flat-helpers'

const original = manifest.profiles.leanSphincsOriginal.id as Hex
const key = () => toHex(rand(32))
const manager = key()
const rotated = key()
const successor = key()
// As the requester names it: the latest block's timestamp plus one window.
const deadline = String(BigInt(Math.floor(Date.now() / 1000)) + 3600n)

function request(chain: number, guardian: Hex, next?: Hex, initial = manager, current = rotated) {
  const { owner } = flatMember(initial)
  const rotation = flatRotation(chain, owner, manifest.profiles.leanSphincsF.id as Hex, initial, original, current)
  const stamp = next ? rotation.grantStamp(2n << 64n, EMPTY_HEAD, {
    profile: original, material: guardian, scope: zeroAddress, start: 0n, height: 0, rights: 32,
  }) : rotation.stamp
  return { chain, owner, manager: initial, rotated: current, plan: rotation.plan, stamp, guardian, deadline,
    kind: next ? 'release' : 'enroll', successor: next, nextEra: next ? '2' : undefined }
}

// Independent static-word encoding of FlatOwner.editDigest and resetDigest.
function expected(r: ReturnType<typeof request>) {
  const hash = (...words: (Hex | bigint | number)[]) =>
    keccak256(concatHex(words.map(w => padHex(typeof w === 'string' ? w : toHex(w), { size: 32 }))))
  const domain = hash(keccak256(stringToHex('Winterlock.flat.v1')), r.chain, r.owner, r.plan)
  const row = 2n << 64n
  const key = [original, r.guardian, 0, 0, 0, 32]
  const until = BigInt(r.deadline)
  if (!r.successor) return hash(domain, 2, 0, r.stamp, hash(row, 0, 0, 0, ...key, until))
  const head = hash(keccak256(stringToHex('Winterlock.write.v1')), 0, 0, 0, row, ...key)
  return hash(domain, 4, row, r.stamp, hash(head, 0, 1, BigInt(r.nextEra!), 0, original, r.successor, until))
}

it('seals an independent key, refuses wallet state and never creates a key at signing time', async () => {
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  await expect(signGuardian(env, '[]')).rejects.toThrow('Open the guardian')
  const guardian = await openGuardian(env)
  const raw = await get<Record<string, unknown>>(db, 'settings', 'flat-guardian.v1')
  expect(raw?.sealed).toBeDefined()
  expect(raw?.value).toBeUndefined()
  await lock(db)
  await expect(openGuardian(env)).rejects.toThrow('locked')
  await expect(signGuardian(env, '[]')).rejects.toThrow('locked')
  await unlock(db, TEST_PASSWORD)
  expect(await openGuardian(env)).toEqual(guardian)
  const second = { db: (await freshDb()).db, core: directCore() }
  expect(await openGuardian(second)).not.toBe(guardian)
  for (const [wallet, setting] of [[env, 'flat-owner.v1'], [second, 'flat-chains.v1']] as const) {
    await writeStrict(wallet.db, 'settings', [{ key: setting, value: {} }])
    await expect(openGuardian(wallet)).rejects.toThrow('separate browser profile')
    await expect(signGuardian(wallet, '[]')).rejects.toThrow('separate browser profile')
  }
})

it('rejects unrecognized roles, unbound context and conflicting chain requests before signing', async () => {
  const env = { db: (await freshDb()).db, core: directCore() }
  const guardian = await openGuardian(env)
  const a = request(31337, guardian)
  const b = request(31338, guardian, successor)
  const bad = [
    null, [], [a, a], [a, b], [a, b, b], [request(1, guardian)], [request(31337, guardian, key()), b],
    [a, request(31338, guardian, undefined, key())], [a, request(31338, guardian, undefined, manager, key())],
    ...[{ kind: 'vote' }, { rights: 31 }, { digest: key() }, { guardian: key() }, { successor }, { manager: key() }, { nextEra: '2' },
      { owner: zeroAddress }, { stamp: key() }, { plan: key() }, { stamp: '0x1' }].map(change => [{ ...a, ...change }]),
    ...[guardian, rotated, manager, zeroHash, undefined].map(successor => [{ ...b, successor }]),
    ...[undefined, 2, '0', '1', '02', ' 2', '2.0', '4294967298', '18446744073709551615', '18446744073709551616']
      .map(nextEra => [{ ...b, nextEra }]),
    [{ ...b, currentEra: '1' }], [{ ...b, label: 'era 2' }],
    // A guardian never signs a release that outlives one window by its own clock.
    ...[undefined, 1700000000, '0', '01', '18446744073709551616', String(BigInt(deadline) + 3600n)]
      .map(deadline => [{ ...a, deadline }]),
    [request(31337, guardian, successor), { ...b, nextEra: '3' }],
  ]
  for (const item of bad) {
    const json = JSON.stringify(item)
    expect(() => reviewGuardian(json, guardian)).toThrow()
    await expect(signGuardian(env, json)).rejects.toThrow()
  }
  await expect(signGuardian(env, JSON.stringify([b]))).rejects.toThrow('not enrolled')
  expect(await all(env.db, 'stateless')).toEqual([])
})

it('shows a bounded era skip but reserves and signs only an immediate successor', async () => {
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const guardian = await openGuardian(env)
  await signGuardian(env, JSON.stringify([request(31337, guardian)]))
  for (const nextEra of ['3', '4294967297']) {
    const raw = JSON.stringify([{ ...request(31337, guardian, key()), nextEra }])
    expect(reviewGuardian(raw, guardian).nextEra).toBe(BigInt(nextEra))
    await expect(signGuardian(env, raw)).rejects.toThrow('skip reset eras')
  }
  expect(await all(db, 'stateless')).toHaveLength(1)
  const release = request(31337, guardian, successor)
  const raw = JSON.stringify([release])
  expect(reviewGuardian(raw, guardian).nextEra).toBe(2n)
  expect(JSON.parse(await signGuardian(env, raw))[0].digest).toBe(expected(release))
})

it('logs and signs each chain independently, pinning one successor across interruption and retries', async () => {
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  const guardian = await openGuardian(env)
  const sign = (...items: ReturnType<typeof request>[]) => signGuardian(env, JSON.stringify(items))
  const enroll = [request(31337, guardian), request(31338, guardian)]
  const release = [request(31337, guardian, successor), request(31338, guardian, successor)]
  const accepted = JSON.parse(await sign(...enroll))
  await expect(sign(request(31337, guardian, undefined, key()))).rejects.toThrow('different member')
  await expect(sign(request(31337, guardian, undefined, manager, key()))).rejects.toThrow('different member')
  const failing = { db, core: { ...env.core, call: async () => { throw new Error('Interrupted') } } }
  await expect(signGuardian(failing, JSON.stringify(release))).rejects.toThrow('Interrupted')
  await lock(db)
  await unlock(db, TEST_PASSWORD)
  await expect(sign(request(31338, guardian, key()))).rejects.toThrow('different successor')
  const first = JSON.parse(await sign(release[0]))
  const lagging = JSON.parse(await sign(release[1]))
  const replies = [...accepted, ...first, ...lagging]
  expect(replies.map(r => r.chain)).toEqual([31337, 31338, 31337, 31338])
  expect(replies.map(r => r.digest)).toEqual([...enroll, ...release].map(expected))
  for (const { digest, proof } of replies)
    expect(wasm.stateless_verify(hexToBytes(guardian), hexToBytes(digest), hexToBytes(proof))).toBe(true)
  expect(replies.map(r => r.deadline)).toEqual(replies.map(() => deadline))
  expect(JSON.parse(await sign(release[1]))[0].digest).toBe(lagging[0].digest)
  const records = await all<StatelessRecord>(db, 'stateless')
  expect(records).toHaveLength(4)
  for (const [i, { digest, chain }] of replies.entries())
    expect(records).toContainEqual(expect.objectContaining({ key: guardian, digest, chain, kind: i < 2 ? 'flat-possession' : 'flat-release' }))
}, 60_000)

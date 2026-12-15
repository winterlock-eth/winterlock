import { existsSync } from 'node:fs'
import { expect, it, onTestFinished } from 'vitest'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { assertWalletProfile } from '../src/lib/browser-profile'
import { all, commitPhoneProfile, get, setting, wipe } from '../src/lib/db'
import { connectFlat } from '../src/lib/flat-owner'
import { phoneSetup } from '../src/lib/phone-pair'
import { phoneAction } from '../src/lib/phone-wallet'
import { FLAT_TREE_PREFIX, PHONE_PROFILE, type Sealed, dropKey } from '../src/lib/sealed'
import { directCore, freshDb, rand } from './flat-helpers'

function setup(cold: boolean) {
  return Uint8Array.of(cold ? 0x43 : 0x48, ...rand(32), ...(cold ? rand(32) : new Uint8Array(32)))
}

it('accepts only a tagged public setup with material for the chosen profile', () => {
  const cold = setup(true)
  const hot = setup(false)
  expect(phoneSetup(cold).cold).toBe(true)
  expect(phoneSetup(hot).cold).toBe(false)
  for (const data of [
    new Uint8Array(), cold.slice(0, 64), Uint8Array.of(...cold, 1),
    Uint8Array.of(0x43, ...hot.slice(1)), Uint8Array.of(0x48, ...cold.slice(1)),
    Uint8Array.of(0x44, ...cold.slice(1)), Uint8Array.of(0x48, ...new Uint8Array(64)),
  ]) expect(() => phoneSetup(data)).toThrow('public setup')
})

it('rejects stale phone state and a concurrent wipe, including the tree cache', async () => {
  const { db } = await freshDb()
  onTestFinished(() => db.close())
  await commitPhoneProfile(db, { id: 'first' })
  const raw = await get<{ sealed: Sealed }>(db, 'settings', PHONE_PROFILE)
  expect(raw).not.toHaveProperty('value')
  expect(raw?.sealed).toBeDefined()
  await commitPhoneProfile(db, { id: 'next' }, raw!.sealed)
  await expect(commitPhoneProfile(db, { id: 'old' }, raw!.sealed)).rejects.toThrow()
  expect(await setting(db, PHONE_PROFILE)).toEqual({ id: 'next' })
  const latest = await get<{ sealed: Sealed }>(db, 'settings', PHONE_PROFILE)
  await wipe(db)
  await expect(commitPhoneProfile(db, { id: 'old' }, latest!.sealed)).rejects.toThrow()
  await expect(commitPhoneProfile(db, { id: 'new' }, undefined, [{ key: 'flat-cache.v1:test', value: 'public' }])).rejects.toThrow()
  expect(await all(db, 'settings')).toEqual([])
})

const local = it.skipIf(!existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json') && process.env.FLAT_OWNER_TESTS !== '1')
for (const cold of [true, false]) {
  local(`keeps an exclusive sealed ${cold ? 'phone' : 'browser'} payment profile and refuses stale approvals`, async () => {
    const { proc, url } = await startFlatLocal()
    onTestFinished(() => { proc.kill() })
    const { db } = await freshDb()
    onTestFinished(() => db.close())
    const env = { db, core: directCore() }
    const chain = await connectFlat(url)
    const begin = { kind: 'start', setup: setup(cold) } as const
    await expect(phoneAction(env, { ...chain, chain: 31338 }, begin)).rejects.toThrow('31337')
    await expect(phoneAction(env, { ...chain, relayer: 'http://127.0.0.1:8080' }, begin)).rejects.toThrow('direct')
    const view = (await phoneAction(env, chain, begin))!
    expect(view.pair.cold).toBe(cold)
    expect(view.pair.request).toMatch(cold ? /^WLF2:P:C:/ : /^WLF2:P:H:/)
    expect(await get(db, 'settings', 'flat-owner.v1')).toBeUndefined()
    const kept = await setting(db, PHONE_PROFILE)
    expect(kept).not.toHaveProperty('managerSeed')
    expect(Object.hasOwn(kept as object, 'device')).toBe(!cold)
    const records = await all<{ key: string }>(db, 'settings')
    const trees = records.filter(r => r.key.startsWith(FLAT_TREE_PREFIX))
    expect(trees).toHaveLength(cold ? 0 : 1)
    for (const r of records.filter(r => r.key === PHONE_PROFILE || trees.includes(r))) {
      expect(r).toHaveProperty('sealed')
      expect(r).not.toHaveProperty('value')
    }
    for (const role of ['ordinary', 'fixture', 'guardian', 'chains'] as const)
      await expect(assertWalletProfile(db, role)).rejects.toThrow('separate profile')
    await expect(phoneAction(env, chain, begin)).rejects.toThrow('already exists')
    const reply = new Uint8Array(9320)
    await expect(phoneAction(env, chain, { kind: 'pair', id: 'old', reply })).rejects.toThrow('review changed')
    await expect(phoneAction(env, chain, { kind: 'pair', id: view.id, reply })).rejects.toThrow()
    expect(await chain.client.getCode({ address: view.pair.owner })).toBeUndefined()
    expect(await chain.client.getCode({ address: view.pair.safe })).toBeUndefined()
    expect((await phoneAction(env, chain, { kind: 'open' }))?.pair.request).toBe(view.pair.request)
    dropKey(db)
    await expect(phoneAction(env, chain, { kind: 'open' })).rejects.toThrow('Unlock')
  }, 45_000)
}

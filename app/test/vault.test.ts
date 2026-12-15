// A password protects local settings and keys across tabs and extension sessions.

import { IDBFactory } from 'fake-indexeddb'
import { toHex } from 'viem'
import { afterEach, describe, expect, it, vi } from 'vitest'
import { all, get, openDb, putSetting, setting, writeStrict } from '../src/lib/db'
import { recordStatelessThen } from '../src/lib/keylog'
import { LockedError } from '../src/lib/sealed'
import { ITERATIONS, WrongPassword, autoLockOf, changePassword, checkNewPassword, createVault, deleteEverything, dueToLock, lock, lockedBy, newPasswordProblem, resumeVault, setAutoLock, touch, unlock, vaultRecord, vaultView } from '../src/lib/vault'
import { directCore, freshDb, rand, randAddress } from './helpers'

const PW = 'a test password'
const hex = (n: number) => toHex(rand(n))


const key = 'flat-owner.v1'
const device = () => ({ seed: hex(16), paymentSeed: hex(32) })
const rawDevice = (db: IDBDatabase) => get<any>(db, 'settings', key)
const localKeys = (db: IDBDatabase) => setting<ReturnType<typeof device>>(db, key)

/** Records as an app from before the password kept them: in the clear, written past db.ts. */
function putRaw(db: IDBDatabase, store: string, recs: unknown[]): Promise<void> {
  return new Promise((res, rej) => {
    const t = db.transaction(store, 'readwrite')
    for (const r of recs) t.objectStore(store).put(r)
    t.oncomplete = () => res()
    t.onerror = () => rej(t.error)
  })
}

describe('the password', () => {
  it('600,000 rounds by default; the record holds the salt, the count, a check value and the wrapped key, no key', async () => {
    const db = await openDb(new IDBFactory())
    expect(ITERATIONS).toBeGreaterThanOrEqual(600_000)
    await createVault(db, PW)
    const r = (await vaultRecord(db))!
    expect(r).toMatchObject({ v: 1, kdf: 'PBKDF2-SHA-256', iterations: ITERATIONS })
    expect(r.salt).toMatch(/^0x[0-9a-f]{32}$/)
    expect(r.check).toMatch(/^0x[0-9a-f]{64}$/)
    expect(r.wrapped).toMatch(/^0x[0-9a-f]{96}$/) // 32 bytes and the tag
    expect(vaultView(db)).toEqual({ status: 'unlocked', plain: false })
    // a second password is refused: one main key per browser
    await expect(createVault(db, 'another password')).rejects.toThrow(/in another window just now/)
  })

  it('is at least 8 characters, typed the same twice', () => {
    expect(() => checkNewPassword('1234567')).toThrow(/at least 8 characters/)
    expect(() => checkNewPassword('12345678', '12345679')).toThrow('The two passwords differ.')
    expect(() => checkNewPassword('12345678', '12345678')).not.toThrow()
    // what the first password's screen shows, and clears once it no longer holds
    expect(newPasswordProblem('1234567', '1234567')).toBe('short')
    expect(newPasswordProblem('1234567')).toBe('short')
    expect(newPasswordProblem('12345678', '1234567')).toBe('differ')
    expect(newPasswordProblem('12345678', '12345678')).toBeNull()
    expect(newPasswordProblem('12345678')).toBeNull()
    // characters, not UTF-16 units
    expect(newPasswordProblem('😀😀😀😀😀😀😀')).toBe('short')
  })

  it('a wrong password is told as such; the right one unlocks a new page (a new connection)', async () => {
    const factory = new IDBFactory()
    const db = await openDb(factory)
    await createVault(db, PW, 1000)
    await putSetting(db, key, device())
    const page2 = await openDb(factory)
    expect((await resumeVault(page2)).status).toBe('locked')
    await expect(unlock(page2, 'not the password')).rejects.toBeInstanceOf(WrongPassword)
    await expect(unlock(page2, 'not the password')).rejects.toThrow('That password is wrong.')
    expect(vaultView(page2).status).toBe('locked')
    await unlock(page2, PW)
    expect(vaultView(page2).status).toBe('unlocked')
    expect(await localKeys(page2)).toEqual(await localKeys(db))
  })

  it('a new password wraps the same main key: the old one no longer unlocks, no record changes', async () => {
    const factory = new IDBFactory()
    const db = await openDb(factory)
    await createVault(db, PW, 1000)
    await putSetting(db, key, device())
    const sealed = (await rawDevice(db)).sealed
    await expect(changePassword(db, 'not the password', 'a new password')).rejects.toBeInstanceOf(WrongPassword)
    await expect(changePassword(db, PW, 'short')).rejects.toThrow(/at least 8/)
    await changePassword(db, PW, 'a new password', 'a new password')
    expect((await rawDevice(db)).sealed).toEqual(sealed)
    const page2 = await openDb(factory)
    await resumeVault(page2)
    await expect(unlock(page2, PW)).rejects.toBeInstanceOf(WrongPassword)
    await unlock(page2, 'a new password')
    expect((await localKeys(page2))?.seed).toBe((await localKeys(db))?.seed)
  })

  it('a damaged record is not a wrong password', async () => {
    const db = await openDb(new IDBFactory())
    await createVault(db, PW, 1000)
    const r = (await vaultRecord(db))!
    await putSetting(db, 'vault', { ...r, wrapped: `0x${'00'.repeat(48)}` })
    await lock(db)
    await expect(unlock(db, PW)).rejects.toThrow('The password is right, but the key it unlocks is damaged')
  })
})

describe('sealed at rest', () => {
  it('refuses plaintext keys on resume, unlock and direct reads without rewriting them', async () => {
    const { db } = await freshDb()
    await putSetting(db, key, device())
    const sealed = await rawDevice(db)
    const value = device()
    await putRaw(db, 'settings', [{ ...sealed, value }])
    expect((await resumeVault(db)).plain).toBe(true)
    await expect(localKeys(db)).rejects.toThrow(/unencrypted/)
    await lock(db)
    await unlock(db, PW)
    expect(vaultView(db).plain).toBe(true)
    expect(await rawDevice(db)).toEqual({ ...sealed, value })
    await putRaw(db, 'settings', [{ key, value }])
    await expect(localKeys(db)).rejects.toThrow(/unencrypted/)
  })

  it('authenticates the record location and conceals both seeds and D6 salts', async () => {
    const { db } = await freshDb()
    const keys = device()
    await putSetting(db, key, keys)
    const raw = await rawDevice(db)
    expect(raw.value).toBeUndefined()
    expect(raw.sealed).toBeTruthy()
    expect(JSON.stringify(raw)).not.toContain(keys.seed.slice(2))
    expect(await localKeys(db)).toEqual(keys)
    const tree = 'flat-tree.v1:example'
    await putSetting(db, tree, { salt: keys.paymentSeed })
    expect(JSON.stringify(await get(db, 'settings', tree))).not.toContain(keys.paymentSeed.slice(2))
    await putRaw(db, 'settings', [{ ...raw, key: tree }])
    await expect(setting(db, tree)).rejects.toThrow()
  })

  it('never writes keys in the clear or accepts historical key stores', async () => {
    const db = await openDb(new IDBFactory())
    await expect(putSetting(db, key, device())).rejects.toThrow()
    expect(await rawDevice(db)).toBeUndefined()
    for (const store of ['device', 'trees', 'ops'])
      await expect(writeStrict(db, store, [device()])).rejects.toThrow(/Unsupported/)
    await expect(putSetting(db, 'adminSetup', device())).rejects.toThrow(/Unsupported/)
  })
})

describe('locked', () => {
  it('refuses reads, writes and new signatures until unlocked', async () => {
    const { db } = await freshDb()
    const keys = device()
    await putSetting(db, key, keys)
    await lock(db)
    expect(await localKeys(db)).toBeUndefined()
    await expect(putSetting(db, key, device())).rejects.toBeInstanceOf(LockedError)
    const sign = vi.fn()
    await expect(recordStatelessThen(db, directCore(), { kind: 'flat', signer: 'device', publicKey: hex(32) }, rand(32), { kind: 'message', chain: 1, detail: '' }, sign)).rejects.toBeInstanceOf(LockedError)
    expect(sign).not.toHaveBeenCalled()
    expect(await all(db, 'stateless')).toEqual([])
    await unlock(db, PW)
    expect(await localKeys(db)).toEqual(keys)
  })

  it('auto-lock: after the chosen time without input; input moves it; 0 never', async () => {
    const { db } = await freshDb()
    expect(autoLockOf(db)).toBe(60)
    const t0 = Date.now()
    touch(db, t0)
    expect(dueToLock(db, t0 + 59 * 60_000)).toBe(false)
    expect(dueToLock(db, t0 + 60 * 60_000)).toBe(true)
    touch(db, t0 + 59 * 60_000)
    expect(dueToLock(db, t0 + 100 * 60_000)).toBe(false)
    await setAutoLock(db, 10)
    expect(dueToLock(db, t0 + 69 * 60_000)).toBe(true)
    await setAutoLock(db, 0)
    expect(dueToLock(db, t0 + 10_000 * 60_000)).toBe(false)
    await expect(setAutoLock(db, 7)).rejects.toThrow(/no auto-lock of 7 minutes/)
    await lock(db)
    expect(dueToLock(db, t0 + 10_000 * 60_000)).toBe(false)
  })

  it('why it locked: the member’s lock or the auto-lock, with the time; a page that starts locked: a restart; an unlock forgets it', async () => {
    const { factory, db } = await freshDb()
    const t0 = Date.now()
    await lock(db)
    expect(lockedBy(db)).toEqual({ reason: 'now', at: expect.any(Number) })
    expect(lockedBy(db).at).toBeGreaterThanOrEqual(t0)
    await unlock(db, 'a test password')
    await lock(db, 'idle')
    expect(lockedBy(db)).toMatchObject({ reason: 'idle' })
    // the web app keeps the key in page memory only: a new page is locked, by a restart
    const again = await openDb(factory)
    expect((await resumeVault(again)).status).toBe('locked')
    expect(lockedBy(again)).toEqual({ reason: 'restart' })
    await unlock(db, 'a test password')
    expect(lockedBy(db)).toEqual({ reason: 'restart' })
  })

  it('keeps D6 and stateless history after a forgotten password', async () => {
    const { db } = await freshDb()
    await putSetting(db, key, device())
    const use = { chain: 31337, safe: randAddress().toLowerCase(), root: hex(32), keyIndex: 3, nonce: 1, slot: 1, start: 0, hash: hex(32), at: 1 }
    await writeStrict(db, 'uses', [use])
    const digest = hex(32)
    await writeStrict(db, 'stateless', [{ key: hex(32), digest }])
    await deleteEverything(db)
    expect(vaultView(db)).toEqual({ status: 'none', plain: false })
    expect(await rawDevice(db)).toBeUndefined()
    expect(await all(db, 'uses')).toEqual([use])
    expect(await all(db, 'stateless')).toMatchObject([{ digest }])
  })
})


/** The extension's storage.session, as Chrome and Firefox give it to the extension's pages. */
function fakeExtension() {
  const data: Record<string, unknown> = {}
  const listeners = new Set<(changes: Record<string, { oldValue?: unknown; newValue?: unknown }>, area: string) => void>()
  const tell = (changes: Record<string, { oldValue?: unknown; newValue?: unknown }>) => {
    if (Object.keys(changes).length) for (const l of listeners) l(changes, 'session')
  }
  const session = {
    async get(keys: string[]) {
      return Object.fromEntries(keys.filter((k) => k in data).map((k) => [k, structuredClone(data[k])]))
    },
    async set(items: Record<string, unknown>) {
      const changes: Record<string, { oldValue?: unknown; newValue?: unknown }> = {}
      for (const [k, v] of Object.entries(items)) {
        changes[k] = { oldValue: data[k], newValue: v }
        data[k] = structuredClone(v)
      }
      tell(changes)
    },
    async remove(keys: string | string[]) {
      const changes: Record<string, { oldValue?: unknown }> = {}
      for (const k of Array.isArray(keys) ? keys : [keys])
        if (k in data) {
          changes[k] = { oldValue: data[k] }
          delete data[k]
        }
      tell(changes)
    },
  }
  const alarms = new Map<string, number>()
  const alarmApi = {
    async create(name: string, info: { when: number }) {
      alarms.set(name, info.when)
    },
    async clear(name: string) {
      return alarms.delete(name)
    },
  }
  vi.stubGlobal('location', { protocol: 'chrome-extension:' })
  vi.stubGlobal('chrome', { runtime: {}, alarms: alarmApi, storage: { session, onChanged: { addListener: (f: any) => listeners.add(f) } } })
  alarmsByData.set(data, alarms)
  return data
}
const alarmsByData = new WeakMap<object, Map<string, number>>()
const alarmsOf = (session: object) => alarmsByData.get(session)!

describe('in the extension: the unlocked key in storage.session', () => {
  afterEach(() => vi.unstubAllGlobals())

  it('a page opened again takes it until the auto-lock; a lock anywhere locks every page; another password’s key isn’t taken', async () => {
    const session = fakeExtension()
    const factory = new IDBFactory()
    const panel = await openDb(factory)
    await createVault(panel, PW, 1000)
    const dev = device()
    await putSetting(panel, key, dev)
    expect(Object.keys(session).sort()).toEqual(['winterlock-vault-active:winterlock', 'winterlock-vault:winterlock'])
    expect(JSON.stringify(session)).not.toContain(dev.seed.slice(2))

    // the side panel closed and opened again: unlocked, without the password
    const again = await openDb(factory)
    expect((await resumeVault(again)).status).toBe('unlocked')
    expect(await localKeys(again)).toEqual(dev)

    // locked in one page: the key leaves storage.session, and the other page locks too; only why
    // it locked stays there, a plain enum and a time
    await lock(panel)
    expect(session).toEqual({ 'winterlock-vault-locked:winterlock': { reason: 'now', at: expect.any(Number) } })
    await vi.waitFor(() => expect(vaultView(again).status).toBe('locked'))
    expect(lockedBy(again)).toMatchObject({ reason: 'now' })
    expect((await localKeys(again))?.seed).toBeUndefined()
    // a page opened while locked reads why
    const third = await openDb(factory)
    expect((await resumeVault(third)).status).toBe('locked')
    expect(lockedBy(third)).toEqual(session['winterlock-vault-locked:winterlock'])
    // unlocked in one page: the other follows, and why it locked is gone
    await unlock(panel, PW)
    await vi.waitFor(() => expect(vaultView(again).status).toBe('unlocked'))
    expect(session['winterlock-vault-locked:winterlock']).toBeUndefined()

    // a new password: the kept key goes on working for pages that open now
    await changePassword(panel, PW, 'a new password')
    expect((await resumeVault(await openDb(factory))).status).toBe('unlocked')

    // the auto-lock's time passed while no page was open: the next page is locked, and the key gone
    session['winterlock-vault-active:winterlock'] = Date.now() - 61 * 60_000
    const late = await openDb(factory)
    expect((await resumeVault(late)).status).toBe('locked')
    expect(session['winterlock-vault:winterlock']).toBeUndefined()
    expect(lockedBy(late)).toMatchObject({ reason: 'idle' })
    expect(session['winterlock-vault-locked:winterlock']).toMatchObject({ reason: 'idle' })
    // the browser restarted: storage.session is empty, and a page says so
    for (const k of Object.keys(session)) delete session[k]
    const restarted = await openDb(factory)
    expect((await resumeVault(restarted)).status).toBe('locked')
    expect(lockedBy(restarted)).toEqual({ reason: 'restart' })

    // a key kept for another password record (the profile started again) isn't taken
    await unlock(late, 'a new password')
    const kept = session['winterlock-vault:winterlock'] as { salt: string }
    session['winterlock-vault:winterlock'] = { ...kept, salt: `0x${'00'.repeat(16)}` }
    expect((await resumeVault(await openDb(factory))).status).toBe('locked')
  })

  it('an alarm for when the lock is due, counted from the input time kept, moved by each input kept; none when it is off or locked', async () => {
    const session = fakeExtension()
    const panel = await openDb(new IDBFactory())
    await createVault(panel, PW, 1000)
    const kept = session['winterlock-vault-active:winterlock'] as number
    // an hour by default, and 30 s for the input time kept at most every 30 s: never before the deadline
    expect(alarmsOf(session).get('winterlock-lock:winterlock')).toBe(kept + 60 * 60_000 + 30_000)
    // input within 30 s isn't kept, and doesn't move the alarm; later input is, and does
    touch(panel, kept + 10_000)
    expect(alarmsOf(session).get('winterlock-lock:winterlock')).toBe(kept + 60 * 60_000 + 30_000)
    touch(panel, kept + 40_000)
    expect(alarmsOf(session).get('winterlock-lock:winterlock')).toBe(kept + 40_000 + 60 * 60_000 + 30_000)
    await setAutoLock(panel, 10)
    expect(alarmsOf(session).get('winterlock-lock:winterlock')).toBe(kept + 40_000 + 10 * 60_000 + 30_000)
    await setAutoLock(panel, 0)
    expect(alarmsOf(session).has('winterlock-lock:winterlock')).toBe(false)
    await setAutoLock(panel, 60)
    expect(alarmsOf(session).has('winterlock-lock:winterlock')).toBe(true)
    await lock(panel)
    expect(alarmsOf(session).size).toBe(0)
  })

  it('background.js: the alarm drops the unlocked key from storage.session, and an open page locks', async () => {
    const session = fakeExtension()
    let onAlarm: ((a: { name: string }) => Promise<void> | void) | undefined
    const c = (globalThis as any).chrome
    c.alarms.onAlarm = { addListener: (f: any) => (onAlarm = f) }
    c.sidePanel = { setPanelBehavior: async () => {} }
    c.runtime.onMessage = { addListener: () => {} }
    // @ts-expect-error: a plain script of the extension, without types
    await import('../extension/background.js')
    const panel = await openDb(new IDBFactory())
    await createVault(panel, PW, 1000)
    await resumeVault(panel)
    session.other = 'kept'
    await onAlarm!({ name: 'something else' })
    expect(session['winterlock-vault:winterlock']).toBeDefined()
    await onAlarm!({ name: 'winterlock-lock:winterlock' })
    expect(session['winterlock-vault:winterlock']).toBeUndefined()
    expect(session['winterlock-vault-active:winterlock']).toBeUndefined()
    expect(session.other).toBe('kept')
    await vi.waitFor(() => expect(vaultView(panel).status).toBe('locked'))
    // why: the auto-lock, which the open page reads too
    expect(session['winterlock-vault-locked:winterlock']).toEqual({ reason: 'idle', at: expect.any(Number) })
    await vi.waitFor(() => expect(lockedBy(panel)).toMatchObject({ reason: 'idle' }))
    // an alarm while already locked (say, after "Lock now") doesn't change why
    session['winterlock-vault-locked:winterlock'] = { reason: 'now', at: 1 }
    await onAlarm!({ name: 'winterlock-lock:winterlock' })
    expect(session['winterlock-vault-locked:winterlock']).toEqual({ reason: 'now', at: 1 })
  })

  it('only when the browser closes: no auto-lock', async () => {
    const session = fakeExtension()
    const factory = new IDBFactory()
    const panel = await openDb(factory)
    await createVault(panel, PW, 1000)
    await setAutoLock(panel, 0)
    session['winterlock-vault-active:winterlock'] = Date.now() - 1000 * 24 * 60 * 60_000
    expect((await resumeVault(await openDb(factory))).status).toBe('unlocked')
  })
})

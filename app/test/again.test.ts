// The note of a forgotten password's delete (lib/again.ts): in the extension's storage.session, per
// database; none in the web app.

import { afterEach, describe, expect, it, vi } from 'vitest'
import { againNote, clearAgain, noteAgain, requireRecoveryOwner } from '../src/lib/again'

const db = (name: string) => ({ name }) as IDBDatabase
const OWNER = '0x1111111111111111111111111111111111111111'

/** storage.session as the extension's pages get it. */
function fakeSession() {
  const data: Record<string, unknown> = {}
  const session = {
    async get(keys: string[]) {
      return Object.fromEntries(keys.filter((k) => k in data).map((k) => [k, structuredClone(data[k])]))
    },
    async set(items: Record<string, unknown>) {
      for (const [k, v] of Object.entries(items)) data[k] = structuredClone(v)
    },
    async remove(keys: string[]) {
      for (const k of keys) delete data[k]
    },
  }
  vi.stubGlobal('location', { protocol: 'chrome-extension:' })
  vi.stubGlobal('chrome', { runtime: {}, storage: { session } })
  return data
}

afterEach(() => vi.unstubAllGlobals())

describe('the note of the delete', () => {
  it('in the extension: kept per database in storage.session, until cleared', async () => {
    const data = fakeSession()
    await noteAgain(db('winterlock'), OWNER, 2)
    expect(data).toEqual({ 'winterlock-again:winterlock': { owner: OWNER, slot: 2, at: expect.any(Number) } })
    expect(await againNote(db('winterlock'))).toMatchObject({ owner: OWNER, slot: 2 })
    // another profile's database has none
    expect(await againNote(db('winterlock-2'))).toBeNull()
    await clearAgain(db('winterlock'))
    expect(data).toEqual({})
    expect(await againNote(db('winterlock'))).toBeNull()
  })

  it('blocks a different signer on the route, in a resumed pairing or in the extension session', async () => {
    const data = fakeSession()
    const other = '0x2222222222222222222222222222222222222222'
    const wallet = db('winterlock')
    await expect(requireRecoveryOwner(wallet, other, OWNER)).rejects.toThrow(/differs/)
    await noteAgain(wallet, OWNER, 1)
    await expect(requireRecoveryOwner(wallet, OWNER, OWNER)).resolves.toBeUndefined()
    await expect(requireRecoveryOwner(wallet, other)).rejects.toThrow(/differs/)
    await expect(requireRecoveryOwner(wallet, other, other)).rejects.toThrow(/differs/)
    data['winterlock-again:winterlock'] = { slot: 1, owner: 'broken' }
    await expect(requireRecoveryOwner(wallet, other)).rejects.toThrow(/Cannot check/)
    await clearAgain(wallet)
    await expect(requireRecoveryOwner(wallet, other)).resolves.toBeUndefined()
  })

  it('stops before deleting keys when the extension cannot save the signer', async () => {
    fakeSession()
    vi.stubGlobal('chrome', { runtime: {}, storage: { session: { set: async () => { throw new Error('storage unavailable') } } } })
    await expect(noteAgain(db('winterlock'), OWNER, 1)).rejects.toThrow(/not been deleted/)
  })

  it('in the web app: none, and nothing fails', async () => {
    vi.stubGlobal('location', { protocol: 'http:' })
    await noteAgain(db('winterlock'), OWNER, 2)
    expect(await againNote(db('winterlock'))).toBeNull()
    await clearAgain(db('winterlock'))
  })
})

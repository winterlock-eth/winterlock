// The browser's own passkeys (src/lib/passkey.ts, WEBAUTHN; #114) against a stand-in authenticator
// that answers WebAuthn's PRF as a real one does, an HMAC of the salt under a key of the passkey's
// own: the passkey as the first lock and in the password's place, what is stored, the refusals, a
// closed prompt, and the confirmation of what the wallet signs in the place of the hold (src/ui.tsx,
// HoldButton's `signs`), in a page (test/mini-dom.ts).

import { createHmac, randomBytes } from 'node:crypto'
import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { all, get, openDb, writeStrict } from '../src/lib/db'
import { PASSKEY_ERRORS, kindOf, passkey, setPasskey } from '../src/lib/passkey'
import { WrongPassword, changePassword, createVault, deleteEverything, lock, unlock, vaultRecord, vaultView } from '../src/lib/vault'
import { HoldButton, ScreenDb, TEXTS, pressLabel } from '../src/ui'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

const real = passkey()
const PASSWORD = 'a test password'

/** The authenticator: its passkeys by id, each with a key for its secrets. `gives`: a secret as it
 * makes one and later ('both'), later only, only said and never given, or none. `closed`: the person
 * closes the next prompts. */
const device = { keys: new Map<string, Buffer>(), gives: 'both' as 'both' | 'later' | 'never' | 'none', closed: false, asked: [] as any[], during: async () => {} }
const hex = (b: ArrayBuffer | Uint8Array) => Buffer.from(b as Uint8Array).toString('hex')
const prf = (id: string, salt: Uint8Array) => {
  const out = createHmac('sha256', device.keys.get(id)!).update('WebAuthn PRF\0').update(salt).digest()
  return new Uint8Array(out).buffer
}
const denied = () => new DOMException('The operation either timed out or was not allowed.', 'NotAllowedError')
const credentials = {
  async create({ publicKey }: any) {
    device.asked.push(publicKey)
    await device.during()
    if (device.closed) throw denied()
    const rawId = new Uint8Array(randomBytes(16))
    device.keys.set(hex(rawId), randomBytes(32))
    const results = device.gives === 'both' ? { first: prf(hex(rawId), publicKey.extensions.prf.eval.first) } : undefined
    return {
      rawId: rawId.buffer,
      authenticatorAttachment: 'platform',
      response: { getTransports: () => ['internal', 'hybrid'] },
      getClientExtensionResults: () => (device.gives === 'none' ? {} : { prf: { enabled: true, results } }),
    }
  },
  async get({ publicKey, signal }: any) {
    device.asked.push(publicKey)
    await new Promise<void>((done, stop) => {
      signal?.addEventListener('abort', () => stop(new DOMException('aborted', 'AbortError')))
      void device.during().then(done)
    })
    if (device.closed) throw denied()
    const id = hex(publicKey.allowCredentials[0].id)
    if (!device.keys.has(id)) throw denied()
    const results = device.gives === 'never' ? undefined : { first: prf(id, publicKey.extensions.prf.eval.first) }
    return { rawId: publicKey.allowCredentials[0].id, getClientExtensionResults: () => ({ prf: { results } }) }
  },
}

beforeEach(() => {
  Object.assign(device, { gives: 'both', closed: false, asked: [], during: async () => {} })
  device.keys.clear()
  vi.stubGlobal('navigator', { ...globalThis.navigator, locks: globalThis.navigator?.locks, credentials })
  setPasskey(real)
})
afterEach(() => vi.unstubAllGlobals())

const fresh = () => openDb(new IDBFactory())
/** A browser locked by its passkey, open. */
async function withPasskey() {
  const db = await fresh()
  expect(await real.register(db)).toEqual({ kind: 'platform' })
  return db
}

describe('what a browser can do', () => {
  const page = (protocol: string, can?: Record<string, boolean>) => {
    vi.stubGlobal('PublicKeyCredential', { getClientCapabilities: can && (async () => can) })
    vi.stubGlobal('isSecureContext', true)
    vi.stubGlobal('location', { protocol })
  }
  it('offers a passkey unless the browser says it keeps no secret; never in Firefox’s extension pages or an insecure page', async () => {
    page('chrome-extension:', { 'extension:prf': true })
    expect(await real.available()).toBe('yes')
    page('https:')
    expect(await real.available()).toBe('yes')
    page('https:', { 'extension:prf': false })
    expect(await real.available()).toBe('no')
    page('moz-extension:', { 'extension:prf': true })
    expect(await real.available()).toBe('hidden')
    page('http:')
    vi.stubGlobal('isSecureContext', false)
    expect(await real.available()).toBe('hidden')
  })

  it('names what the passkey was made on', () => {
    expect(kindOf('platform', ['internal', 'hybrid'])).toBe('platform')
    expect(kindOf('cross-platform', ['hybrid', 'internal'])).toBe('phone')
    expect(kindOf('cross-platform', ['usb', 'nfc'])).toBe('security-key')
    expect(kindOf(null, [])).toBe('other')
  })
})

describe('the passkey as the first lock', () => {
  it('locks and opens the keys, no password anywhere', async () => {
    const db = await withPasskey()
    expect(vaultView(db)).toMatchObject({ status: 'unlocked', passkey: true })
    expect(await real.registered(db)).toEqual({ kind: 'platform' })
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { seed: 'secret' } }])
    await lock(db)
    expect(vaultView(db)).toMatchObject({ status: 'locked', passkey: true })
    await expect(unlock(db, PASSWORD)).rejects.toThrow('No password is set')
    await expect(changePassword(db, PASSWORD, 'another password')).rejects.toThrow('No password is set')
    expect(await real.unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
  })

  it('asks for a verified person, names no site, and stores neither the secret nor anything that opens the keys', async () => {
    const db = await withPasskey()
    const [made] = device.asked
    expect(made.rp).toEqual({ name: 'Winterlock' })
    expect(made.authenticatorSelection.userVerification).toBe('required')
    const [[id]] = [...device.keys].map(([k]) => [k])
    const stored = JSON.stringify(await all(db, 'settings'))
    expect(stored).toContain(id)
    expect(stored).not.toContain(hex(prf(id, made.extensions.prf.eval.first)))
    await lock(db)
    await real.unlock(db)
    expect(device.asked[1].userVerification).toBe('required')
    expect(hex(device.asked[1].extensions.prf.eval.first)).toBe(hex(made.extensions.prf.eval.first))
  })

  it('a passkey that gives its secret only when asked again is asked once more', async () => {
    device.gives = 'later'
    const db = await withPasskey()
    expect(device.asked).toHaveLength(2)
    await lock(db)
    expect(await real.unlock(db)).toBe(true)
  })

  it('refuses a passkey without a secret, and a closed prompt changes nothing', async () => {
    const db = await fresh()
    for (const gives of ['none', 'never'] as const) {
      device.gives = gives
      await expect(real.register(db)).rejects.toThrow(PASSKEY_ERRORS.refused)
    }
    device.closed = true
    expect(await real.register(db)).toBeNull()
    expect(await vaultRecord(db)).toBeUndefined()
    expect(vaultView(db).status).toBe('none')
  })

  it('never takes the place of a lock set in another window meanwhile', async () => {
    const db = await fresh()
    device.during = () => createVault(db, PASSWORD, 1)
    await expect(real.register(db)).rejects.toThrow('A password was set for this browser in another window')
    await lock(db)
    await unlock(db, PASSWORD)
  })
})

describe('at the lock', () => {
  it('another passkey, one with no secret, a damaged copy and a closed prompt each leave it locked', async () => {
    const db = await withPasskey()
    await lock(db)
    const [id, key] = [...device.keys][0]
    device.closed = true
    expect(await real.unlock(db)).toBe(false)
    device.closed = false
    device.gives = 'never'
    await expect(real.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    device.gives = 'both'
    device.keys.set(id, randomBytes(32))
    await expect(real.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    device.keys.set(id, key)
    const rec = (await get<any>(db, 'settings', 'vault'))!
    await writeStrict(db, 'settings', [{ key: 'vault', value: { ...rec.value, wrapped: `0x${'00'.repeat(48)}` } }])
    await expect(real.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.damaged)
    expect(vaultView(db).status).toBe('locked')
  })

  it('a wallet deleted while the prompt is open stays deleted', async () => {
    const db = await withPasskey()
    await lock(db)
    device.during = () => deleteEverything(db)
    await expect(real.unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    expect(vaultView(db).status).toBe('none')
  })
})

describe('in the password’s place', () => {
  it('opens the same keys, and the password opens nothing from then on', async () => {
    const db = await fresh()
    await createVault(db, PASSWORD, 1)
    await writeStrict(db, 'settings', [{ key: 'flat-owner.v1', value: { seed: 'the same' } }])
    await expect(real.register(db, 'not the password')).rejects.toThrow(WrongPassword)
    expect(device.asked).toHaveLength(0)
    device.closed = true
    expect(await real.register(db, PASSWORD)).toBeNull()
    expect(vaultView(db).passkey).toBeUndefined()
    device.closed = false
    expect(await real.register(db, PASSWORD)).toEqual({ kind: 'platform' })
    expect(vaultView(db)).toMatchObject({ status: 'unlocked', passkey: true })
    await lock(db)
    await expect(unlock(db, PASSWORD)).rejects.toThrow('No password is set')
    await real.unlock(db)
    const { setting } = await import('../src/lib/db')
    expect(await setting(db, 'flat-owner.v1')).toEqual({ seed: 'the same' })
  })
})

describe('confirming what the wallet signs', () => {
  it('only the passkey that locks this wallet, while it is open', async () => {
    const db = await withPasskey()
    expect(await real.confirm(db)).toBe(true)
    device.closed = true
    expect(await real.confirm(db)).toBe(false)
    device.closed = false
    device.gives = 'never'
    await expect(real.confirm(db)).rejects.toThrow(PASSKEY_ERRORS.unconfirmed)
    device.gives = 'both'
    device.during = () => lock(db)
    await expect(real.confirm(db)).rejects.toThrow(PASSKEY_ERRORS.unconfirmed)
  })

  let doc: MiniDocument
  let root: MiniElement
  beforeEach(() => {
    doc = new MiniDocument()
    vi.stubGlobal('document', doc)
    root = doc.createElement('div')
    doc.body.appendChild(root)
  })
  const show = (db: IDBDatabase, onDone: () => void, props: object = {}) =>
    act(() => render(h(ScreenDb.Provider, { value: db, children: h(HoldButton, { label: 'Hold to sign and send', signs: true, testid: 'go', onDone, ...props }) }), root as any))
  const button = () => root.querySelector('[data-testid="go"]')!
  const words = (s: string) => button().querySelector(`[data-s="${s}"]`)!.textContent
  const busy = () => button().getAttribute('aria-busy')
  const settle = () => act(async () => void (await new Promise((r) => setTimeout(r, 30))))
  const press = async () => {
    await act(() => void button().dispatchEvent(new DomEvent('click', { bubbles: true }) as any))
    await settle()
  }

  it('one press and the passkey, no hold; a closed prompt signs nothing', async () => {
    const db = await withPasskey()
    const signed = vi.fn()
    await show(db, signed)
    expect(button().getAttribute('data-confirm')).toBe('passkey')
    expect(words('rest')).toBe('Sign and send')
    device.closed = true
    await press()
    expect(signed).not.toHaveBeenCalled()
    expect(busy()).toBe('false')
    device.closed = false
    device.gives = 'never'
    await press()
    expect(signed).not.toHaveBeenCalled()
    expect(root.textContent).toContain(PASSKEY_ERRORS.unconfirmed)
    device.gives = 'both'
    await press()
    expect(signed).toHaveBeenCalledOnce()
  })

  it('leaving the screen closes the prompt and signs nothing; what was shown at the press is what is signed', async () => {
    const db = await withPasskey()
    const [first, second] = [vi.fn(), vi.fn()]
    let answer = () => {}
    device.during = () => new Promise((r) => (answer = r))
    await show(db, first)
    await press()
    expect([busy(), words('busy')]).toEqual(['true', TEXTS.asking])
    await show(db, second)
    answer()
    await settle()
    expect([first.mock.calls.length, second.mock.calls.length]).toEqual([1, 0])
    await press()
    await act(() => render(null, root as any))
    answer()
    await settle()
    expect(second).not.toHaveBeenCalled()
  })

  it('with a password as the lock, and where nothing is signed, the hold stays', async () => {
    const db = await fresh()
    await createVault(db, PASSWORD, 1)
    await show(db, () => {})
    expect(button().getAttribute('data-confirm')).toBeNull()
    await show(await withPasskey(), () => {}, { signs: false, label: 'Hold to delete' })
    expect(button().getAttribute('data-confirm')).toBeNull()
  })

  it('the words of a press', () => {
    expect(pressLabel('Hold to sign anyway')).toBe('Sign anyway')
    expect(pressLabel('Send it')).toBe('Send it')
  })
})

// Unlocking with a passkey (#114), one way chosen at the setup: the stub the app has until the
// browser's passkey code is written, the play page's stand-in and its answers (src/play/passkey.ts),
// the setup's choice (1B) and its line for where the manager key is, the lock (2A6) either way and
// its words, in a build with a manager key and in the flat wallet's, which has no backup (Q320;
// src/screens/passkey.tsx, src/screens/lock.tsx), rendered in a page (test/mini-dom.ts), and the play
// states.

import { IDBFactory } from 'fake-indexeddb'
import { h, render } from 'preact'
import { act } from 'preact/test-utils'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { asks, enqueue, reject } from '../src/lib/dapp-ext'
import { openDb } from '../src/lib/db'
import { PASSKEY_ERRORS, type Passkey, offersPasskey, passkey, readPasskey, setPasskey } from '../src/lib/passkey'
import { osOf } from '../src/lib/platform'
import { createVault, lock, vaultView, watchVaultDeletion } from '../src/lib/vault'
import { type PasskeyAnswers, type PasskeyDevice, standInPasskey } from '../src/play/passkey'
import { PASSKEY_STATES } from '../src/play/states-passkey'
import { STATES } from '../src/play/states'
import { PASSWORD } from '../src/play/world'
import { CreatePassword, Unlock } from '../src/screens/lock'
import { NO_BACKUP, TEXTS, lockFace, setupPlace, withoutWords, unlockName } from '../src/screens/passkey'
import { WalletContext } from '../src/wallet-context'
import { DomEvent, MiniDocument, type MiniElement } from './mini-dom'

const stub = passkey()
afterEach(() => {
  setPasskey(stub)
  NO_BACKUP.on = false
})

/** A browser with the sample password set, locked. */
async function locked() {
  const db = await openDb(new IDBFactory())
  await createVault(db, PASSWORD, 1)
  await lock(db)
  return db
}

/** `p` in the stub's place, once what it can do is read. */
async function use(p: Passkey) {
  setPasskey(p)
  await p.available()
  await Promise.resolve()
}

describe('a browser without passkeys', () => {
  it('offers none: the setup and the lock keep to the password', async () => {
    const db = await locked()
    expect(await stub.available()).toBe('hidden')
    expect(await stub.registered(db)).toBeNull()
    await readPasskey()
    expect(offersPasskey()).toBe(false)
    expect(vaultView(db).status).toBe('locked')
  })
})

describe('the play page’s stand-in', () => {
  it('the passkey chosen at the setup: it makes the vault with no password asked, and unlocks it', async () => {
    const db = await openDb(new IDBFactory())
    const p = standInPasskey('without')
    await use(p)
    expect(offersPasskey()).toBe(true)
    expect(await p.register(db)).toEqual({ kind: 'platform' })
    expect(vaultView(db).status).toBe('unlocked')
    await lock(db)
    expect(await p.unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
  })

  it('a passkey that gives no secret is refused at the setup, and nothing is made', async () => {
    const db = await openDb(new IDBFactory())
    for (const p of [standInPasskey('without', { register: 'refuses' }), standInPasskey('unable')]) {
      await expect(p.register(db)).rejects.toThrow(PASSKEY_ERRORS.refused)
      expect(await p.registered(db)).toBeNull()
      expect(vaultView(db).status).toBe('none')
    }
    await use(standInPasskey('unable'))
    expect(offersPasskey()).toBe(false)
  })

  it('at the lock: the passkey opens the vault; one that fails says so; an open prompt waits', async () => {
    const db = await locked()
    await expect(standInPasskey('with', { unlock: 'fails' }).unlock(db)).rejects.toThrow(PASSKEY_ERRORS.failed)
    const waits = standInPasskey('with', { unlock: 'waits' }).unlock(db)
    expect(await Promise.race([waits, new Promise((r) => setTimeout(() => r('still open'), 50))])).toBe('still open')
    expect(vaultView(db).status).toBe('locked')
    expect(await standInPasskey('with').unlock(db)).toBe(true)
    expect(vaultView(db).status).toBe('unlocked')
  })
})

describe('the words', () => {
  it('the setup’s line for where the manager key is, on each of the welcome’s paths', () => {
    const line = (path: string) => `${TEXTS.oneLock} ${TEXTS.lost(setupPlace(path))}`
    for (const path of ['/setup/start/create', '/setup/start/wallet/next', '/setup/start/safe/next'])
      expect(line(path)).toBe('One lock only. If you lose it, set this browser up again from your recovery words.')
    expect(line('/setup/device/phone')).toBe('One lock only. If you lose it, set this browser up again with your phone.')
    expect(line('/setup/device/board')).toBe('One lock only. If you lose it, set this browser up again with your board.')
    expect(line('/flat')).toBe('One lock only. If you lose it, set this browser up again with your manager key.')
    expect(line('/setup/start/phone')).toBe('One lock only. If you lose it, pair your phone with this browser again.')
  })

  it('the flat wallet, which only its recovery words restore: the setup’s line and the lock’s say so; a paired phone’s setup, which has none, says there is no way back', () => {
    expect(NO_BACKUP.on).toBe(false)
    NO_BACKUP.on = true
    for (const path of ['/setup/start/create', '/setup/start/wallet/next', '/setup/start/words'])
      expect(`${TEXTS.oneLock} ${TEXTS.lost(setupPlace(path), false, withoutWords(path))}`).toBe('One lock only. If you lose it, only your recovery words can restore this wallet.')
    // its keys are on the phone, whose setup code sets a browser up again
    expect(TEXTS.lost(setupPlace('/setup/device/phone'), false, withoutWords('/setup/device/phone'))).toBe('If you lose it, set this browser up again with your phone.')
    for (const path of ['/setup/start/phone', '/flat', '/flat/chains'])
      expect(TEXTS.lost(setupPlace(path), false, withoutWords(path))).toBe('If you lose it, this wallet can’t be opened again: the only way on is to delete it and start a new wallet.')
    expect(TEXTS.forgotLead('passkey')).toBe('Without your passkey, only its recovery words can restore this wallet. If you have them, delete it here, then choose “I have a wallet”. Without them, it can’t be opened again.')
    expect(TEXTS.forgotLead('password')).toBe('Without your password, only its recovery words can restore this wallet. If you have them, delete it here, then choose “I have a wallet”. Without them, it can’t be opened again.')
    for (const t of [TEXTS.lost('words'), TEXTS.forgotLead('passkey'), TEXTS.forgotLead('password')]) expect(t).not.toMatch(/manager key|phone|board|no backup/)
  })

  it('with a manager key, the password’s lock says the passkey’s sentences with the password', () => {
    expect(TEXTS.forgotLead('password')).toBe(TEXTS.forgotLead('passkey').replace('your passkey', 'your password'))
    expect(TEXTS.forgotDetails('password')).toEqual(TEXTS.forgotDetails('passkey').map((t) => t.replace('the passkey', 'the password').replace('your passkey', 'your password')))
    expect(TEXTS.forgotLead('passkey')).toContain('your recovery words')
  })

  it('the lock’s button is named for what the passkey was made on', () => {
    expect(unlockName('mac', { kind: 'platform' })).toBe('Touch ID')
    expect(unlockName('windows', { kind: 'platform' })).toBe('Windows Hello')
    expect(unlockName('other', { kind: 'platform' })).toBeNull()
    expect(lockFace('mac', { kind: 'platform' })?.label).toBe('Unlock wallet with Touch ID')
    expect(lockFace('other', { kind: 'phone' })?.label).toBe('Unlock wallet with your phone')
    expect(lockFace('other', { kind: 'security-key' })?.label).toBe('Unlock wallet with your security key')
    expect(lockFace('other', { kind: 'other' })?.label).toBe('Unlock wallet with fingerprint or face')
    expect(lockFace('mac', null)).toBeNull()
    expect(osOf({ platform: 'MacIntel', maxTouchPoints: 0 })).toBe('mac')
    expect(osOf({ platform: 'MacIntel', maxTouchPoints: 5 })).toBe('other')
    expect(osOf({ userAgentData: { platform: 'Windows' } })).toBe('windows')
  })

  it('never says WebAuthn, PRF, admin key, or the recovery words by their count', () => {
    const words = () => ({
      ...TEXTS,
      lost: ['words', 'phone', 'board', 'manager', 'companion'].map((a) => TEXTS.lost(a as never)),
      forgotLead: [TEXTS.forgotLead('passkey'), TEXTS.forgotLead('password')],
      readForgotLead: [false, true].flatMap((g) => [false, true].map((p) => TEXTS.readForgotLead(g, p))),
      forgotDetails: [TEXTS.forgotDetails('passkey'), TEXTS.forgotDetails('password')],
    })
    const manager = words()
    NO_BACKUP.on = true
    const all = JSON.stringify({ manager, flat: words(), PASSKEY_ERRORS })
    expect(all).not.toMatch(/WebAuthn|PRF|admin key|\b(12|24|twelve|twenty-four) words/i)
  })
})

describe('in a page', () => {
  let doc: MiniDocument
  let root: MiniElement
  beforeEach(() => {
    doc = new MiniDocument()
    vi.stubGlobal('document', doc)
    vi.stubGlobal('window', {})
    vi.stubGlobal('location', { hash: '#/' })
    vi.stubGlobal('addEventListener', doc.addEventListener.bind(doc))
    vi.stubGlobal('removeEventListener', doc.removeEventListener.bind(doc))
    root = doc.body.appendChild(doc.createElement('div'))
  })
  afterEach(async () => {
    await act(() => render(null, root as never))
    vi.unstubAllGlobals()
  })

  const q = (id: string) => doc.querySelector(`[data-testid="${id}"]`)
  const settle = () => act(async () => void (await new Promise((r) => setTimeout(r, 0))))
  async function show(db: IDBDatabase, screen: () => unknown) {
    await act(() => render(h(WalletContext.Provider, { value: { env: { db } as never } }, h(screen as never, {})), root as never))
    await settle()
  }
  async function lockOn(device: PasskeyDevice, answers?: PasskeyAnswers) {
    const db = await locked()
    await use(standInPasskey(device, answers))
    await show(db, Unlock)
    return db
  }

  it('the passkey’s lock (2A6): the owner-free strip, Welcome back, the square named for the passkey, no password field', async () => {
    await lockOn('with')
    const main = q('vault-unlock')!
    expect(main.getAttribute('class')).toBe('screen lock')
    expect(main.getAttribute('data-lock')).toBe('passkey')
    expect(doc.querySelector('.lock__top')!.textContent).toBe('WinterlockLocked')
    expect(doc.querySelector('h1')!.textContent).toBe('Welcome back')
    expect(q('password')).toBeNull()
    expect(q('lock-reason')).toBeNull()
    const square = q('unlock-passkey')!
    expect(square.getAttribute('aria-label')).toMatch(/^Unlock wallet with /)
    expect(square.querySelector('.lock__disc use')!.getAttribute('href')).toMatch(/#lock-biometric$/)
    expect(q('unlock-passkey-word')!.textContent).toBe('Unlock')
    expect(q('unlock-waiting')).toBeNull()
  })

  it('Can’t unlock? opens its fold under the row and closes it again', async () => {
    await lockOn('with')
    const stuck = q('forgot')!
    expect(stuck.parentElement!.getAttribute('class')).toBe('lock__ways')
    expect(stuck.getAttribute('aria-controls')).toBe(q('forgot-fold')!.getAttribute('id'))
    expect(stuck.getAttribute('aria-expanded')).toBe('false')
    expect(q('forgot-fold')!.hasAttribute('hidden')).toBe(true)
    await act(() => stuck.click())
    expect(stuck.getAttribute('aria-expanded')).toBe('true')
    expect(q('forgot-fold')!.hasAttribute('hidden')).toBe(false)
    expect(q('forgot-lead')!.textContent).toBe(TEXTS.forgotLead('passkey'))
    expect(q('forgot-details')).not.toBeNull()
    expect(q('forget-all')).not.toBeNull()
    await act(() => stuck.click())
    expect(q('forgot-fold')!.hasAttribute('hidden')).toBe(true)
  })

  it('the square: never pressed by itself; pressed, Waiting… while the prompt is open; a passkey that fails says so in the band', async () => {
    let db = await lockOn('with', { unlock: 'waits' })
    expect(q('unlock-passkey')!.getAttribute('aria-busy')).toBeNull()
    await act(() => q('unlock-passkey')!.click())
    expect(q('unlock-passkey-word')!.textContent).toBe('Waiting…')
    expect(q('unlock-passkey')!.getAttribute('aria-busy')).toBe('true')
    expect(vaultView(db).status).toBe('locked')
    await act(() => render(null, root as never))
    db = await lockOn('with', { unlock: 'fails' })
    await act(() => q('unlock-passkey')!.click())
    await settle()
    expect(doc.querySelector('.lock__band [data-testid="error"]')!.textContent).toBe(PASSKEY_ERRORS.failed)
    expect(vaultView(db).status).toBe('locked')
  })

  it('the stub, or a browser that has the password: the password’s lock as 2A6, its field and Unlock in the band where the passkey’s square is (Q320)', async () => {
    for (const p of [stub, standInPasskey('without')]) {
      const db = await locked()
      await use(p)
      await show(db, Unlock)
      const main = q('vault-unlock')!
      expect(main.getAttribute('class')).toBe('screen lock')
      expect(main.getAttribute('data-lock')).toBe('password')
      expect(doc.querySelector('.lock__top')!.textContent).toBe('WinterlockLocked')
      expect(doc.querySelector('h1')!.textContent).toBe('Welcome back')
      expect(doc.querySelector('.lock__band [data-testid="password"]')).not.toBeNull()
      expect(doc.querySelector('.lock__band [data-testid="unlock"]')!.textContent).toBe('Unlock')
      expect(q('lock-reason')).toBeNull()
      expect(q('unlock-passkey')).toBeNull()
      expect(q('forgot')!.parentElement!.getAttribute('class')).toBe('lock__ways')
      expect(doc.querySelector('.lock__room .lock__mark')).not.toBeNull()
      await act(() => render(null, root as never))
    }
  })

  it('the password’s lock: a wrong password under the field, marked invalid; the right one opens it', async () => {
    const db = await locked()
    await use(stub)
    await show(db, Unlock)
    const field = q('password')! as MiniElement & { value: string }
    const type = async (v: string) => {
      await act(() => {
        field.value = v
        field.dispatchEvent(new DomEvent('input', { bubbles: true }))
      })
    }
    // the form's submit, as Unlock's press sends it in a browser
    const unlock = () => act(() => void doc.querySelector('.lock__form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
    await type('not the password')
    await unlock()
    await vi.waitFor(async () => {
      await settle()
      expect(doc.querySelector('.lock__form [data-testid="error"]')).not.toBeNull()
    })
    const error = q('error')!
    expect(error.getAttribute('class')).toBe('lock__error')
    expect(field.getAttribute('aria-invalid')).toBe('true')
    expect(field.getAttribute('aria-describedby')).toBe(error.getAttribute('id'))
    expect(vaultView(db).status).toBe('locked')
    await type(PASSWORD)
    await unlock()
    await vi.waitFor(() => expect(vaultView(db).status).toBe('unlocked'))
  })

  it('the password’s field ready to type when the panel opens: focused on mount, again when the panel shows or the window takes focus, never taken from another control', async () => {
    const db = await locked()
    await use(stub)
    await show(db, Unlock)
    const field = q('password')!
    expect(doc.activeElement).toBe(field)
    // a side panel that opened without the keyboard: focus on the body
    field.blur()
    doc.visibilityState = 'hidden'
    doc.dispatchEvent(new DomEvent('visibilitychange'))
    expect(doc.activeElement).toBe(doc.body)
    doc.visibilityState = 'visible'
    doc.dispatchEvent(new DomEvent('visibilitychange'))
    expect(doc.activeElement).toBe(field)
    field.blur()
    // the window takes focus (the window's listeners are the document's here)
    doc.dispatchEvent(new DomEvent('focus'))
    expect(doc.activeElement).toBe(field)
    // someone in another control stays there
    const stuck = q('forgot')!
    stuck.focus()
    doc.dispatchEvent(new DomEvent('visibilitychange'))
    doc.dispatchEvent(new DomEvent('focus'))
    expect(doc.activeElement).toBe(stuck)
    await act(() => render(null, root as never))
    // where a passkey may be the lock, the field shows once the way is read, and takes focus then
    await use(standInPasskey('without'))
    await show(await locked(), Unlock)
    expect(doc.activeElement).toBe(q('password'))
  })

  it('the passkey’s square ready when the panel opens: focused, so Enter or Space presses it, never pressed by itself', async () => {
    const db = await lockOn('with')
    const square = q('unlock-passkey')!
    expect(doc.activeElement).toBe(square)
    expect([square.localName, square.getAttribute('type')]).toEqual(['button', 'button'])
    expect(square.getAttribute('aria-busy')).toBeNull()
    expect(vaultView(db).status).toBe('locked')
    square.blur()
    doc.dispatchEvent(new DomEvent('focus'))
    expect(doc.activeElement).toBe(square)
  })

  it('Can’t unlock? on the password’s lock: with a manager key its sentences and fold; in the flat wallet its recovery words alone, and no fold', async () => {
    let db = await locked()
    await use(stub)
    await show(db, Unlock)
    await act(() => q('forgot')!.click())
    expect(q('forgot-lead')!.textContent).toBe(TEXTS.forgotLead('password'))
    expect(q('forgot-details')).not.toBeNull()
    await act(() => render(null, root as never))
    NO_BACKUP.on = true
    db = await locked()
    await show(db, Unlock)
    await act(() => q('forgot')!.click())
    expect(q('forgot-lead')!.textContent).toBe('Without your password, only its recovery words can restore this wallet. If you have them, delete it here, then choose “I have a wallet”. Without them, it can’t be opened again.')
    expect(q('forgot-details')).toBeNull()
    expect(q('forget-all')).not.toBeNull()
  })

  it('the setup’s choice (1B) where a passkey is offered: the passkey first, the password instead; refused, its line', async () => {
    const db = await openDb(new IDBFactory())
    await use(standInPasskey('without', { register: 'refuses' }))
    await show(db, () => h(CreatePassword, { path: '/setup/start/create' }))
    expect(q('lock-choice')).not.toBeNull()
    expect(doc.querySelector('.lock-choice__title')!.textContent).toBe('Unlock with a passkey')
    expect(q('lock-choice-passkey')!.textContent).toBe('Use a passkey')
    expect(q('lock-choice-password')!.textContent).toBe('Use a password instead')
    expect(q('lock-choice-lost')!.textContent).toBe('One lock only. If you lose it, set this browser up again from your recovery words.')
    await act(() => q('lock-choice-passkey')!.click())
    await settle()
    expect(q('error')!.textContent).toBe(PASSKEY_ERRORS.refused)
    expect(vaultView(db).status).toBe('none')
    await act(() => q('lock-choice-password')!.click())
    expect(q('lock-choice')).toBeNull()
    expect(q('vault-create')).not.toBeNull()
  })

  it('the setup with the stub: the password’s screen, no choice', async () => {
    const db = await openDb(new IDBFactory())
    await use(stub)
    await show(db, () => h(CreatePassword, { path: '/setup/start/create' }))
    expect(q('lock-choice')).toBeNull()
    expect(q('vault-create')).not.toBeNull()
  })

  it('the passkey’s square does nothing while deleting keys is under way', async () => {
    const db = await locked()
    const inner = standInPasskey('with')
    const unlockSpy = vi.fn(inner.unlock)
    await use({ ...inner, unlock: unlockSpy })
    let release!: () => void
    let hit!: () => void
    const entered = new Promise<void>((r) => (hit = r))
    const unwatch = watchVaultDeletion(() => {
      hit()
      return new Promise<void>((r) => (release = r))
    })
    try {
      await show(db, Unlock)
      await act(() => q('forgot')!.click())
      vi.useFakeTimers({ toFake: ['setTimeout', 'clearTimeout'] })
      try {
        await act(() => void q('forget-all')!.dispatchEvent(new DomEvent('pointerdown', { bubbles: true })))
        await act(async () => {
          await vi.advanceTimersByTimeAsync(1500)
        })
      } finally {
        vi.useRealTimers()
      }
      await entered
      await settle()
      expect(q('unlock-passkey')!.getAttribute('aria-disabled')).toBe('true')
      await act(() => q('unlock-passkey')!.click())
      expect(unlockSpy).not.toHaveBeenCalled()
      release()
      await settle()
    } finally {
      unwatch()
    }
  })

  it('a failed passkey read on a passkey-only vault never routes to a password form: shows retry and Can’t unlock?, and recovers on retry', async () => {
    const db = await openDb(new IDBFactory())
    let fail = true
    const inner = standInPasskey('with')
    await use({
      ...inner,
      available: async () => (fail ? 'yes' : inner.available()),
      registered: async (d) => {
        if (fail) throw new Error('passkey storage unavailable')
        return inner.registered(d)
      },
    })
    await show(db, Unlock)
    await vi.waitFor(async () => {
      await settle()
      expect(q('lock-retry')).not.toBeNull()
    })
    expect(q('password')).toBeNull()
    expect(q('unlock')).toBeNull()
    expect(q('unlock-passkey')).toBeNull()
    expect(q('lock-read-error')!.textContent).toBe('passkey storage unavailable')
    expect(doc.querySelectorAll('[role="alert"]').map((el) => el.textContent)).toEqual(['passkey storage unavailable'])
    await act(() => q('forgot')!.click())
    expect(q('forgot-lead')!.textContent).not.toContain('your password')
    expect(q('forget-all')).not.toBeNull()
    fail = false
    await act(() => q('lock-retry')!.click())
    await vi.waitFor(async () => {
      await settle()
      expect(q('unlock-passkey')).not.toBeNull()
    })
  })

  const unread = async () => {
    throw new Error('passkey storage unavailable')
  }
  it.each([
    ['passkey-only vault whose lock can’t be read', 'with', unread, false],
    ['password vault whose lock can’t be read', 'without', unread, true],
    ['passkey vault', 'with', undefined, false],
    ['password vault', 'without', undefined, true],
  ] as const)('a failed held delete says so once, under its own button, never as a wrong password: a %s (#365)', async (_, kind, registered, password) => {
    const db = password ? await locked() : await openDb(new IDBFactory())
    await use({ ...standInPasskey(kind), ...(registered ? { available: async () => 'yes', registered } : {}) })
    await show(db, Unlock)
    await vi.waitFor(async () => {
      await settle()
      expect(q(registered ? 'lock-retry' : password ? 'password' : 'unlock-passkey')).not.toBeNull()
    })
    await act(() => q('forgot')!.click())
    const wipe = vi.spyOn(db, 'transaction').mockImplementation(() => {
      throw new Error('delete failed')
    })
    vi.useFakeTimers({ toFake: ['setTimeout', 'clearTimeout'] })
    try {
      await act(() => void q('forget-all')!.dispatchEvent(new DomEvent('pointerdown', { bubbles: true })))
      await act(async () => {
        await vi.advanceTimersByTimeAsync(1500)
      })
    } finally {
      vi.useRealTimers()
    }
    await settle()
    expect(wipe).toHaveBeenCalled()
    expect(doc.querySelectorAll('[role="alert"]').map((el) => el.textContent)).toEqual(['delete failed'])
    expect(q('forgot-fold')!.querySelector('[data-testid="delete-error"]')).not.toBeNull()
    expect(q('lock-read-error')?.textContent).toBe(registered && 'passkey storage unavailable')
    if (password) expect(q('password')!.getAttribute('aria-invalid')).toBeNull()
    expect(q('forget-all')!.hasAttribute('disabled')).toBe(false)
  })

  it('a failed passkey read on a password vault keeps the password field beside retry, mentions it in Can’t unlock?, keeps a single alert on wrong password, and unlocks the vault', async () => {
    const db = await locked()
    const inner = standInPasskey('without')
    await use({
      ...inner,
      available: async () => 'yes',
      registered: async () => {
        throw new Error('passkey storage unavailable')
      },
    })
    await show(db, Unlock)
    await vi.waitFor(async () => {
      await settle()
      expect(q('lock-retry')).not.toBeNull()
    })
    expect(q('lock-read-error')!.textContent).toBe('passkey storage unavailable')
    expect(doc.querySelectorAll('[role="alert"]').map((el) => el.textContent)).toEqual(['passkey storage unavailable'])
    expect(q('unlock-passkey')).toBeNull()
    const field = q('password')! as MiniElement & { value: string }
    expect(field).not.toBeNull()
    expect(q('unlock')).not.toBeNull()
    expect(doc.activeElement).toBe(field)
    await act(() => q('forgot')!.click())
    expect(q('forgot-lead')!.textContent).toContain('your password above')
    const type = async (v: string) => {
      await act(() => {
        field.value = v
        field.dispatchEvent(new DomEvent('input', { bubbles: true }))
      })
    }
    const submit = () => act(() => void doc.querySelector('.lock__form')!.dispatchEvent(new DomEvent('submit', { bubbles: true })))
    await type('not the password')
    await submit()
    await vi.waitFor(async () => {
      await settle()
      expect(doc.querySelector('.lock__form [data-testid="error"]')).not.toBeNull()
    })
    expect(doc.querySelectorAll('[role="alert"]').map((el) => el.textContent)).toEqual(['That password is wrong.'])
    expect(q('lock-read-error')!.getAttribute('role')).toBeNull()
    expect(field.getAttribute('aria-invalid')).toBe('true')
    expect(field.getAttribute('aria-describedby')).toBe(q('error')!.getAttribute('id'))
    expect(vaultView(db).status).toBe('locked')
    await act(() => q('lock-retry')!.click())
    await vi.waitFor(async () => {
      await settle()
      expect(doc.querySelectorAll('[role="alert"]').map((el) => el.textContent)).toEqual(['passkey storage unavailable'])
    })
    expect(q('error')).toBeNull()
    await type(PASSWORD)
    await submit()
    await vi.waitFor(() => expect(vaultView(db).status).toBe('unlocked'))
  })

  it('the lock screen does not read dapp-ext’s queue on its own, and shows the waiting note only when given a waiting count', async () => {
    const db = await locked()
    await use(stub)
    const pending = enqueue({ origin: 'https://app.uniswap.org', tabId: null }, null, { kind: 'connect' })
    pending.catch(() => {})
    try {
      expect(asks()).toHaveLength(1)
      await show(db, Unlock)
      expect(q('unlock-waiting')).toBeNull()
      await act(() => render(null, root as never))
      await show(db, () => h(Unlock, { waiting: 1 }))
      expect(q('unlock-waiting')!.textContent).toBe('A site is waiting for you. Unlock to see its request.')
      await act(() => render(null, root as never))
      await show(db, () => h(Unlock, { waiting: 2 }))
      expect(q('unlock-waiting')!.textContent).toBe('2 requests are waiting for you. Unlock to see them.')
    } finally {
      for (const a of [...asks()]) reject(a)
    }
  })

  it('in the two-chain wallet with a recovery guardian (/flat/chains), NO_BACKUP wording never claims deleting is the only way on', async () => {
    NO_BACKUP.on = true
    let db = await openDb(new IDBFactory())
    await use(standInPasskey('without'))
    await show(db, () => h(CreatePassword, { path: '/flat/chains' }))
    expect(q('lock-choice-lost')!.textContent).toContain('recovery guardian')
    expect(q('lock-choice-lost')!.textContent).not.toContain('the only way on is to delete it')
    await act(() => q('lock-choice-password')!.click())
    expect(q('password-forget-note')!.textContent).toContain('recovery guardian')
    await act(() => render(null, root as never))

    db = await locked()
    await use(stub)
    await show(db, () => h(Unlock, { path: '/flat/chains' }))
    await act(() => q('forgot')!.click())
    expect(q('forgot-lead')!.textContent).toContain('recovery guardian')
    expect(q('forgot-lead')!.textContent).not.toContain('it has no backup')
    expect(TEXTS.readForgotLead(true, true)).toContain('your password above')
    expect(TEXTS.readForgotLead(true, true)).toContain('recovery guardian')
    expect(TEXTS.readForgotLead(false, true)).toContain('your password above')
    expect(TEXTS.readForgotLead(false, true)).toContain('only if you have its recovery words')
  })
})

describe('the play states', () => {
  it('list the setup’s choice and the passkey’s lock, each once in the catalog', () => {
    expect(PASSKEY_STATES.map((s) => s.id)).toEqual([
      'passkey-real',
      'signup-lock-choice',
      'signup-lock-choice-refused',
      'signup-lock-choice-flat',
      'signup-lock-choice-phone',
      'locked-passkey',
      'locked-passkey-waiting',
      'locked-passkey-failed',
      'locked-passkey-site',
      'locked-passkey-stuck',
      'locked-passkey-stuck-flat',
      'locked-passkey-password',
      'locked-wrong',
      'locked-site',
      'locked-stuck',
      'locked-stuck-flat',
    ])
    for (const s of PASSKEY_STATES) expect(STATES.filter((t) => t.id === s.id)).toHaveLength(1)
  })
})

// Unlocking with a passkey (#114; screens/passkey.tsx; design/components.css, 36): the setup's
// choice of the lock (1B) and the passkey's lock (2A6), on the play page's stand-in passkey
// (play/passkey.ts); the browser's own passkey, asked for real, in passkey-real; and the password's
// lock as 2A6 too (Q320), with no passkey offered. Each lock state starts from the
// sample's password, records and team Safe, the vault under the sample password, which the
// stand-in's passkey opens. The states are the play page's older stand-ins, whose manager key sets
// this browser up again, except those named -flat: the flat wallet's, which only its recovery words restore (NO_BACKUP).

import { enqueue } from '../lib/dapp-ext'
import { setPasskey } from '../lib/passkey'
import { lock, vaultView } from '../lib/vault'
import { NO_BACKUP } from '../screens/passkey'
import { UNISWAP } from './chrome'
import { go } from '../ui'
import { type PasskeyAnswers, type PasskeyDevice, REAL_PASSKEY, seedPasskey } from './passkey'
import type { State } from './states'
import { password, safes, sampleAccount, settings, type World } from './world'

/** The first element `selector` finds, once there is one. */
async function shown(selector: string): Promise<HTMLElement> {
  for (let i = 0; i < 300; i++) {
    const el = document.querySelector<HTMLElement>(selector)
    if (el) return el
    await new Promise((r) => setTimeout(r, 50))
  }
  throw new Error(`play: ${selector} never showed`)
}

const click = async (selector: string) => (await shown(selector)).click()

/** Before the setup: the sample's records with no lock yet, a passkey offered. */
const setup = (answers?: PasskeyAnswers) => async (db: IDBDatabase) => {
  await sampleAccount(db)
  seedPasskey('without', answers)
}

/** Locked by the auto-lock: the sample's records, the lock `device`'s. */
const locked = (device: PasskeyDevice, answers?: PasskeyAnswers) => async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
  seedPasskey(device, answers)
  await lock(db)
}

/** The password's lock by the auto-lock, with no passkey offered. */
const lockedPassword = async (db: IDBDatabase, w: World) => {
  await password(db)
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
  await lock(db)
}

/** The flat wallet's: its recovery words alone. */
const flat = (seed: (db: IDBDatabase, w: World) => Promise<void>) => async (db: IDBDatabase, w: World) => {
  NO_BACKUP.on = true
  await seed(db, w)
}

/** The sample wallet with no lock yet and the browser's own passkeys: once one is set, Home. */
const realPasskey: { db: IDBDatabase | null } = { db: null }
const forReal = async (db: IDBDatabase, w: World) => {
  NO_BACKUP.on = true
  await settings(db, w)
  await sampleAccount(db)
  await safes(db)
  setPasskey(REAL_PASSKEY)
  realPasskey.db = db
}
const homeOnceSet = async () => {
  while (realPasskey.db && vaultView(realPasskey.db).status !== 'unlocked') await new Promise((r) => setTimeout(r, 100))
  go('/')
}

/** A site's request, once the lock shows. */
const siteWaits = async (selector: string) => {
  await shown(selector)
  enqueue({ origin: UNISWAP, tabId: null }, null, { kind: 'connect' }).catch(() => {})
}

const LOCK = '[data-testid="unlock-passkey"]'

export const PASSKEY_STATES: State[] = [
  {
    id: 'passkey-real',
    label: 'For real, with this browser’s own passkeys (#114): set one up in the password’s place, land on Home, then send: “Sign and send” asks for the passkey and nothing is held; Lock now in the bar’s menu, then unlock with it. The wallet’s money is the sample’s, and nothing is sent',
    route: '/setup/start/create',
    seed: forReal,
    then: homeOnceSet,
  },
  {
    id: 'signup-lock-choice',
    label: 'The setup’s first screen where this browser can keep a passkey (1B, #114): “Choose a lock”, the fingerprint icon at 48 px, “Unlock with a passkey”, “Touch ID, Face ID, Windows Hello, or a phone’s fingerprint or face. No password is set.”, “Use a passkey” in amber at 56 px with the icon, “Use a password instead” under it; at the foot “One lock only. If you lose it, set this browser up again from your recovery words.” and the fold “If a passkey can’t be used”. Use a passkey: the stand-in makes it and the setup goes on with no password',
    route: '/setup/start/create',
    seed: setup(),
  },
  {
    id: 'signup-lock-choice-refused',
    label: 'The setup’s choice, the passkey refused: “Use a passkey” pressed and the passkey gave no secret, “This passkey can’t keep your keys safe. Choose another place to save it, or use a password.” under the buttons; nothing is made',
    route: '/setup/start/create',
    seed: setup({ register: 'refuses' }),
    then: async () => {
      await click('[data-testid="lock-choice-passkey"]')
      await shown('[data-testid="lock-choice"] [data-testid="error"]')
    },
  },
  {
    id: 'signup-lock-choice-flat',
    label: 'The setup’s choice in the flat wallet, which only its recovery words restore (Q320): the foot’s line “One lock only. If you lose it, only your recovery words can restore this wallet.”',
    route: '/setup/start/create',
    seed: flat(setup()),
  },
  {
    id: 'signup-lock-choice-phone',
    label: 'The setup’s choice on More options’ phone: the foot’s line “One lock only. If you lose it, set this browser up again with your phone.”',
    route: '/setup/device/phone',
    seed: setup(),
  },
  {
    id: 'locked-passkey',
    label: 'Locked, the passkey the lock (2A6, #114): the top strip, the # mark and “Winterlock”, “Locked” muted; a tinted band edge to edge, “Welcome back” and the 72 px amber square with the fingerprint icon, “Unlock” under it, named “Unlock wallet with Touch ID” on a Mac; “Can’t unlock?” beside Feedback; the turning mark under them. The prompt never starts by itself: the square opens the wallet (the stand-in’s passkey)',
    route: '/',
    seed: locked('with'),
  },
  {
    id: 'locked-passkey-waiting',
    label: 'The passkey’s lock while the browser’s prompt is open (the stand-in’s waits): the square’s light crossing again and again, “Waiting…” under it',
    route: '/',
    seed: locked('with', { unlock: 'waits' }),
    then: () => click(LOCK),
  },
  {
    id: 'locked-passkey-failed',
    label: 'The passkey’s lock after a passkey that didn’t unlock: “That passkey didn’t unlock Winterlock. Try again with the one you set up for it.” in the band under “Unlock”',
    route: '/',
    seed: locked('with', { unlock: 'fails' }),
    then: async () => {
      await click(LOCK)
      await shown('[data-testid="vault-unlock"] [data-testid="error"]')
    },
  },
  {
    id: 'locked-passkey-site',
    label: 'The passkey’s lock with a site’s request waiting, on the play page only (no build passes the lock a count): “A site is waiting for you. Unlock to see its request.” in a pending note under the band, over “Can’t unlock?” and Feedback',
    route: '/',
    seed: locked('with'),
    then: () => siteWaits(LOCK),
  },
  {
    id: 'locked-passkey-stuck',
    label: 'The passkey’s lock, “Can’t unlock?” open: under the row, without your passkey nobody can open this browser’s keys, set it up again with your manager key, the fold “What is lost, and why” and “Hold to delete Winterlock’s keys and settings here”; the turning mark gone while it is open, back once it closes; neither “Can’t unlock?” nor Feedback moves',
    route: '/',
    seed: locked('with'),
    then: () => click('[data-testid="forgot"]'),
  },
  {
    id: 'locked-passkey-stuck-flat',
    label: 'The passkey’s lock in the flat wallet, “Can’t unlock?” open (Q320): “Without your passkey, only its recovery words can restore this wallet. If you have them, delete it here, then choose “I have recovery words”. Without them, it can’t be opened again.” and the hold to delete; no manager key, no recovery words, no fold under the lead',
    route: '/',
    seed: flat(locked('with')),
    then: () => click('[data-testid="forgot"]'),
  },
  {
    id: 'locked-passkey-password',
    label: 'Locked on a browser that can keep a passkey but has the password as its lock: the password’s lock (2A6, Q320), no passkey',
    route: '/',
    seed: locked('without'),
  },
  {
    id: 'locked-wrong',
    label: 'The password’s lock after a wrong password (Q320): “That password is wrong.” under the field, which is marked invalid, in the band; the turning mark goes down under the foot, so nothing scrolls',
    route: '/',
    seed: lockedPassword,
    then: async () => {
      const field = (await shown('[data-testid="password"]')) as HTMLInputElement
      field.value = 'not the password'
      field.dispatchEvent(new Event('input', { bubbles: true }))
      await new Promise((r) => setTimeout(r, 50))
      await click('[data-testid="unlock"]')
      await shown('[data-testid="vault-unlock"] [data-testid="error"]')
    },
  },
  {
    id: 'locked-site',
    label: 'The password’s lock with a site’s request waiting, on the play page only (no build passes the lock a count; Q320): “A site is waiting for you. Unlock to see its request.” in a pending note under the band, over “Can’t unlock?” and Feedback; the turning mark goes down under the foot, so nothing scrolls',
    route: '/',
    seed: lockedPassword,
    then: () => siteWaits('[data-testid="password"]'),
  },
  {
    id: 'locked-stuck',
    label: 'The password’s lock, “Can’t unlock?” open, on the older stand-ins with a manager key (Q320): the passkey’s sentences with the password, the fold “What is lost, and why” and the hold to delete; the turning mark gone while it is open',
    route: '/',
    seed: lockedPassword,
    then: () => click('[data-testid="forgot"]'),
  },
  {
    id: 'locked-stuck-flat',
    label: 'The password’s lock in the flat wallet, “Can’t unlock?” open (Q320): “Without your password, only its recovery words can restore this wallet. If you have them, delete it here, then choose “I have recovery words”. Without them, it can’t be opened again.” and the hold to delete',
    route: '/',
    seed: flat(lockedPassword),
    then: () => click('[data-testid="forgot"]'),
  },
]

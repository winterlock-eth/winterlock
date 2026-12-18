// Unlocking with a passkey (#114; screens/passkey.tsx; design/components.css, 36): the setup's
// choice of the lock (1B) and the passkey's lock (2A6), on the play page's stand-in passkey
// (play/passkey.ts), as the app's stub shows no passkey until the browser's passkey code is
// written. Each lock state starts from the sample's password, records and team Safe, the vault
// under the sample password, which the stand-in's passkey opens.

import { enqueue } from '../lib/dapp-ext'
import { lock } from '../lib/vault'
import { UNISWAP } from './chrome'
import { type PasskeyAnswers, type PasskeyDevice, seedPasskey } from './passkey'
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
  await lock(db, 'idle')
}

const LOCK = '[data-testid="unlock-passkey"]'

export const PASSKEY_STATES: State[] = [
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
    label: 'The passkey’s lock with a site’s request waiting: “A site is waiting for you. Unlock to see its request.” in a pending note under the band, over “Can’t unlock?” and Feedback',
    route: '/',
    seed: locked('with'),
    then: async () => {
      await shown(LOCK)
      enqueue({ origin: UNISWAP, tabId: null }, null, { kind: 'connect' }).catch(() => {})
    },
  },
  {
    id: 'locked-passkey-stuck',
    label: 'The passkey’s lock, “Can’t unlock?” open: under the row, without your passkey nobody can open this browser’s keys, set it up again with your manager key, the fold “What is lost, and why” and “Hold to delete Winterlock’s keys and settings here”; the turning mark gone while it is open, back once it closes; neither “Can’t unlock?” nor Feedback moves',
    route: '/',
    seed: locked('with'),
    then: () => click('[data-testid="forgot"]'),
  },
  {
    id: 'locked-passkey-password',
    label: 'Locked on a browser that can keep a passkey but has the password as its lock: the password’s lock as it is, no passkey',
    route: '/',
    seed: locked('without'),
  },
]

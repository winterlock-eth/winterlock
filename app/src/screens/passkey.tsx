// Unlocking with a passkey (lib/passkey.ts): one way to unlock, chosen at the setup, a passkey or a
// password, never both. Its words for what the passkey was made on; the setup's choice
// (LockChoice, before the password's screen, screens/lock.tsx); what the lock shows for the way
// chosen (screens/lock.tsx, Unlock); and Settings' Unlock group, which switches from one way to the
// other. Where no passkey is shown (the stub's "hidden"), none of them shows.

import { useEffect, useId, useState } from 'preact/hooks'
import { useApp } from '../app'
import type { AdminDeviceRecord } from '../lib/db'
import { type Availability, type PasskeyRecord, passkey } from '../lib/passkey'
import { type Os, osOf } from '../lib/platform'
import { checkNewPassword, vaultView } from '../lib/vault'
import { ErrorLine, Panel, Progress, Screen, Term, useAction } from '../ui'
import { COMPANION, passwordSteps } from './setup'

/** The platform's own names: its unlock with a passkey made on the device, and the device. */
const PLATFORMS: Record<Exclude<Os, 'other'>, { unlock: string; device: string }> = {
  mac: { unlock: 'Touch ID', device: 'this Mac' },
  windows: { unlock: 'Windows Hello', device: 'this PC' },
}

/** The name the setup's choice gives the passkey: the platform's own unlock, where the browser
 * says which it is. */
export const offerName = (os: Os): string | null => (os === 'other' ? null : PLATFORMS[os].unlock)

/** What the lock's button names: what the passkey was made on, the platform's own unlock for this
 * device's; null where only "your passkey" is known. */
export function unlockName(os: Os, rec: PasskeyRecord): string | null {
  if (rec.kind === 'platform') return offerName(os)
  if (rec.kind === 'phone') return 'your phone'
  if (rec.kind === 'security-key') return 'your security key'
  return null
}

/** Where Settings says the passkey is; null where that isn't known. */
export function passkeyPlace(os: Os, rec: PasskeyRecord): string | null {
  if (rec.kind === 'platform') return os === 'other' ? 'this device' : PLATFORMS[os].device
  if (rec.kind === 'phone') return 'your phone'
  if (rec.kind === 'security-key') return 'your security key'
  return null
}

/** Where the admin key is, which sets this browser up again once its lock is lost: `words`, 12
 * words in this browser; `phone` or `board`; `admin`, a phone or a board not named yet; `companion`,
 * both keys on the offline phone, which is paired again. */
export type AdminPlace = 'words' | 'phone' | 'board' | 'admin' | 'companion'

/** At the setup, from the path the welcome chose (screens/setup.tsx): 12 new words from its three
 * choices, 12 words moved here or entered again, or the phone, the board or the offline phone
 * named in More options; after a delete, the phone or the board not named yet. */
export function setupPlace(path: string): AdminPlace {
  const [, , kind, which] = path.split('/')
  if (kind === 'start' || kind === 'words') return 'words'
  if (kind === 'device') {
    if (__COMPANION_PHONE__ && which === COMPANION) return 'companion'
    if (which === 'phone' || which === 'board') return which
    if (which === 'browser') return 'words'
  }
  return 'admin'
}

/** Once set up, from this browser's record. */
export function recordPlace(dev: AdminDeviceRecord | null): AdminPlace {
  if (dev?.txDevice === 'phone') return 'companion'
  if (dev?.adminDevice === 'phone' || dev?.adminDevice === 'board') return dev.adminDevice
  return dev ? 'words' : 'admin'
}

/** How this browser is set up again from the admin key, in the trade-off's line. */
const AGAIN: Record<Exclude<AdminPlace, 'companion'>, string> = {
  words: 'from your 12 words',
  phone: 'with your phone',
  board: 'with your board',
  admin: 'with your admin key',
}

/** What gives this browser a new key, in the trade-off's tip. */
const NEW_KEY: Record<Exclude<AdminPlace, 'companion'>, string> = {
  words: 'your 12 words give back your admin key, which gives this browser a new one',
  phone: 'the admin key on your phone gives this browser a new one',
  board: 'the admin key on your board gives this browser a new one',
  admin: 'your admin key gives this browser a new one',
}

/** The sentences of these screens, in one place. `name`: unlockName's or offerName's. */
export const TEXTS = {
  // the lock (screens/lock.tsx, Unlock)
  unlock: (name: string | null) => `Unlock with ${name ?? 'your passkey'}`,
  asking: 'Waiting for your passkey',
  /** the way out without the passkey, in "Forgot your password?"'s place */
  stuck: 'Can’t unlock?',
  // the setup's choice (LockChoice)
  choiceTitle: 'Choose a lock',
  choiceLabel: 'Lock this browser with:',
  choicePasskey: (name: string | null) => name ?? 'A passkey',
  choicePassword: 'A password',
  making: 'Setting up your passkey',
  /** the trade-off in one line: without a password, a lost passkey means the setup again */
  lost: (a: AdminPlace) => (a === 'companion' ? 'If you lose the passkey, you pair your phone with this browser again.' : `If you lose the passkey, you set this browser up again ${AGAIN[a]}.`),
  /** its detail, in the line's tip */
  lostWhy: (a: AdminPlace) =>
    a === 'companion'
      ? 'Without the passkey, nobody can open this browser’s pairing. Both signing keys stay on your phone: you delete the pairing here and pair your phone again.'
      : `Without the passkey, nobody can open this browser’s keys: they were made here at random and exist nowhere else. Your funds stay in your Safes. This browser’s key is one of your Winterlock signer’s three slots, and ${NEW_KEY[a]}.`,
  // Settings (UnlockSettings): `place` from passkeyPlace
  panel: 'Unlock',
  state: (rec: PasskeyRecord | null, place: string | null) => (!rec ? 'Password: set' : place ? `Passkey: on ${place}` : 'Passkey: set up'),
  toPassword: 'Switch to a password',
  toPasskey: 'Switch to a passkey',
  toPasswordFirst: 'Your passkey is asked first. Then the password is the only way to unlock: the passkey no longer does.',
  removeStays: (rec: PasskeyRecord) => `The passkey itself stays ${rec.kind === 'security-key' ? 'on your security key' : 'in your password manager'}. You can delete it there.`,
  toPasskeyFirst: 'Then the passkey is the only way to unlock: your password no longer does.',
  newPassword: 'A password',
  newAgain: 'The same again',
  setPassword: 'Set the password',
  settingPassword: 'Setting your password',
  password: 'Your password',
  switchTo: (name: string | null) => `Switch to ${name ?? 'a passkey'}`,
  keepPasskey: 'Keep the passkey',
  keepPassword: 'Keep the password',
  whatLabel: 'What a passkey does',
  what: (companion: boolean) => (companion ? 'It unlocks Winterlock in this browser, in a password’s place.' : 'It unlocks your keys in this browser, in a password’s place.'),
  whatNot: (companion: boolean) => (companion ? 'It doesn’t sign, and it doesn’t replace the keys on your phone.' : 'It doesn’t sign or move them, and it doesn’t replace your admin key.'),
  unavailable: 'This device can’t keep your keys safe with a passkey.',
}

/** What the lock shows for the way chosen: with a passkey, its one button's words (`name`, what it
 * was made on) and "Can't unlock?"; null with the password, which keeps the lock as it is. */
export function lockFace(os: Os, rec: PasskeyRecord | null): { name: string | null; unlock: string; stuck: string } | null {
  if (!rec) return null
  const name = unlockName(os, rec)
  return { name, unlock: TEXTS.unlock(name), stuck: TEXTS.stuck }
}

/** What Settings' Unlock group offers for the way chosen: with a passkey, to switch to a password;
 * with the password, to switch to a passkey where this browser can keep one, else only the line
 * that it can't; null where no passkey is shown. */
export function switchOf(can: Availability | null, rec: PasskeyRecord | null): 'to-password' | 'to-passkey' | 'unavailable' | null {
  if (rec) return 'to-password'
  if (can === 'yes') return 'to-passkey'
  if (can === 'no') return 'unavailable'
  return null
}

/** The screens that read the way, told when Settings switches it. */
const readers = new Set<() => void>()

/** The way this browser's keys are locked, once read: `can`, what this browser can do with a
 * passkey (null while it reads); `rec`, the passkey where it is the lock, else null (the password).
 * Read again after a switch in Settings. */
export function useLockWay(db: IDBDatabase): { can: Availability | null; rec: PasskeyRecord | null } {
  const [way, setWay] = useState<{ can: Availability | null; rec: PasskeyRecord | null }>({ can: null, rec: null })
  const [reads, setReads] = useState(0)
  useEffect(() => {
    const again = () => setReads((n) => n + 1)
    readers.add(again)
    return () => void readers.delete(again)
  }, [])
  useEffect(() => {
    let gone = false
    const p = passkey()
    Promise.all([p.available(), p.registered(db)]).then(
      ([can, rec]) => gone || setWay({ can, rec }),
      () => gone || setWay({ can: 'hidden', rec: null }),
    )
    return () => {
      gone = true
    }
  }, [db, reads])
  return way
}

/** The setup's first screen where this browser can keep a passkey (screens/lock.tsx,
 * CreatePassword): how to lock it, the passkey or a password, side by side in one row, neither the
 * primary. The passkey is made at once and the setup goes on, with no password (the vault made,
 * the gate opens on the setup's next screen); a closed prompt leaves the screen as it was. "A
 * password" goes on to the password's screen. Under the row, the trade-off in one line, worded for
 * where the admin key is, its detail in the tip. `path`: where the setup opens; `goal`: the line
 * the password's screen opens with on that path, where it has one. */
export function LockChoice(props: { path: string; onPassword: () => void; goal?: string | null }) {
  const db = useApp().env.db
  const act = useAction()
  const id = useId()
  const name = offerName(osOf())
  const place = setupPlace(props.path)
  async function viaPasskey() {
    await act.run(async (step) => (step(TEXTS.making), await passkey().register(db)))
  }
  return (
    <Screen title={TEXTS.choiceTitle} back="/" testid="lock-choice" steps={passwordSteps(props.path)}>
      <div class="spaced">
        {props.goal && <p data-testid="password-goal">{props.goal}</p>}
        <div class="spaced" role="group" aria-labelledby={id}>
          <p id={id} class="field__label">
            {TEXTS.choiceLabel}
          </p>
          <div class="lock-choice">
            <button type="button" class="btn btn--secondary" data-testid="lock-choice-passkey" data-name={name ?? 'passkey'} disabled={act.busy} onClick={viaPasskey}>
              {TEXTS.choicePasskey(name)}
            </button>
            <button type="button" class="btn btn--secondary" data-testid="lock-choice-password" disabled={act.busy} onClick={props.onPassword}>
              {TEXTS.choicePassword}
            </button>
          </div>
        </div>
        <ErrorLine error={act.error} />
        <Progress step={act.step} started={act.started} />
        <p data-testid="lock-choice-lost" data-place={place}>
          <Term tip={TEXTS.lostWhy(place)}>{TEXTS.lost(place)}</Term>
        </p>
      </div>
    </Screen>
  )
}

/** Settings' Unlock group, under the lock's: the way chosen, and the switch to the other, never
 * both at once. With a passkey, "Switch to a password": the passkey asked first, then the new
 * password set, then the passkey's copy gone. With the password, "Switch to a passkey" where this
 * browser can keep one: the password asked first, as whoever uses an unlocked browser mustn't put
 * a lock of their own on it, and the trade-off said first. Where this browser can't keep the keys
 * safe with a passkey, one line and nothing to press. Nothing before a lock is set, nor where no
 * passkey is shown. */
export function UnlockSettings() {
  const app = useApp()
  const db = app.env.db
  const { can, rec } = useLockWay(db)
  const [open, setOpen] = useState(false)
  const [pw, setPw] = useState('')
  const [next, setNext] = useState('')
  const [again, setAgain] = useState('')
  const act = useAction()
  const offer = switchOf(can, rec)
  if (vaultView(db).status === 'none' || !offer) return null
  const companion = app.adminDevice?.txDevice === 'phone'
  const name = offerName(osOf())
  function close() {
    setOpen(false)
    setPw('')
    setNext('')
    setAgain('')
    act.setError(null)
  }
  async function toPasskey(e: Event) {
    e.preventDefault()
    if (await act.run(async (step) => (step(TEXTS.making), await passkey().register(db, pw)))) {
      close()
      readers.forEach((f) => f())
    }
  }
  async function toPassword(e: Event) {
    e.preventDefault()
    const done = await act.run(async (step) => {
      checkNewPassword(next, again)
      step(TEXTS.asking)
      return passkey().remove(db, next)
    })
    if (done) {
      close()
      readers.forEach((f) => f())
    }
  }
  const field = (label: string, testid: string, value: string, set: (v: string) => void, autocomplete: string) => (
    <label>
      {label}
      <input class="input" type="password" data-testid={testid} autocomplete={autocomplete} value={value} onInput={(e) => set((e.target as HTMLInputElement).value)} />
    </label>
  )
  return (
    <Panel title={TEXTS.panel} testid="unlock-panel">
      <p data-testid="passkey-state" data-state={rec ? 'passkey' : 'password'} data-kind={rec?.kind ?? ''}>
        {TEXTS.state(rec, rec && passkeyPlace(osOf(), rec))}
      </p>
      {offer === 'unavailable' && (
        <p class="t-small" data-testid="passkey-unavailable">
          {TEXTS.unavailable}
        </p>
      )}
      {offer !== 'unavailable' && !open && (
        <div class="actions row">
          <button type="button" class="btn btn--secondary" data-testid="passkey-switch" data-to={rec ? 'password' : 'passkey'} onClick={() => setOpen(true)}>
            {rec ? TEXTS.toPassword : TEXTS.toPasskey}
          </button>
        </div>
      )}
      {open && rec && (
        <form class="actions" onSubmit={toPassword} data-testid="passkey-to-password">
          <div class="note note--pending">
            <p class="t-small">{TEXTS.toPasswordFirst}</p>
            <p class="t-small">{TEXTS.removeStays(rec)}</p>
          </div>
          {field(TEXTS.newPassword, 'passkey-new-password', next, setNext, 'new-password')}
          {field(TEXTS.newAgain, 'passkey-new-again', again, setAgain, 'new-password')}
          <ErrorLine error={act.error} />
          <Progress step={act.step} started={act.started} />
          <div class="actions row">
            <button type="submit" class="btn btn--secondary" data-testid="passkey-to-password-submit" disabled={act.busy || !next}>
              {TEXTS.setPassword}
            </button>
            <button type="button" class="btn btn--quiet" data-testid="passkey-keep" disabled={act.busy} onClick={close}>
              {TEXTS.keepPasskey}
            </button>
          </div>
        </form>
      )}
      {open && !rec && (
        <form class="actions" onSubmit={toPasskey} data-testid="passkey-to-passkey">
          <div class="note note--pending">
            <p class="t-small">{TEXTS.toPasskeyFirst}</p>
            <p class="t-small">{TEXTS.lost(recordPlace(app.adminDevice))}</p>
          </div>
          {field(TEXTS.password, 'passkey-password', pw, setPw, 'current-password')}
          <ErrorLine error={act.error} />
          <Progress step={act.step} started={act.started} />
          <div class="actions row">
            <button type="submit" class="btn btn--secondary" data-testid="passkey-to-passkey-submit" disabled={act.busy || !pw}>
              {TEXTS.switchTo(name)}
            </button>
            <button type="button" class="btn btn--quiet" data-testid="passkey-keep" disabled={act.busy} onClick={close}>
              {TEXTS.keepPassword}
            </button>
          </div>
        </form>
      )}
      {offer !== 'unavailable' && (
        <details class="disclosure" data-testid="passkey-what">
          <summary class="disclosure__summary">{TEXTS.whatLabel}</summary>
          <div class="disclosure__body">
            <p class="t-small">{TEXTS.what(companion)}</p>
            <p class="t-small">{TEXTS.whatNot(companion)}</p>
          </div>
        </details>
      )}
    </Panel>
  )
}

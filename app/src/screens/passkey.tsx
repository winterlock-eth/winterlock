// Unlocking with a passkey (lib/passkey.ts; #114): one way to unlock, chosen at the setup, a passkey
// or a password, never both. Its words for what the passkey was made on; the setup's choice (1B,
// LockChoice, before the password's screen, screens/lock.tsx); and what the lock shows for the way
// chosen (2A6, screens/lock.tsx, Unlock), whose words, the password's too (Q320), are here. Where no
// passkey is shown (the stub's "hidden"), none of the passkey's screens shows: the play page puts
// its stand-in in the stub's place (play/passkey.ts).

import { useEffect, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { short } from '../lib/chain'
import { flatBuild } from '../lib/flat-networks'
import { type Availability, type PasskeyRecord, passkey } from '../lib/passkey'
import type { Os } from '../lib/platform'
import { vaultRecord } from '../lib/vault'
import { ErrorLine, Progress, Screen, ScreenFoot, icon, useAction } from '../ui'
import { RESTORE_ROUTE, setupAt } from './side-doors'

/** The platform's own name for its unlock with a passkey made on the device. */
const PLATFORMS: Record<Exclude<Os, 'other'>, string> = { mac: 'Touch ID', windows: 'Windows Hello' }

/** What the lock's button names: what the passkey was made on, the platform's own unlock for this
 * device's; null where only "a passkey" is known. */
export function unlockName(os: Os, rec: PasskeyRecord): string | null {
  if (rec.kind === 'platform') return os === 'other' ? null : PLATFORMS[os]
  if (rec.kind === 'phone') return 'your phone'
  if (rec.kind === 'security-key') return 'your security key'
  return null
}

/** Where the manager key is, which sets this browser up again once its lock is lost: `words`, the
 * recovery words made here; `phone` or `board`, More options' choices; `manager`, not named;
 * `companion`, the keys on Android Signer, which is paired again. */
export type ManagerPlace = 'words' | 'phone' | 'board' | 'manager' | 'companion'

/** At the setup, from the path the welcome chose (screens/side-doors.tsx, setupAt): "Create a new
 * wallet" and the intros' Create wallet make the words here; More options names the phone or the
 * board; "Pair Android Signer" pairs the phone. */
export function setupPlace(path: string): ManagerPlace {
  if (path === '/setup/start/phone') return 'companion'
  const p = path.split('/').filter(Boolean)
  if (p[0] === 'setup' && p[1] === 'device' && (p[2] === 'phone' || p[2] === 'board')) return p[2]
  return setupAt(path) === null && path !== RESTORE_ROUTE ? 'manager' : 'words'
}

/** Whether nothing but this wallet's own recovery words brings it back once its lock is lost: no
 * phone or board, no second device. The lock can't say whether the person has the words, as their
 * mark is sealed (lib/flat-owner.ts, wordsChecked). The flat wallet's (flatBuild: the test networks' build, the tester build, the local
 * one), the only wallet a build opens (main.tsx). Elsewhere, the play
 * page's older stand-ins, the manager key sets this browser up again; the play page's states of the
 * flat wallet turn this on (play/states-passkey.ts). */
export const NO_BACKUP = { on: flatBuild() }

/** Whether this route or build offers an independent recovery guardian (`screens/flat-chains.tsx`). */
export const hasGuardianOption = (path?: string): boolean => path === '/flat/chains' || !!import.meta.env.VITE_FLAT_SECOND_RPC

/** Whether a setup at `path` shows no recovery words: a paired phone's and the developer pages'. */
export const withoutWords = (path = '') => path === '/setup/start/phone' || path === '/flat' || path.startsWith('/flat/')

/** The way this browser's keys are locked, chosen at the setup. */
export type LockWay = 'passkey' | 'password'
const YOUR: Record<LockWay, string> = { passkey: 'your passkey', password: 'your password' }

/** How this browser is set up again once the passkey is lost. */
const AGAIN: Record<Exclude<ManagerPlace, 'companion'>, string> = {
  words: 'from your recovery words',
  phone: 'with your phone',
  board: 'with your board',
  manager: 'with your manager key',
}

/** The sentences of these screens, in one place. `name`: unlockName's. */
export const TEXTS = {
  // the setup's choice (LockChoice, 1B)
  choiceTitle: 'Choose a lock',
  choiceHead: 'Unlock with a passkey',
  choiceLead: 'Touch ID, Face ID, Windows Hello, or a phone’s fingerprint or face. No password is set.',
  choicePasskey: 'Use a passkey',
  choicePassword: 'Use a password instead',
  making: 'Setting up your passkey',
  oneLock: 'One lock only.',
  /** the trade-off in one line: without a password, a lost passkey means the setup again, or, where
   * the wallet has no backup, a new wallet (unless a recovery guardian is offered); a wallet with
   * its keys on the phone is set up again from the phone */
  lost: (a: ManagerPlace, guardian = false, noWords = false) =>
    NO_BACKUP.on && a !== 'phone'
      ? guardian
        ? 'If you lose it, this browser’s keys can’t be opened again. If you enrolled a recovery guardian, delete Winterlock’s keys here or open a fresh profile and reset with the guardian; otherwise start a new wallet.'
        : noWords
          ? 'If you lose it, this wallet can’t be opened again: the only way on is to delete it and start a new wallet.'
          : 'If you lose it, only your recovery words can restore this wallet.'
      : a === 'companion'
        ? 'If you lose it, pair your phone with this browser again.'
        : `If you lose it, set this browser up again ${AGAIN[a]}.`,
  cantLabel: 'If a passkey can’t be used',
  cant: 'Its own secret opens your keys directly. If a passkey can’t give one, Winterlock refuses it: save it somewhere else, or use a password.',
  // the lock, either way (screens/lock.tsx, Unlock, 2A6; the password's since Q320)
  brand: 'Winterlock',
  locked: 'Locked',
  welcome: 'Welcome back',
  unlockWord: 'Unlock',
  waitingWord: 'Waiting…',
  unlockLabel: (name: string | null) => `Unlock wallet with ${name ?? 'fingerprint or face'}`,
  asking: 'Waiting for your passkey',
  stuck: 'Can’t unlock?',
  /** what "Can't unlock?" opens with, for the way chosen: where the wallet has no backup
   * (NO_BACKUP), that it can't be opened again and the one way on (or recovery guardian where
   * offered); else how the manager key sets this browser up again */
  forgotLead: (way: LockWay, guardian = false) =>
    NO_BACKUP.on
      ? guardian
        ? `Without ${YOUR[way]}, this browser’s keys can’t be opened again. If you enrolled a recovery guardian, delete Winterlock’s keys here or open a fresh profile and reset with the guardian; otherwise the only way on is to start a new wallet.`
        : `Without ${YOUR[way]}, only its recovery words can restore this wallet. If you have them, delete it here, then choose “I have a wallet”. Without them, it can’t be opened again.`
      : `Without ${YOUR[way]}, nobody can open this browser’s keys. To go on, delete Winterlock’s keys here, then set this browser up again with your manager key: your recovery words, or the phone or board that holds it. Make sure you have it before you delete. Your Safes and their funds stay where they are.`,
  /** what "Can't unlock?" opens with when reading how this browser is locked failed */
  readForgotLead: (guardian = false, hasPassword = false) =>
    hasPassword
      ? NO_BACKUP.on
        ? guardian
          ? 'Winterlock couldn’t check for a passkey, but you can unlock with your password above. If you don’t have it, try again or delete Winterlock’s keys here; if you enrolled a recovery guardian, you can reset the identity in a fresh profile with the guardian.'
          : 'Winterlock couldn’t check for a passkey. Unlock with your password above, or try again. Delete this wallet here only if you have its recovery words: nothing else can restore it.'
        : 'Winterlock couldn’t check for a passkey, but you can unlock with your password above. If you don’t have it, try again or delete Winterlock’s keys here, then set this browser up again with your manager key: your recovery words, or the phone or board that holds it. Make sure you have it before you delete. Your Safes and their funds stay where they are.'
      : NO_BACKUP.on
        ? guardian
          ? 'Winterlock couldn’t read how this wallet is locked. Try again, or delete Winterlock’s keys here; if you enrolled a recovery guardian, you can reset the identity in a fresh profile with the guardian.'
          : 'Winterlock couldn’t read how this wallet is locked. Try again. Delete it here only if you have its recovery words: nothing else can restore it.'
        : 'Winterlock couldn’t read how this wallet is locked. Try again, or delete Winterlock’s keys here, then set this browser up again with your manager key: your recovery words, or the phone or board that holds it. Make sure you have it before you delete. Your Safes and their funds stay where they are.',
  /** a fold under the lead where the wallet has a manager key */
  forgotMore: 'What is lost, and why',
  forgotDetails: (way: LockWay) => [
    `Your recovery words give back your manager key. They don’t give back this browser’s own keys: those were made here at random and exist nowhere else. Without the ${way}, nobody can open them.`,
    `If you lose both ${YOUR[way]} and your manager key, nobody can give this browser a new key, you included.`,
  ],
}

/** What the lock shows for the way chosen: with a passkey, its button's name (`name`, what it was
 * made on); null with the password, which keeps the lock as it is. */
export function lockFace(os: Os, rec: PasskeyRecord | null): { name: string | null; label: string } | null {
  if (!rec) return null
  const name = unlockName(os, rec)
  return { name, label: TEXTS.unlockLabel(name) }
}

/** The way this browser's keys are locked, once read: `can`, what this browser can do with a
 * passkey (null while it reads); `rec`, the passkey where it is the lock, else null (the password);
 * `error`, set when reading the passkey failed; `hasPassword`, whether a password record exists
 * so a password vault can still unlock beside retry while a passkey-only vault never falls back
 * to a dead-end password form; `busy` and `retry` to try reading again. */
export function useLockWay(db: IDBDatabase): {
  can: Availability | null
  rec: PasskeyRecord | null
  error: string | null
  hasPassword: boolean
  busy: boolean
  retry: () => void
} {
  const [attempt, setAttempt] = useState(0)
  const [way, setWay] = useState<{ can: Availability | null; rec: PasskeyRecord | null; error: string | null; hasPassword: boolean; busy: boolean }>({
    can: null,
    rec: null,
    error: null,
    hasPassword: false,
    busy: true,
  })
  useEffect(() => {
    let gone = false
    setWay((w) => ({ ...w, busy: true }))
    const p = passkey()
    Promise.all([p.available(), p.registered(db)]).then(
      ([can, rec]) => gone || setWay({ can, rec, error: null, hasPassword: false, busy: false }),
      async (e) => {
        const error = short(e) || 'Couldn’t check how this wallet is locked.'
        const hasPassword = await vaultRecord(db).then(
          (r) => r?.kdf === 'PBKDF2-SHA-256',
          () => false,
        )
        if (!gone) setWay({ can: null, rec: null, error, hasPassword, busy: false })
      },
    )
    return () => {
      gone = true
    }
  }, [db, attempt])
  return { ...way, retry: () => setAttempt((n) => n + 1) }
}

/** The setup's first screen where this browser can keep a passkey (1B, design/components.css, 36,
 * .lock-choice; screens/lock.tsx, CreatePassword): the passkey first, "Use a passkey" the view's
 * primary, and "Use a password instead" under it. The passkey is made at once and the setup goes
 * on with no password; a closed prompt leaves the screen as it was. At the foot, one lock only and
 * how this browser is set up again once the passkey is lost, for the path the welcome chose, and
 * a fold on a passkey that can't be used. `path`: where the setup opens. */
export function LockChoice(props: { path: string; onPassword: () => void }) {
  const db = useWallet().env.db
  const act = useAction()
  const place = setupPlace(props.path)
  const guardian = hasGuardianOption(props.path)
  async function viaPasskey() {
    await act.run(async (step) => (step(TEXTS.making), await passkey().register(db)))
  }
  return (
    <Screen title={TEXTS.choiceTitle} back="/" testid="lock-choice">
      <div class="lock-choice">
        <svg class="lock-choice__glyph" aria-hidden="true" focusable="false">
          <use href={icon('lock-biometric')} />
        </svg>
        <div class="lock-choice__head">
          <h2 class="lock-choice__title">{TEXTS.choiceHead}</h2>
          <p class="t-muted">{TEXTS.choiceLead}</p>
        </div>
        <ErrorLine error={act.error} />
        <Progress step={act.step} started={act.started} />
        <div class="lock-choice__notes">
          <p class="t-muted t-small" data-testid="lock-choice-lost" data-place={place}>
            {TEXTS.oneLock} {TEXTS.lost(place, guardian, withoutWords(props.path))}
          </p>
          <details class="disclosure" data-testid="lock-choice-cant">
            <summary class="disclosure__summary">{TEXTS.cantLabel}</summary>
            <div class="disclosure__body">
              <p class="t-muted t-small">{TEXTS.cant}</p>
            </div>
          </details>
        </div>
      </div>
      <ScreenFoot testid="lock-choice-foot">
        <button type="button" class="btn btn--primary" data-testid="lock-choice-passkey" disabled={act.busy} onClick={viaPasskey}>
          <svg class="btn__icon" aria-hidden="true" focusable="false">
            <use href={icon('lock-biometric')} />
          </svg>
          {TEXTS.choicePasskey}
        </button>
        <button type="button" class="btn btn--secondary" data-testid="lock-choice-password" disabled={act.busy} onClick={props.onPassword}>
          {TEXTS.choicePassword}
        </button>
      </ScreenFoot>
    </Screen>
  )
}

// Unlocking with a passkey (lib/passkey.ts), a choice next to the password: its words for what the
// passkey was made on, the lock's passkey (screens/lock.tsx, Unlock), the setup's offer at its end,
// and Settings' Unlock group. Where no passkey is shown (the stub's "hidden"), none of them shows.

import { useEffect, useState } from 'preact/hooks'
import { useApp } from '../app'
import type { AdminDeviceRecord } from '../lib/db'
import { type Availability, type PasskeyRecord, passkey } from '../lib/passkey'
import { type Os, osOf } from '../lib/platform'
import { vaultView } from '../lib/vault'
import { ErrorLine, Panel, Progress, Screen, go, useAction } from '../ui'
import { type Intent, setupSteps } from './setup'

/** The platform's own names: its unlock with a passkey made on the device, and the device. */
const PLATFORMS: Record<Exclude<Os, 'other'>, { unlock: string; device: string }> = {
  mac: { unlock: 'Touch ID', device: 'this Mac' },
  windows: { unlock: 'Windows Hello', device: 'this PC' },
}

/** The name the offer gives the unlock: the platform's, where the browser says which it is. */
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

/** What stays the way back besides the password: the admin key, where this browser's record says
 * it is, or both keys on the offline phone. */
function adminPlace(dev: AdminDeviceRecord | null): string {
  if (dev?.txDevice === 'phone') return 'the keys on your phone'
  if (dev?.adminDevice === 'phone' || dev?.adminDevice === 'board') return `the admin key on your ${dev.adminDevice}`
  return 'your 12 words'
}

/** The sentences of these screens, in one place. `name`: unlockName's or offerName's. */
export const TEXTS = {
  // the lock (screens/lock.tsx, Unlock)
  unlock: (name: string | null) => `Unlock with ${name ?? 'your passkey'}`,
  /** the password field's label under the passkey's button */
  orPassword: 'or use your password',
  asking: 'Waiting for your passkey',
  // the offer at the setup's end (PasskeyOffer)
  offerTitle: (name: string | null) => `Unlock with ${name ?? 'a passkey'}?`,
  offerLine: 'Your password still works, and stays the way back if you lose the passkey.',
  offerSetUp: (name: string | null) => `Set up ${name ?? 'a passkey'}`,
  later: 'Not now',
  making: 'Setting up your passkey',
  // Settings (UnlockSettings): `place` from passkeyPlace
  panel: 'Unlock',
  state: (rec: PasskeyRecord | null, place: string | null) => (!rec ? 'Passkey: not set up' : place ? `Passkey: on ${place}` : 'Passkey: set up'),
  password: 'Your password',
  setUp: 'Set up a passkey',
  remove: 'Remove the passkey',
  removeOnly: 'Your password is then the only way to unlock. Make sure you know it.',
  removeStays: (rec: PasskeyRecord) => `The passkey itself stays ${rec.kind === 'security-key' ? 'on your security key' : 'in your password manager'}. You can delete it there.`,
  keep: 'Keep it',
  removing: 'Removing the passkey',
  whatLabel: 'What a passkey does',
  what: (companion: boolean) => (companion ? 'It unlocks Winterlock in this browser, so you don’t type your password.' : 'It unlocks your keys in this browser, so you don’t type your password.'),
  whatNot: (companion: boolean, admin: string) => (companion ? `It doesn’t sign, and it doesn’t replace your password or ${admin}.` : `It doesn’t sign or move them, and it doesn’t replace your password or ${admin}.`),
  unavailable: 'This device can’t keep your keys safe with a passkey.',
}

/** The passkey the lock can unlock with: its record, once read; null while it reads, and where
 * this browser has none or can't use one. */
export function useUnlockPasskey(db: IDBDatabase): PasskeyRecord | null {
  const [rec, setRec] = useState<PasskeyRecord | null>(null)
  useEffect(() => {
    let gone = false
    const p = passkey()
    p.available()
      .then(async (a) => (a === 'yes' ? p.registered(db) : null))
      .then((r) => gone || setRec(r), () => {})
    return () => {
      gone = true
    }
  }, [db])
  return rec
}

/** The setup's optional step at its end, once this browser is paired and before the screen its
 * choice leads to, where this browser can keep a passkey and has none (screens/setup.tsx,
 * PairDevice): unlock with one next time, or not now; on to `next` either way. The password has
 * just been set, so it isn't asked again. `intent`: the welcome's choice, for the step bar, which
 * counts this step wherever the offer shows (setupSteps). */
export function PasskeyOffer(props: { intent?: Intent; next: string }) {
  const app = useApp()
  const db = app.env.db
  const dev = app.adminDevice
  const act = useAction()
  const name = offerName(osOf())
  async function setUp() {
    if (await act.run(async (step) => (step(TEXTS.making), await passkey().register(db), true))) go(props.next)
  }
  const steps = dev ? setupSteps('passkey', { intent: props.intent, newWords: dev.adminDevice === 'browser' && !dev.wordsMovedIn, companion: dev.txDevice === 'phone' }) : null
  return (
    <Screen title={TEXTS.offerTitle(name)} testid="passkey-offer" steps={steps}>
      <p data-testid="passkey-offer-line">{TEXTS.offerLine}</p>
      <div class="actions">
        <ErrorLine error={act.error} />
        <Progress step={act.step} started={act.started} />
        <button type="button" class="btn btn--primary lock__unlock" data-testid="passkey-offer-set-up" disabled={act.busy} onClick={setUp}>
          {TEXTS.offerSetUp(name)}
        </button>
        <button type="button" class="btn btn--quiet" data-testid="passkey-offer-later" disabled={act.busy} onClick={() => go(props.next)}>
          {TEXTS.later}
        </button>
      </div>
    </Screen>
  )
}

/** Settings' Unlock group, under Password and lock: the passkey's state; without one, the password
 * and "Set up a passkey", as whoever uses an unlocked browser mustn't add a way in of their own;
 * with one, "Remove the passkey", which asks for no password and says first that the password is
 * then the only way in; what a passkey does in a fold. Where this browser can't keep the keys safe
 * with a passkey, one line and nothing to press. Nothing before a password is set, nor where no
 * passkey is shown. */
export function UnlockSettings() {
  const app = useApp()
  const db = app.env.db
  const [can, setCan] = useState<Availability | null>(null)
  const [rec, setRec] = useState<PasskeyRecord | null>(null)
  const [pw, setPw] = useState('')
  const [removing, setRemoving] = useState(false)
  const act = useAction()
  useEffect(() => {
    const p = passkey()
    p.available().then(
      async (a) => {
        if (a === 'yes') setRec(await p.registered(db))
        setCan(a)
      },
      () => setCan('hidden'),
    )
  }, [])
  if (vaultView(db).status === 'none' || can === null || can === 'hidden') return null
  const companion = app.adminDevice?.txDevice === 'phone'
  async function setUp(e: Event) {
    e.preventDefault()
    const r = await act.run(async (step) => (step(TEXTS.making), await passkey().register(db, pw)))
    if (r) {
      setPw('')
      setRec(r)
    }
  }
  async function remove() {
    if (await act.run(async (step) => (step(TEXTS.removing), await passkey().remove(db), true))) {
      setRemoving(false)
      setRec(null)
    }
  }
  return (
    <Panel title={TEXTS.panel} testid="unlock-panel">
      {can === 'no' ? (
        <p class="t-small" data-testid="passkey-unavailable">
          {TEXTS.unavailable}
        </p>
      ) : (
        <>
          <p data-testid="passkey-state" data-state={rec ? 'on' : 'none'} data-kind={rec?.kind ?? ''}>
            {TEXTS.state(rec, rec && passkeyPlace(osOf(), rec))}
          </p>
          {rec && removing && (
            <div class="note note--pending" data-testid="passkey-remove-warning">
              <p class="t-small">{TEXTS.removeOnly}</p>
              <p class="t-small">{TEXTS.removeStays(rec)}</p>
            </div>
          )}
          <ErrorLine error={act.error} />
          <Progress step={act.step} started={act.started} />
          {rec ? (
            <div class="actions row">
              {removing ? (
                <>
                  <button type="button" class="btn btn--danger" data-testid="passkey-remove-confirm" disabled={act.busy} onClick={remove}>
                    {TEXTS.remove}
                  </button>
                  <button type="button" class="btn btn--quiet" data-testid="passkey-remove-keep" disabled={act.busy} onClick={() => setRemoving(false)}>
                    {TEXTS.keep}
                  </button>
                </>
              ) : (
                <button type="button" class="btn btn--secondary" data-testid="passkey-remove" onClick={() => setRemoving(true)}>
                  {TEXTS.remove}
                </button>
              )}
            </div>
          ) : (
            <form class="actions" onSubmit={setUp}>
              <label>
                {TEXTS.password}
                <input class="input" type="password" data-testid="passkey-password" autocomplete="current-password" value={pw} onInput={(e) => setPw((e.target as HTMLInputElement).value)} />
              </label>
              <div class="actions row">
                <button type="submit" class="btn btn--secondary" data-testid="passkey-set-up" disabled={act.busy || !pw}>
                  {TEXTS.setUp}
                </button>
              </div>
            </form>
          )}
          <details class="disclosure" data-testid="passkey-what">
            <summary class="disclosure__summary">{TEXTS.whatLabel}</summary>
            <div class="disclosure__body">
              <p class="t-small">{TEXTS.what(companion)}</p>
              <p class="t-small">{TEXTS.whatNot(companion, adminPlace(app.adminDevice))}</p>
            </div>
          </details>
        </>
      )}
    </Panel>
  )
}

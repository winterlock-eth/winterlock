// The local wallet's vault gate. Never migrate, restore or substitute keys
// when opening a different signing profile.
import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { short } from '../lib/chain'
import {
  AUTO_LOCK_CHOICES,
  type LockedBy,
  MIN_LENGTH,
  type PasswordProblem,
  type VaultStatus,
  autoLockOf,
  changePassword,
  checkNewPassword,
  createVault,
  deleteEverything,
  dueToLock,
  lock,
  lockedBy,
  newPasswordProblem,
  setAutoLock,
  touch,
  unlock,
  vaultView,
  watchVault,
} from '../lib/vault'
import { ErrorLine, HeaderAlerts, HeaderExtra, HoldButton, Panel, Progress, Screen, Term, TurningMark, go, useAction } from '../ui'
import { passwordBack, passwordFirst } from './intro'
import { Feedback } from '../feedback'

const clock = (at: number) => new Date(at).toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })
const span = (m: number) => (m % 60 ? `${m} minutes` : m === 60 ? '1 hour' : `${m / 60} hours`)
/** The sentences of these screens, in one place. */
const TEXTS = {
  // the first password (CreatePassword)
  createLead: 'This password locks Winterlock in this browser. If you forget it, nobody can get it back.',
  createMore: 'What it protects, and if you forget it',
  createCopy:
    'Someone with a copy of this browser’s files can try as many passwords as they like to unlock your keys. The copy still shows your Safes, the sites you connected and what you signed. The password doesn’t stop malware on this computer, or anyone using this browser while Winterlock is unlocked.',
  problem: { short: `That password is too short: use at least ${MIN_LENGTH} characters.`, differ: 'The two passwords differ.' } satisfies Record<PasswordProblem, string>,
  /** Keep this hint inline so it cannot cover the submit button. */
  length: `At least ${MIN_LENGTH} characters;`,
  longer: 'longer is better',
  lockedNothing: 'Nothing signs while Winterlock is locked.',
  lockedBy: (by: LockedBy, minutes: number) =>
    by.reason === 'now'
      ? `You locked it at ${clock(by.at ?? Date.now())}.`
      : by.reason === 'idle'
        ? `It locked at ${clock(by.at ?? Date.now())}, ${minutes > 0 ? `after ${span(minutes)} without use` : 'after a time without use'}.`
        : 'It locked when the browser restarted or Winterlock was updated.',
  // Settings (LockSettings)
  settingsIntro: 'Choose when Winterlock locks by itself, lock it now, or change your password.',
  settingsRiskLabel: 'What the lock protects',
  settingsRisk: 'The keys Winterlock keeps in this browser are encrypted with your password. While it is unlocked, malware on this computer or anything that takes over this browser can use them.',
  autoLockLabel: 'Lock automatically',
  saved: 'Saved',
}

function useVault(db: IDBDatabase) {
  const [, setN] = useState(0)
  useEffect(() => watchVault(() => setN((n) => n + 1)), [])
  return vaultView(db)
}

/** No Safe switcher or request bars over these screens: they show nothing of the owner. */
const Bare = (props: { children: ComponentChildren }) => (
  <HeaderExtra.Provider value={null}>
    <HeaderAlerts.Provider value={null}>{props.children}</HeaderAlerts.Provider>
  </HeaderExtra.Provider>
)

/** Between the routes and their screens: the locked screen while locked; the password's screen
 * before a setup starts (after its intro, for the welcome's choices that have one), or while records
 * still hold keys in the clear and no password is set; the screens otherwise, once the app has read
 * this browser's record again. */
export function VaultGate(props: { path: string; children: ComponentChildren }) {
  const app = useWallet()
  const v = useVault(app.env.db)
  // the status the app's record was last read for: with its seeds once unlocked, without them once
  // locked; the screens wait for it
  const [shown, setShown] = useState<VaultStatus>(v.status)
  // one read after another, so that the last status's read is the one the app keeps
  const reads = useRef(Promise.resolve())
  const first = useRef(true)
  useEffect(() => {
    if (first.current) {
      first.current = false
      return
    }
    const status = v.status
    reads.current = reads.current.then(async () => {
      // the device worker keeps the device key between calls: it goes when the keys lock
      if (status !== 'unlocked') await app.env.core.call('forgetKeys').catch(() => {})
      setShown(status)
    })
  }, [v.status])

  if (v.status === 'locked')
    return (
      <Bare>
        <Unlock />
      </Bare>
    )
  if (v.plain)
    return <Screen title="Winterlock"><p role="alert">This profile contains unencrypted keys. Use a fresh browser profile.</p></Screen>
  if (v.status === 'none' && passwordFirst(props.path))
    return (
      <Bare>
        <CreatePassword path={props.path} />
      </Bare>
    )
  if (shown !== v.status)
    return (
      <Screen title="Winterlock">
        <p class="t-muted">Opening…</p>
      </Screen>
    )
  return (
    <>
      {v.status === 'unlocked' && <AutoLock />}
      {props.children}
    </>
  )
}

/** The auto-lock: the member's input counts, and the lock comes once the chosen time has passed
 * without it. */
function AutoLock() {
  const db = useWallet().env.db
  useEffect(() => {
    const input = () => touch(db)
    const check = () => {
      if (dueToLock(db)) lock(db, 'idle')
    }
    addEventListener('pointerdown', input, true)
    addEventListener('keydown', input, true)
    document.addEventListener('visibilitychange', check)
    const t = setInterval(check, 15_000)
    return () => {
      removeEventListener('pointerdown', input, true)
      removeEventListener('keydown', input, true)
      document.removeEventListener('visibilitychange', check)
      clearInterval(t)
    }
  }, [db])
  return null
}

export function CreatePassword(props: { path?: string }) {
  const db = useWallet().env.db
  const [a, setA] = useState('')
  const [b, setB] = useState('')
  const [problem, setProblem] = useState<PasswordProblem | null>(null)
  const act = useAction()
  // what is typed now, both fields read after the render (a password manager fills both at once)
  useEffect(() => {
    if (problem && newPasswordProblem(a, b) !== problem) setProblem(null)
  }, [a, b])
  const long = (s: string) => [...s].length >= MIN_LENGTH
  const hint = !(long(a) && long(b)) && problem !== 'short'
  async function submit(e: Event) {
    e.preventDefault()
    const p = newPasswordProblem(a, b)
    setProblem(p)
    if (p) return
    await act.run(async (step) => {
      checkNewPassword(a, b)
      step('Setting your password')
      await createVault(db, a)
    })
  }
  return (
    <Screen title="Choose a password" back={passwordBack(props.path)} testid="vault-create">
      <div class="spaced">
        <p data-testid="password-lead">{TEXTS.createLead}</p>
      </div>
      <form class="spaced" onSubmit={submit}>
        <label class="lock__field">
          Password
          <input class="input lock__input" type="password" data-testid="password-new" autocomplete="new-password" value={a} onInput={(e) => setA((e.target as HTMLInputElement).value)} />
        </label>
        <label class="lock__field">
          The same again
          <input class="input lock__input" type="password" data-testid="password-again" autocomplete="new-password" value={b} onInput={(e) => setB((e.target as HTMLInputElement).value)} />
        </label>
        {hint && (
          <p class="t-muted t-small" data-testid="password-hint">
            {TEXTS.length} {TEXTS.longer}.
          </p>
        )}
        {problem && (
          <p class="error" role="alert" data-testid="password-problem" data-problem={problem}>
            {TEXTS.problem[problem]}
          </p>
        )}
        <ErrorLine error={act.error} />
        <Progress step={act.step} started={act.started} />
        <button class="btn btn--primary lock__unlock" type="submit" data-testid="password-set" disabled={act.busy}>
          Set the password
        </button>
      </form>
      <details class="disclosure disclosure--link lock__forgot" data-testid="password-what">
        <summary class="disclosure__summary">
          <span class="disclosure__link">{TEXTS.createMore}</span>
        </summary>
        <div class="disclosure__body">
          <p class="t-small">{TEXTS.createCopy}</p>
          <p class="t-muted t-small">You unlock after the browser restarts, the extension updates or the wallet locks from inactivity.</p>
          <div class="spaced" data-testid="password-forget-note">
            <p>This local test wallet has no backup. Losing the password loses its keys.</p>
          </div>
        </div>
      </details>
    </Screen>
  )
}

/** The locked screen: why it locked, the requests that wait, the password, and a way out without
 * the password, over the turning # mark. */
export function Unlock() {
  const app = useWallet()
  const db = app.env.db
  const [pw, setPw] = useState('')
  const act = useAction()
  const by = lockedBy(db)
  async function submit(e: Event) {
    e.preventDefault()
    if (await act.run(async (step) => (step('Unlocking'), await unlock(db, pw), true))) setPw('')
  }
  async function startAgain() {
    await act.run(async () => {
      await deleteEverything(db)
      go('/')
    })
  }
  // the lock screen (design/components.css, "Lock"): no screen bar, the title in the body, the
  // turning mark rising from the panel's foot behind it; Feedback beside the fold in one row, as
  // there is no bar to hold it
  return (
    <main class="screen lock" data-testid="vault-unlock">
      <div class="lock__body">
        <h1 class="lock__title">Winterlock is locked</h1>
        <p class="lock__reason" data-testid="lock-reason" data-reason={by.reason}>
          <Term tip={TEXTS.lockedNothing}>{TEXTS.lockedBy(by, autoLockOf(db))}</Term>
        </p>
        <form class="lock__form" onSubmit={submit}>
          <label class="lock__field">
            Your password
            <input class="input lock__input" type="password" data-testid="password" autocomplete="current-password" autofocus value={pw} onInput={(e) => setPw((e.target as HTMLInputElement).value)} />
          </label>
          <ErrorLine error={act.error} />
          <Progress step={act.step} started={act.started} />
          <button class="btn btn--primary lock__unlock" type="submit" data-testid="unlock" disabled={act.busy || !pw}>
            Unlock
          </button>
        </form>
        <div class="lock__ways">
          <details class="disclosure disclosure--link lock__forgot" data-testid="forgot">
            <summary class="disclosure__summary">
              <span class="disclosure__link">Forgot your password?</span>
            </summary>
            <div class="disclosure__body">
              <p data-testid="forgot-local">This local test wallet has no backup. Deleting its keys permanently removes your access.</p>
              <HoldButton label="Hold to delete Winterlock’s keys and settings here" tone="danger" testid="forget-all" disabled={act.busy} onDone={startAgain} />
            </div>
          </details>
          <Feedback />
        </div>
      </div>
      <TurningMark class="lock__mark" />
    </main>
  )
}

const LOCK_LABELS: Record<number, string> = { 10: 'after 10 minutes without use', 60: 'after 1 hour without use', 480: 'after 8 hours without use', 0: 'only when the browser closes' }

/** Settings: the auto-lock, the lock now, and a new password. Nothing before a password is set. */
export function LockSettings() {
  const app = useWallet()
  const db = app.env.db
  const v = useVault(db)
  const [m, setM] = useState(autoLockOf(db))
  const [error, setError] = useState<string | null>(null)
  const [cur, setCur] = useState('')
  const [next, setNext] = useState('')
  const [again, setAgain] = useState('')
  const [changed, setChanged] = useState(false)
  const [saved, setSaved] = useState(false)
  const act = useAction()
  if (v.status === 'none') return null
  async function choose(n: number) {
    setSaved(false)
    try {
      await setAutoLock(db, n)
      setM(n)
      setError(null)
      setSaved(true)
    } catch (e) {
      setError(short(e))
    }
  }
  async function change(e: Event) {
    e.preventDefault()
    setChanged(false)
    if (
      await act.run(async (step) => {
        step('Changing your password')
        await changePassword(db, cur, next, again)
        return true
      })
    ) {
      setCur('')
      setNext('')
      setAgain('')
      setChanged(true)
    }
  }
  return (
    <Panel title="Password and lock" testid="lock-panel">
      <p class="t-small">
        {TEXTS.settingsIntro} <Term tip={TEXTS.settingsRisk}>{TEXTS.settingsRiskLabel}</Term>
      </p>
      <label>
        {TEXTS.autoLockLabel}
        <select class="input" data-testid="auto-lock" value={String(m)} onChange={(e) => choose(Number((e.target as HTMLSelectElement).value))}>
          {AUTO_LOCK_CHOICES.map((n) => (
            <option key={n} value={String(n)}>
              {LOCK_LABELS[n]}
            </option>
          ))}
        </select>
      </label>
      {saved && (
        <p class="okline t-small" role="status" data-testid="auto-lock-saved" data-value={String(m)}>
          {TEXTS.saved}
        </p>
      )}
      <ErrorLine error={error} />
      <div class="actions row">
        <button type="button" class="btn btn--secondary" data-testid="lock-now" onClick={() => lock(db)}>
          Lock now
        </button>
      </div>
      <details class="disclosure" data-testid="password-change">
        <summary class="disclosure__summary">Change your password</summary>
        <form class="disclosure__body" onSubmit={change}>
          <label>
            Your password
            <input class="input" type="password" data-testid="password-current" autocomplete="current-password" value={cur} onInput={(e) => setCur((e.target as HTMLInputElement).value)} />
          </label>
          <label>
            A new password
            <input class="input" type="password" data-testid="password-next" autocomplete="new-password" value={next} onInput={(e) => setNext((e.target as HTMLInputElement).value)} />
          </label>
          <label>
            The new one again
            <input class="input" type="password" data-testid="password-next-again" autocomplete="new-password" value={again} onInput={(e) => setAgain((e.target as HTMLInputElement).value)} />
          </label>
          <ErrorLine error={act.error} />
          <Progress step={act.step} started={act.started} />
          {changed && (
            <p class="t-small" data-testid="password-changed">
              Your password is changed.
            </p>
          )}
          <p class="t-muted t-small">
            A new password protects the same keys. Anyone with an old copy and the old password can still use those keys.
          </p>
          <div class="actions">
            <button type="submit" class="btn btn--secondary" data-testid="password-change-submit" disabled={act.busy}>
              Change it
            </button>
          </div>
        </form>
      </details>
    </Panel>
  )
}

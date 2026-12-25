// The local wallet's vault gate. Never migrate, restore or substitute keys
// when opening a different signing profile.
import type { ComponentChildren, RefObject } from 'preact'
import { useEffect, useId, useRef, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { short } from '../lib/chain'
import { type ToPassword, offersPasskey, passkey } from '../lib/passkey'
import { osOf } from '../lib/platform'
import {
  AUTO_LOCK_CHOICES,
  MIN_LENGTH,
  type PasswordProblem,
  type VaultStatus,
  WrongPassword,
  autoLockOf,
  changePassword,
  checkNewPassword,
  createVault,
  deleteEverything,
  dueToLock,
  lock,
  newPasswordProblem,
  setAutoLock,
  touch,
  unlock,
  vaultView,
  watchVault,
} from '../lib/vault'
import { ErrorLine, HeaderAlerts, HeaderExtra, HoldButton, Mark, Panel, Progress, Screen, ScreenFoot, SiteSlot, Term, TurningMark, go, icon, useAction } from '../ui'
import { passwordFirst } from './intro'
import { PHONE_SETUP } from './side-doors'
import { LockChoice, type LockWay, NO_BACKUP, TEXTS as PASSKEY, hasGuardianOption, withoutWords, lockFace, useLockWay } from './passkey'
import { Feedback } from '../feedback'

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
  // Settings (LockSettings)
  settingsIntro: 'Choose when Winterlock locks by itself, lock it now, or change your password.',
  settingsRiskLabel: 'What the lock protects',
  settingsRisk: 'The keys Winterlock keeps in this browser are encrypted with your lock. While it is unlocked, malware on this computer or anything that takes over this browser can use them.',
  settingsIntroPasskey: 'Choose when Winterlock locks by itself, lock it now, or use a password instead of your passkey.',
  autoLockLabel: 'Lock automatically',
  saved: 'Saved',
}

/** A password in the passkey's place (PasskeyToPassword), under Security, in Settings too. */
export const TO_PASSWORD = {
  title: 'Use a password instead',
  meta: 'Unlock with a password you choose.',
  lead: 'You’ll unlock with a password, and hold a button to confirm what you send. Your passkey no longer opens this wallet here.',
  first: 'First, confirm with your passkey. It stays your lock until the new password is set.',
  confirm: 'Confirm with your passkey',
  asking: 'Waiting for your passkey',
  copy: 'It protects the same keys. An old copy of this browser’s data still opens with your passkey.',
  setting: 'Setting your password',
  set: 'Set the password',
  done: 'Your password is your lock now.',
  /** the wallet can't delete it: only where it is saved can */
  stays: 'The passkey itself stays saved on your device or in your password manager until you delete it there.',
  home: 'Back to Home',
  lock: 'Lock now',
}

function useVault(db: IDBDatabase) {
  const [, setN] = useState(0)
  useEffect(() => watchVault(() => setN((n) => n + 1)), [])
  return vaultView(db)
}

/** No Safe switcher or request bars over these screens: they show nothing of the owner. */
const Bare = (props: { children: ComponentChildren }) => (
  <HeaderExtra.Provider value={null}>
    <HeaderAlerts.Provider value={null}>
      <SiteSlot.Provider value={null}>{props.children}</SiteSlot.Provider>
    </HeaderAlerts.Provider>
  </HeaderExtra.Provider>
)

/** Between the routes and their screens: the locked screen while locked; the password's screen
 * before a setup starts (after its intro, for the welcome's choices that have one), or while records
 * still hold keys in the clear and no password is set; the screens otherwise, once the app has read
 * this browser's record again. */
export function VaultGate(props: { path: string; waiting?: number; children: ComponentChildren }) {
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
        <Unlock path={props.path} waiting={props.waiting} />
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
      if (dueToLock(db)) lock(db)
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

/** A new password, typed twice, by the setup's rules: the fields with their hint and what is wrong,
 * and `ready`, which says it when the form is sent. */
function useNewPassword() {
  const [a, setA] = useState('')
  const [b, setB] = useState('')
  const [problem, setProblem] = useState<PasswordProblem | null>(null)
  // what is typed now, both fields read after the render (a password manager fills both at once)
  useEffect(() => {
    if (problem && newPasswordProblem(a, b) !== problem) setProblem(null)
  }, [a, b])
  const long = (s: string) => [...s].length >= MIN_LENGTH
  const hint = !(long(a) && long(b)) && problem !== 'short'
  const ready = () => {
    const p = newPasswordProblem(a, b)
    setProblem(p)
    return !p
  }
  const fields = (
    <>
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
    </>
  )
  return { a, b, fields, ready }
}

/** The first password, before a setup starts. Where this browser can keep a passkey, the setup asks
 * first how to lock it (screens/passkey.tsx, LockChoice); "Use a password instead" there leads here.
 * `path`: the setup's route, for the choice's line on a lost passkey. */
export function CreatePassword(props: { path?: string }) {
  const db = useWallet().env.db
  // the setup's choice of the lock first, where this browser can keep a passkey
  const [chosen, setChosen] = useState(false)
  const { a, b, fields, ready } = useNewPassword()
  const act = useAction()
  async function submit(e: Event) {
    e.preventDefault()
    if (!ready()) return
    await act.run(async (step) => {
      checkNewPassword(a, b)
      step('Setting your password')
      await createVault(db, a)
    })
  }
  if (!chosen && offersPasskey()) return <LockChoice path={props.path ?? ''} onPassword={() => setChosen(true)} />
  return (
    <Screen title="Choose a password" back="/" testid="vault-create">
      <div class="spaced">
        <p data-testid="password-lead">{TEXTS.createLead}</p>
      </div>
      <form class="spaced" id="password-new" onSubmit={submit}>
        {fields}
        <ErrorLine error={act.error} />
        <Progress step={act.step} started={act.started} />
      </form>
      <details class="disclosure disclosure--link lock__forgot" data-testid="password-what">
        <summary class="disclosure__summary">
          <span class="disclosure__link">{TEXTS.createMore}</span>
        </summary>
        <div class="disclosure__body">
          <p class="t-small">{TEXTS.createCopy}</p>
          <p class="t-muted t-small">You unlock after the browser restarts, the extension updates or the wallet locks from inactivity.</p>
          <div class="spaced" data-testid="password-forget-note">
            <p>
              {props.path === PHONE_SETUP ? PASSKEY.lost('phone')
                : NO_BACKUP.on && hasGuardianOption(props.path)
                ? 'This browser’s keys have no backup. Unless you enroll a recovery guardian, losing the password loses this wallet.'
                : withoutWords(props.path)
                  ? 'This browser wallet has no backup. Losing the password loses its keys.'
                  : 'If you forget it, only your recovery words can restore this wallet.'}
            </p>
          </div>
        </div>
      </details>
      <ScreenFoot testid="password-foot">
        <button class="btn btn--primary" type="submit" form="password-new" data-testid="password-set" disabled={act.busy}>
          Set the password
        </button>
      </ScreenFoot>
    </Screen>
  )
}

/** A password in the passkey's place (Q389), Security's screen (screens/security.tsx) and a fold of
 * the local build's Settings: the passkey first, then the new password twice, by the setup's rules.
 * The passkey stays the lock until the password is set (lib/vault.ts, changeToPassword). Leaving
 * forgets the passkey's answer. `foot`: the buttons as the screen's foot. */
export function PasskeyToPassword(props: { foot?: boolean }) {
  const db = useWallet().env.db
  const act = useAction()
  const { a, b, fields, ready } = useNewPassword()
  const [change, setChange] = useState<{ to: ToPassword } | null>(null)
  const [done, setDone] = useState(false)
  const prompt = useRef<AbortController | null>(null)
  useEffect(() => () => prompt.current?.abort(), [])
  async function confirm() {
    if (act.busy) return
    const p = (prompt.current = new AbortController())
    const to = await act.run(() => passkey().toPassword(db, p.signal))
    if (to && !p.signal.aborted) setChange({ to })
  }
  async function submit(e: Event) {
    e.preventDefault()
    if (!change || act.busy || !ready()) return
    if (await act.run(async (step) => (step(TO_PASSWORD.setting), await change.to(a, b), true))) {
      setChange(null)
      setDone(true)
    }
  }
  const buttons = (children: ComponentChildren) => (props.foot ? <ScreenFoot testid="security-foot">{children}</ScreenFoot> : <div class="actions">{children}</div>)
  if (done)
    return (
      <>
        <p class="okline" role="status" data-testid="to-password-done">
          {TO_PASSWORD.done}
        </p>
        <p data-testid="to-password-stays">{TO_PASSWORD.stays}</p>
        {buttons(
          <>
            <a class="btn btn--primary" href="#/" data-testid="to-password-home">
              {TO_PASSWORD.home}
            </a>
            <button type="button" class="btn btn--secondary" data-testid="to-password-lock" onClick={() => lock(db)}>
              {TO_PASSWORD.lock}
            </button>
          </>,
        )}
      </>
    )
  if (!change)
    return (
      <>
        <p>{TO_PASSWORD.lead}</p>
        <p>{TO_PASSWORD.first}</p>
        <ErrorLine error={act.error} />
        <p class="sr-only" role="status" aria-live="polite">
          {act.busy ? TO_PASSWORD.asking : ''}
        </p>
        {buttons(
          <button type="button" class="btn btn--primary" data-testid="to-password-confirm" aria-busy={act.busy} disabled={act.busy} onClick={confirm}>
            <svg class="btn__icon" aria-hidden="true" focusable="false">
              <use href={icon('lock-biometric')} />
            </svg>
            <span class="btn__labels">
              <span data-s="rest">{TO_PASSWORD.confirm}</span>
              <span data-s="busy">{PASSKEY.waitingWord}</span>
            </span>
          </button>,
        )}
      </>
    )
  return (
    <form class="spaced" data-testid="to-password-form" onSubmit={submit}>
      <p>{TEXTS.createLead}</p>
      {fields}
      <ErrorLine error={act.error} />
      <Progress step={act.step} started={act.started} />
      <p class="t-muted t-small">{TO_PASSWORD.copy}</p>
      {buttons(
        <button type="submit" class="btn btn--primary" data-testid="to-password-set" disabled={act.busy}>
          {TO_PASSWORD.set}
        </button>,
      )}
    </form>
  )
}

/** Focus on the lock's way to unlock, `ref`'s element, once it shows (`on`), so the person can type
 * or press Enter at once when the side panel or popup opens: on mount, and again when the document
 * becomes visible or the window takes focus, as a side panel often opens without the keyboard.
 * Only while nothing else has focus, so it never takes someone out of another field. */
function useReadyFocus(ref: RefObject<HTMLElement>, on = true) {
  useEffect(() => {
    if (!on) return
    const take = () => {
      const now = document.activeElement
      if (!now || now === document.body) ref.current?.focus()
    }
    const shown = () => {
      if (document.visibilityState === 'visible') take()
    }
    take()
    document.addEventListener('visibilitychange', shown)
    addEventListener('focus', take)
    return () => {
      document.removeEventListener('visibilitychange', shown)
      removeEventListener('focus', take)
    }
  }, [on])
}

/** The locked screen (2A6, Q320), for the way chosen at the setup: where a passkey is this
 * browser's lock (screens/passkey.tsx), its square; else the password's field and Unlock, in the
 * same band. */
export function Unlock(props: { path?: string; waiting?: number } = {}) {
  const app = useWallet()
  const db = app.env.db
  const [pw, setPw] = useState('')
  const act = useAction()
  // the held delete, apart from the unlock: its failure shows under its own button (LockScreen)
  const del = useAction()
  const busy = act.busy || del.busy
  const way = useLockWay(db)
  const face = lockFace(osOf(), way.rec)
  const wrong = useId()
  const field = useRef<HTMLInputElement>(null)
  const guardian = hasGuardianOption(props.path)
  const reading = way.can === null && !way.error && offersPasskey()
  useReadyFocus(field, !reading && !face && (!way.error || way.hasPassword))
  async function submit(e: Event) {
    e.preventDefault()
    del.setError(null)
    if (await act.run(async (step) => (step('Unlocking'), await unlock(db, pw), true))) setPw('')
  }
  async function startAgain() {
    act.setError(null)
    await del.run(async () => {
      await deleteEverything(db)
      go('/')
    })
  }
  const passwordForm = (
    <form class="lock__form" onSubmit={submit}>
      <label class="lock__field">
        Your password
        <input
          class="input lock__input"
          type="password"
          data-testid="password"
          autocomplete="current-password"
          ref={field}
          value={pw}
          aria-invalid={act.error ? 'true' : undefined}
          aria-describedby={act.error ? wrong : undefined}
          onInput={(e) => setPw((e.target as HTMLInputElement).value)}
        />
      </label>
      {act.error && (
        <p class="lock__error" id={wrong} role="alert" data-testid="error">
          {act.error}
        </p>
      )}
      <Progress step={act.step} started={act.started} />
      <button class="btn btn--primary lock__unlock" type="submit" data-testid="unlock" disabled={busy || !pw}>
        Unlock
      </button>
    </form>
  )
  if (way.error)
    return (
      <LockReadError
        error={way.error}
        retrying={way.busy}
        retry={() => {
          act.setError(null)
          del.setError(null)
          way.retry()
        }}
        busy={busy}
        guardian={guardian}
        waiting={props.waiting}
        hasPasswordError={act.error === new WrongPassword().message}
        deleteError={del.error}
        startAgain={startAgain}
        password={way.hasPassword ? passwordForm : undefined}
      />
    )
  // where a passkey may be the lock, nothing until the way is read, so the password's field never
  // shows first; the stub offers none, and the password's lock shows at once
  if (reading) return null
  if (face) return <PasskeyUnlock name={face.name} label={face.label} busy={busy} guardian={guardian} waiting={props.waiting} deleteError={del.error} startAgain={startAgain} />
  // the password's field and Unlock where the passkey's lock has its square; a wrong password under
  // the field, which is marked invalid
  return (
    <LockScreen way="password" busy={busy} guardian={guardian} waiting={props.waiting} deleteError={del.error} startAgain={startAgain}>
      {passwordForm}
    </LockScreen>
  )
}

/** Shown when reading how this browser is locked fails, so a passkey-only vault never falls back
 * to a dead-end password form. Offers retry and "Can't unlock?", and keeps the password form
 * beside retry where a password record exists. */
function LockReadError(props: {
  error: string
  retrying: boolean
  retry: () => void
  busy: boolean
  guardian?: boolean
  waiting?: number
  hasPasswordError?: boolean
  deleteError: string | null
  startAgain: () => void
  password?: ComponentChildren
}) {
  const busy = props.busy || props.retrying
  return (
    <LockScreen way="unknown" busy={props.busy} guardian={props.guardian} hasPassword={!!props.password} waiting={props.waiting} deleteError={props.deleteError} startAgain={props.startAgain}>
      <p class="lock__error" role={props.hasPasswordError || props.deleteError ? undefined : 'alert'} data-testid="lock-read-error">
        {props.error}
      </p>
      <button type="button" class={`btn ${props.password ? 'btn--secondary' : 'btn--primary'} lock__unlock`} data-testid="lock-retry" disabled={busy} onClick={props.retry}>
        {props.retrying ? 'Checking…' : 'Try again'}
      </button>
      {props.password}
    </LockScreen>
  )
}

/** The passkey's square (2A6): the 72 px amber square, "Unlock" under it, "Waiting…" while the
 * browser's prompt is open, named for what the passkey was made on, never started by itself (a
 * closed prompt is no error); a failure under it. `busy`: the shared delete action. */
function PasskeyUnlock(props: { name: string | null; label: string; busy: boolean; guardian?: boolean; waiting?: number; deleteError: string | null; startAgain: () => void }) {
  const db = useWallet().env.db
  const act = useAction()
  const square = useRef<HTMLButtonElement>(null)
  useReadyFocus(square)
  const busy = act.busy || props.busy
  async function viaPasskey() {
    if (busy) return
    await act.run(async () => await passkey().unlock(db))
  }
  return (
    <LockScreen way="passkey" busy={busy} guardian={props.guardian} waiting={props.waiting} deleteError={props.deleteError} startAgain={props.startAgain}>
      <button
        type="button"
        class="lock__passkey"
        ref={square}
        data-testid="unlock-passkey"
        data-name={props.name ?? 'passkey'}
        aria-label={props.label}
        aria-busy={act.busy ? 'true' : undefined}
        aria-disabled={busy ? 'true' : undefined}
        onClick={viaPasskey}
      >
        <span class="btn btn--primary lock__disc" aria-hidden="true">
          <svg class="lock__disc-icon" focusable="false">
            <use href={icon('lock-biometric')} />
          </svg>
        </span>
        <span class="lock__passkey-word" data-testid="unlock-passkey-word">
          {act.busy ? PASSKEY.waitingWord : PASSKEY.unlockWord}
        </span>
      </button>
      <p class="sr-only" role="status" aria-live="polite">
        {act.busy ? PASSKEY.asking : ''}
      </p>
      {act.error && (
        <p class="lock__error" role="alert" data-testid="error">
          {act.error}
        </p>
      )}
    </LockScreen>
  )
}

/** Lock (2A6; design/components.css, 36), either way: an owner-free top strip, the # mark and
 * "Winterlock", "Locked"; a tinted band with "Welcome back" and `children`, the way to unlock;
 * optional `waiting` requests under the band when the host runs a locked-state queue; "Can't
 * unlock?" beside Feedback, its fold under the row, so neither moves: what is true of this wallet
 * without its `way` (NO_BACKUP) and the delete, held; the turning mark in the room the body leaves.
 * `busy`: an action under way, which the delete waits for; `deleteError`: why the delete failed,
 * said under its button. */
function LockScreen(props: {
  way: LockWay | 'unknown'
  busy: boolean
  guardian?: boolean
  hasPassword?: boolean
  waiting?: number
  deleteError: string | null
  startAgain: () => void
  children: ComponentChildren
}) {
  const waiting = props.waiting ?? 0
  const [open, setOpen] = useState(false)
  const fold = useId()
  return (
    <main class="screen lock" data-testid="vault-unlock" data-lock={props.way}>
      <div class="lock__top">
        <span class="lock__brand">
          <Mark />
          {PASSKEY.brand}
        </span>
        <span class="lock__status">{PASSKEY.locked}</span>
      </div>
      <div class="lock__body">
        <div class="stratum--bleed lock__band">
          <h1 class="lock__welcome">{PASSKEY.welcome}</h1>
          {props.children}
        </div>
        {waiting > 0 && (
          <div class="note note--pending" data-testid="unlock-waiting">
            <p class="t-small">{waiting === 1 ? 'A site is waiting for you. Unlock to see its request.' : `${waiting} requests are waiting for you. Unlock to see them.`}</p>
          </div>
        )}
        <div class="lock__ways">
          <button type="button" class="disclosure__button" data-testid="forgot" aria-expanded={open ? 'true' : 'false'} aria-controls={fold} onClick={() => setOpen(!open)}>
            <span class="disclosure__link">{PASSKEY.stuck}</span>
          </button>
          <Feedback />
        </div>
        <div class="lock__fold" id={fold} hidden={!open} data-testid="forgot-fold">
          <p class="t-small" data-testid="forgot-lead">
            {props.way === 'unknown' ? PASSKEY.readForgotLead(props.guardian, props.hasPassword) : PASSKEY.forgotLead(props.way, props.guardian)}
          </p>
          {!NO_BACKUP.on && props.way !== 'unknown' && (
            <details class="disclosure" data-testid="forgot-details">
              <summary class="disclosure__summary">{PASSKEY.forgotMore}</summary>
              <div class="disclosure__body">
                {PASSKEY.forgotDetails(props.way).map((t) => (
                  <p key={t} class="t-small">
                    {t}
                  </p>
                ))}
              </div>
            </details>
          )}
          <HoldButton label="Hold to delete Winterlock’s keys and settings here" tone="danger" testid="forget-all" disabled={props.busy} onDone={props.startAgain} />
          {props.deleteError && (
            <p class="lock__error" role="alert" data-testid="delete-error">
              {props.deleteError}
            </p>
          )}
        </div>
      </div>
      <div class="lock__room">
        <TurningMark class="lock__mark" />
      </div>
    </main>
  )
}

const LOCK_LABELS: Record<number, string> = { 10: 'after 10 minutes without use', 60: 'after 1 hour without use', 480: 'after 8 hours without use', 0: 'only when the browser closes' }

/** Settings: the auto-lock, the lock now, and a new password, in the passkey's place where one is
 * the lock. Nothing before there is a lock. */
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
  // the fold that puts a password in the passkey's place stays once it has, for what it says then
  const [hadPasskey] = useState(v.passkey)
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
        {v.passkey ? TEXTS.settingsIntroPasskey : TEXTS.settingsIntro} <Term tip={TEXTS.settingsRisk}>{TEXTS.settingsRiskLabel}</Term>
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
      {hadPasskey && <details class="disclosure" data-testid="to-password">
        <summary class="disclosure__summary">{TO_PASSWORD.title}</summary>
        <div class="disclosure__body">
          <PasskeyToPassword />
        </div>
      </details>}
      {!v.passkey && <details class="disclosure" data-testid="password-change">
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
      </details>}
    </Panel>
  )
}

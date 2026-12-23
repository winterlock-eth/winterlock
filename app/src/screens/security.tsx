// Security, from the screen bar's menu (design/components.css, 54): the list in four groups, This
// browser, Recovery words, Devices and Recovery, then each change's screens to its end. The wallet
// opens the list with This browser alone (Lock now, Lock automatically, Change your password or, for a
// passkey, Use a password instead),
// which act on this browser's vault (lib/vault.ts); the play page's Settings shows the same rows
// (LockPanel), their screens going back to Settings. The play page's catalog (play/catalog.tsx,
// /security/…) shows every group and every change with sample data, one-time keys too: there,
// nothing is signed or sent, and the stand-in device, guardian and networks answer by themselves.

import type { ComponentChildren, JSX } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { namesOf, shownName } from '../lib/account-networks'
import { short } from '../lib/chain'
import { offersPasskey, passkey } from '../lib/passkey'
import { AUTO_LOCK_CHOICES, autoLockOf, changePassword, lock, setAutoLock, vaultView } from '../lib/vault'
import { Chevron, ErrorLine, Glyph, HoldButton, NetworkMark, Panel, Progress, Qr, Screen, ScreenFoot, type StepSpec, Term, go, icon, useAction } from '../ui'
import { PasskeyToPassword, TO_PASSWORD } from './lock'
import { TEXTS as PASSKEY_TEXTS } from './passkey'
import { useWallet } from '../wallet-context'
import { keyTerms } from './key-terms'
import { type Backup, GuardedWords, OWN_TEXTS, WORDS_ROUTE, type WordsSource } from './own-words'
import { Lead, SAMPLE_WORDS, WordCheckScreen, WordGrid, type WordCount } from './recovery-words'

/** One-time keys left for payments, a network's by its chain id; null where none are set up. */
type KeysLeft = Record<number, number> | null

/** The play page's sample wallets: `a`, 12 words, no guardian and no one-time keys, the list at
 * /security; `b`, 24 words, Anna as guardian and one-time keys running low on Ethereum, at
 * /security/24. */
export const SAMPLES = {
  a: { words: 12 as WordCount, guardian: null as string | null, onetime: null as KeysLeft, base: '/security' },
  b: { words: 24 as WordCount, guardian: 'Anna' as string | null, onetime: { 1: 1, 42161: 2, 8453: 2 } as KeysLeft, base: '/security/24' },
}
export type Sample = (typeof SAMPLES)[keyof typeof SAMPLES]

/** The sample wallet's networks, and the devices besides this browser. */
const NETS = [1, 42161, 8453]
const OTHERS = [
  { id: 'phone', name: 'Pixel 8', kind: 'Phone', nets: [1, 42161], added: '14 Dec 2026' },
  { id: 'laptop', name: 'Old laptop', kind: 'Firefox', nets: [1], added: '2 Dec 2026' },
]
const NEW_DEVICE = { name: 'MacBook Air', kind: 'Chrome', key: '0x7c1e4b…8a9a40', code: '41726390' }
const GUARDIAN_KEY = '0x3fa94c0b7e21d58a6c0f19b2e4d7a3c58e1f6b09a2d4c7e30b5f8a1d6c9e2b47'

/** Stand-in fees a network, in millionths of an ETH and in cents: Ethereum's dearer. */
const FEES: Record<number, { micro: number; cents: number }> = { 1: { micro: 420, cents: 135 }, 42161: { micro: 12, cents: 4 }, 8453: { micro: 9, cents: 3 } }
const eth = (micro: number) => `${(micro / 1e6).toFixed(6).replace(/0+$/, '')} ETH`
const usd = (cents: number) => `$${(cents / 100).toFixed(2)}`
/** The fee in all over `nets`. */
export const feeTotal = (nets: number[]) => nets.reduce((t, c) => ({ micro: t.micro + FEES[c].micro, cents: t.cents + FEES[c].cents }), { micro: 0, cents: 0 })

/** How many payments a network's one-time keys cover, from the payment at hand on: two today. */
export const ONETIME_PAYMENTS = 2
/** At or under this many left, one-time keys are running low on a network. */
const ONETIME_LOW = 1
const payments = (n: number) => `${n} payment${n === 1 ? '' : 's'}`
/** The networks one-time keys are set up on, in the wallet's order. */
const keyNets = (left: Record<number, number>) => NETS.filter((c) => c in left)

/** How long the play page's stand-ins take to answer: the new device, the guardian, the networks. */
export const STAND_IN_MS = 5000

const span = (m: number) => (m === 0 ? 'Only when the browser closes' : `After ${m % 60 ? `${m} minutes` : m === 60 ? '1 hour' : `${m / 60} hours`} without use`)

/** Every sentence of these screens, in one place. */
export const SECURITY_TEXTS = {
  title: 'Security',
  heads: { browser: 'This browser', words: 'Recovery words', devices: 'Devices', recovery: 'Recovery' },
  lockPanel: 'Password and lock',
  lock: 'Lock now',
  lockMeta: 'Nothing signs until you unlock it.',
  autoLock: 'Lock automatically',
  autoLockLead: 'Winterlock locks by itself after a time without use. Nothing signs while it’s locked.',
  autoLockMeta: span,
  saved: 'Saved',
  /** the panel and the rows with a passkey as the lock */
  lockPanelPasskey: 'Lock',
  passkey: 'Use a passkey instead',
  passkeyMeta: 'Touch ID, Face ID, Windows Hello or your phone.',
  passkeyLead: 'Unlock Winterlock and confirm what you send with your passkey. It takes the place of your password.',
  passkeyGo: 'Use a passkey',
  passkeyMaking: 'Setting up your passkey',
  passkeyDone: 'Your passkey is your lock now.',
  passkeyHome: 'Back to Home',
  password: 'Change your password',
  passwordMeta: 'It encrypts the keys kept in this browser.',
  passwordFields: { current: 'Your password', next: 'A new password', again: 'The new one again', submit: 'Change it' },
  passwordChanged: 'Your password is changed.',
  passwordNote: 'A new password protects the same keys. Anyone with an old copy and the old password can still use those keys.',
  check: 'Check my words',
  checkMeta: (n: WordCount) => `Type your ${n} words to check they still manage your wallet.`,
  checkLead: (n: WordCount) => `Type your ${n} words in order. Winterlock makes your manager key from them and compares it with your wallet’s on each network. Nothing is sent.`,
  checkGo: 'Check them',
  match: 'Your words match',
  matchLead: (nets: number[]) => `They make your wallet’s manager key on ${namesOf(nets)}. Keep them where only you can reach them.`,
  differ: 'Your words don’t match',
  differLead: 'They don’t make your wallet’s manager key. Check their order and spelling, then try again.',
  again: 'Try again',
  switch24: 'Switch to 24 words',
  switch24Meta: 'Only 24 words are ready for a stronger key type.',
  words24Meta: 'Your wallet uses 24 words.',
  key: 'This browser’s payment key',
  keyMeta: (nets: number[]) => `It pays for your wallet on ${namesOf(nets)}.`,
  move: 'Move payments to another device',
  moveMeta: 'Another device pays; this browser stops.',
  add: 'Add a device',
  addMeta: 'Another browser or your phone pays too.',
  remove: 'Remove a device',
  removeMeta: (names: string[]) => `${names.join(' and ')} ${names.length > 1 ? 'pay' : 'pays'} now.`,
  onetime: 'One-time keys',
  /** the entry's status: off, how many payments are left, or running low where a network is */
  onetimeMeta: (left: KeysLeft) => {
    if (!left) return 'Off. Sign each payment with a key used only once.'
    const nets = keyNets(left)
    const low = nets.filter((c) => left[c] <= ONETIME_LOW)
    if (low.length) return `Running low: ${payments(left[low[0]])} left on ${namesOf(low)}.`
    const n = new Set(nets.map((c) => left[c]))
    return n.size === 1 ? `${payments(left[nets[0]])} left on each network.` : `Payments left: ${nets.map((c) => `${left[c]} on ${shownName(c)}`).join(', ')}.`
  },
  onetimeLead: `A one-time key signs a single payment, then never again. With them, this browser signs your next ${ONETIME_PAYMENTS} payments on each network, in place of its payment key.`,
  onetimeAdds: 'What they add: a wider safety margin than the payment key, and keys that can approve only those payments, never a message.',
  onetimeKeep: 'Keep them in this browser only. Never copy its data or restore it from a backup: a key that signs twice is weakened.',
  onetimeGo: 'Set up one-time keys',
  onetimeStatusLead: 'This browser signs your next payments with one-time keys, each used once. Payments left on each network:',
  /** at a network's row's end, short so the network's name keeps its line at 320 px */
  onetimeLeft: (n: number) => `${n} left`,
  onetimeLow: (nets: number[]) => `Running low on ${namesOf(nets)}. After the last one, payments there use this browser’s payment key, as before.`,
  guardian: 'Guardian',
  guardianNone: 'None. Someone you trust, who can reset your wallet if you lose your words.',
  guardianSet: (name: string) => `${name} can reset your wallet if you lose your words.`,
  reset: 'Reset with your guardian',
  resetMeta: 'If you lose your words: new words take over and every other key goes.',
  resetNone: 'Possible once you have a guardian.',
  // the words typed in
  count: (typed: number, n: WordCount) => `${typed} of ${n} words`,
  yourWords: (n: WordCount) => `Your ${n} words`,
  approve: (n: WordCount, what: string) => `Type your ${n} words in order, to approve ${what}.`,
  // a change's review, progress and end
  review: 'Review',
  feeLabel: 'Network fee',
  feePaid: 'Paid from your wallet to the relayer',
  feeRelayer: 'Paid by the relayer: nothing leaves your wallet',
  signed: 'Signed with',
  signedNote: 'With a deadline, and sent at once',
  oneEach: 'One transaction per network, each sent at once.',
  sent: 'Sent',
  done: 'Done',
  backTo: 'Back to Security',
  next: 'Next',
  start: 'Start',
  // the new device's answer: the code both devices show, to compare
  deviceLead: 'It answered. Check that it shows the same code.',
  codeLabel: 'The code on both devices',
  codeSame: 'It shows the same code',
}

/** A code to compare in blocks of four (54, .pair-code). */
export const codeBlocks = (code: string) => code.match(/.{1,4}/g) ?? []

/** Words as typed: lower case, one space between two, none at the ends. */
export const typedWords = (s: string) => s.trim().toLowerCase().split(/\s+/).filter(Boolean)

export interface SecurityRow {
  id: string
  title: string
  meta: string
  href?: string
  run?: () => void
}
export interface SecurityGroup {
  id: keyof typeof SECURITY_TEXTS.heads
  rows: SecurityRow[]
}

/** This browser's rows: Lock now, Lock automatically and, with a password as the lock, Change your
 * password and, where this browser can keep one, Use a passkey instead; with a passkey as the lock,
 * Use a password instead (Q389); their screens under `from`, /security or /settings, so each goes
 * back where it was opened. */
export function browserRows(p: { autoLock: number; lock: () => void; from?: string; passkey?: boolean }): SecurityRow[] {
  const T = SECURITY_TEXTS
  const from = p.from ?? '/security'
  return [
    { id: 'lock', title: T.lock, meta: T.lockMeta, run: p.lock },
    { id: 'auto-lock', title: T.autoLock, meta: T.autoLockMeta(p.autoLock), href: `${from}/lock` },
    p.passkey
      ? { id: 'use-password', title: TO_PASSWORD.title, meta: TO_PASSWORD.meta, href: `${from}/use-password` }
      : { id: 'password', title: T.password, meta: T.passwordMeta, href: `${from}/password` },
    ...(!p.passkey && offersPasskey() ? [{ id: 'passkey', title: T.passkey, meta: T.passkeyMeta, href: `${from}/passkey` }] : []),
  ]
}

/** The Security list's groups and rows, in order. `live`: the wallet's, This browser and, for a made
 * wallet (`backup`), its recovery words, as only they act here; else the catalog's for `sample`, every group. `autoLock`: the minutes chosen. */
export function securityGroups(p: { live: boolean; autoLock: number; sample: Sample; lock: () => void; passkey?: boolean; backup?: Backup | null }): SecurityGroup[] {
  const T = SECURITY_TEXTS
  const browser: SecurityGroup = { id: 'browser', rows: browserRows(p) }
  if (p.live)
    return p.backup
      ? [browser, { id: 'words', rows: [{ id: 'show', title: OWN_TEXTS.show, meta: (p.backup.checked ? OWN_TEXTS.rowMeta : OWN_TEXTS.rowUnchecked)(p.backup.words), href: WORDS_ROUTE }] }]
      : [browser]
  const s = p.sample
  const g = s.guardian
  return [
    browser,
    {
      id: 'words',
      rows: [
        { id: 'check', title: T.check, meta: T.checkMeta(s.words), href: `${s.base}/check-words` },
        ...(s.words === 12 ? [{ id: 'switch24', title: T.switch24, meta: T.switch24Meta, href: '/security/words24' }] : []),
      ],
    },
    {
      id: 'devices',
      rows: [
        { id: 'key', title: T.key, meta: T.keyMeta(NETS), href: `${s.base}/key` },
        // optional: the explainer and the setup where there are none, else what's left
        { id: 'onetime', title: T.onetime, meta: T.onetimeMeta(s.onetime), href: s.onetime ? `${s.base}/onetime/left` : `${s.base}/onetime` },
        { id: 'move', title: T.move, meta: T.moveMeta, href: `${s.base}/move` },
        { id: 'add', title: T.add, meta: T.addMeta, href: `${s.base}/add` },
        { id: 'remove', title: T.remove, meta: T.removeMeta(OTHERS.map((d) => d.name)), href: `${s.base}/remove` },
      ],
    },
    {
      id: 'recovery',
      rows: [
        { id: 'guardian', title: T.guardian, meta: g ? T.guardianSet(g) : T.guardianNone, href: g ? `${s.base}/unguard` : `${s.base}/guardian` },
        { id: 'reset', title: T.reset, meta: g ? T.resetMeta : T.resetNone, href: g ? `${s.base}/reset` : undefined },
      ],
    },
  ]
}

/** One row of the list: a link that opens, a button that acts at once, or a row that does neither. */
function Row(props: { row: SecurityRow }) {
  const r = props.row
  const main = (
    <span class="list-row__main">
      <span class="list-row__title">{r.title}</span>
      <span class="list-row__meta">{r.meta}</span>
    </span>
  )
  return (
    <li>
      {r.href ? (
        <a class="list-row list-row--link" href={`#${r.href}`} data-testid="security-row" data-row={r.id}>
          {main}
          <Chevron />
        </a>
      ) : r.run ? (
        <button type="button" class="list-row list-row--link" data-testid="security-row" data-row={r.id} onClick={r.run}>
          {main}
        </button>
      ) : (
        <div class="list-row" data-testid="security-row" data-row={r.id}>
          {main}
        </div>
      )}
    </li>
  )
}

/** Settings' Password and lock (Q210): This browser's rows, as in Security, their screens going
 * back to Settings; nothing before there is a password. */
export function LockPanel() {
  const db = useWallet().env.db
  if (vaultView(db).status === 'none') return null
  const withPasskey = vaultView(db).passkey
  return (
    <Panel title={withPasskey ? SECURITY_TEXTS.lockPanelPasskey : SECURITY_TEXTS.lockPanel} testid="lock-panel">
      <ul class="list">
        {browserRows({ autoLock: autoLockOf(db), lock: () => lock(db), from: '/settings', passkey: withPasskey }).map((r) => (
          <Row key={r.id} row={r} />
        ))}
      </ul>
    </Panel>
  )
}

/** The Security list. */
function SecurityList(props: { live: boolean; sample: Sample; backup?: Backup | null }) {
  const db = useWallet().env.db
  const groups = securityGroups({ live: props.live, autoLock: autoLockOf(db), sample: props.sample, lock: () => lock(db), passkey: vaultView(db).passkey, backup: props.backup })
  return (
    <Screen title={SECURITY_TEXTS.title} back="/" testid="security" data={{ words: props.live ? '' : String(props.sample.words) }}>
      {vaultView(db).status !== 'none' && (
        <section class="security" aria-label={SECURITY_TEXTS.title}>
          {groups.map((g) => (
            <div key={g.id} class="security__group" data-testid="security-group" data-group={g.id}>
              <h2 class="security__head">{SECURITY_TEXTS.heads[g.id]}</h2>
              <ul class="list">
                {g.rows.map((r) => (
                  <Row key={r.id} row={r} />
                ))}
              </ul>
            </div>
          ))}
        </section>
      )}
    </Screen>
  )
}

/** Lock automatically: the four choices, saved at once; `back`, Security or Settings. */
function AutoLockScreen(props: { back: string }) {
  const db = useWallet().env.db
  const [m, setM] = useState(autoLockOf(db))
  const [saved, setSaved] = useState(false)
  const [error, setError] = useState<string | null>(null)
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
  return (
    <Screen title={SECURITY_TEXTS.autoLock} back={props.back} testid="security-auto-lock">
      <p>{SECURITY_TEXTS.autoLockLead}</p>
      <label class="field">
        <span class="field__label">{SECURITY_TEXTS.autoLock}</span>
        <select class="input" data-testid="auto-lock" value={String(m)} onChange={(e) => choose(Number((e.target as HTMLSelectElement).value))}>
          {AUTO_LOCK_CHOICES.map((n) => (
            <option key={n} value={String(n)}>
              {span(n)}
            </option>
          ))}
        </select>
      </label>
      {saved && (
        <p class="okline t-small" role="status" data-testid="auto-lock-saved" data-value={String(m)}>
          {SECURITY_TEXTS.saved}
        </p>
      )}
      <ErrorLine error={error} />
    </Screen>
  )
}

/** Change your password: the one in use, the new one twice; `back`, Security or Settings. */
function PasswordScreen(props: { back: string }) {
  const db = useWallet().env.db
  const [cur, setCur] = useState('')
  const [next, setNext] = useState('')
  const [again, setAgain] = useState('')
  const [changed, setChanged] = useState(false)
  const act = useAction()
  const F = SECURITY_TEXTS.passwordFields
  async function change(e: Event) {
    e.preventDefault()
    setChanged(false)
    if (await act.run(async (step) => (step('Changing your password'), await changePassword(db, cur, next, again), true))) {
      setCur('')
      setNext('')
      setAgain('')
      setChanged(true)
    }
  }
  const field = (label: string, value: string, set: (v: string) => void, testid: string, auto: string) => (
    <label class="field">
      <span class="field__label">{label}</span>
      <input class="input" type="password" data-testid={testid} autocomplete={auto} value={value} onInput={(e) => set((e.target as HTMLInputElement).value)} />
    </label>
  )
  return (
    <Screen title={SECURITY_TEXTS.password} back={props.back} testid="security-password">
      <form class="spaced" onSubmit={change}>
        {field(F.current, cur, setCur, 'password-current', 'current-password')}
        {field(F.next, next, setNext, 'password-next', 'new-password')}
        {field(F.again, again, setAgain, 'password-next-again', 'new-password')}
        <ErrorLine error={act.error} />
        <Progress step={act.step} started={act.started} />
        {changed && (
          <p class="okline" role="status" data-testid="password-changed">
            {SECURITY_TEXTS.passwordChanged}
          </p>
        )}
        <p class="t-muted t-small">{SECURITY_TEXTS.passwordNote}</p>
        <ScreenFoot testid="security-foot">
          <button type="submit" class="btn btn--primary" data-testid="password-change-submit" disabled={act.busy || !cur || !next || !again}>
            {F.submit}
          </button>
        </ScreenFoot>
      </form>
    </Screen>
  )
}

/** Use a passkey instead: the password in use, then the browser's prompt; `back`, Security or
 * Settings. */
function PasskeyScreen(props: { back: string }) {
  const db = useWallet().env.db
  const [cur, setCur] = useState('')
  const act = useAction()
  const T = SECURITY_TEXTS
  const done = vaultView(db).passkey
  async function change(e: Event) {
    e.preventDefault()
    if (await act.run(async (step) => (step(T.passkeyMaking), !!(await passkey().register(db, cur))))) setCur('')
  }
  return (
    <Screen title={T.passkey} back={props.back} testid="security-passkey">
      {done ? (
        <>
          <p class="okline" role="status" data-testid="passkey-set">
            {T.passkeyDone}
          </p>
          <ScreenFoot testid="security-foot">
            <a class="btn btn--primary" href="#/" data-testid="passkey-home">
              {T.passkeyHome}
            </a>
            <button type="button" class="btn btn--secondary" data-testid="passkey-lock" onClick={() => lock(db)}>
              {T.lock}
            </button>
          </ScreenFoot>
        </>
      ) : (
        <form class="spaced" onSubmit={change}>
          <p>{T.passkeyLead}</p>
          <label class="field">
            <span class="field__label">{T.passwordFields.current}</span>
            <input class="input" type="password" data-testid="passkey-password" autocomplete="current-password" value={cur} onInput={(e) => setCur((e.target as HTMLInputElement).value)} />
          </label>
          <ErrorLine error={act.error} />
          <Progress step={act.step} started={act.started} />
          <p class="t-muted t-small">
            {PASSKEY_TEXTS.oneLock} {PASSKEY_TEXTS.lost('manager')}
          </p>
          <ScreenFoot testid="security-foot">
            <button type="submit" class="btn btn--primary" data-testid="passkey-set-go" disabled={act.busy || !cur}>
              <svg class="btn__icon" aria-hidden="true" focusable="false">
                <use href={icon('lock-biometric')} />
              </svg>
              {T.passkeyGo}
            </button>
          </ScreenFoot>
        </form>
      )}
    </Screen>
  )
}

/** Use a password instead: the passkey, then a new password twice; `back`, Security or Settings. With
 * a password as the lock already, Change your password. */
function UsePasswordScreen(props: { back: string }) {
  const db = useWallet().env.db
  // the way as the screen opened: once the password is set, the screen stays and says so
  const [had] = useState(vaultView(db).passkey)
  if (!had) return <PasswordScreen back={props.back} />
  return (
    <Screen title={TO_PASSWORD.title} back={props.back} testid="security-use-password">
      <PasskeyToPassword foot />
    </Screen>
  )
}

/** The recovery words typed in (54): one DM Mono field, how many are typed under it. */
export function WordEntry(props: { count: WordCount; value: string; onInput: (v: string) => void }) {
  const n = typedWords(props.value).length
  return (
    <label class="field">
      <span class="field__label">{SECURITY_TEXTS.yourWords(props.count)}</span>
      <textarea
        class="input input--mono"
        rows={6}
        spellcheck={false}
        autocomplete="off"
        autocapitalize="none"
        data-testid="word-entry"
        value={props.value}
        onInput={(e) => props.onInput((e.target as HTMLTextAreaElement).value)}
      />
      <span class="field__hint" data-testid="word-count" data-count={n}>
        {SECURITY_TEXTS.count(n, props.count)}
      </span>
    </label>
  )
}

/** A network's row (54): its logo, its name, and at its end where its transaction is, on the
 * review its fee, in ETH over its dollars, so the name keeps its line at 320 px, or how many
 * payments its one-time keys have left, pending where they run low. */
function NetRow(props: { chain: number; state?: 'sent' | 'done'; fee?: { micro: number; cents: number }; left?: number }) {
  const low = props.left !== undefined && props.left <= ONETIME_LOW
  return (
    <li class="list-row" data-testid={props.fee ? 'security-fee' : 'security-net'} data-chain={props.chain} data-state={props.state ?? (props.left === undefined ? undefined : low ? 'low' : 'left')} data-left={props.left}>
      <NetworkMark chain={props.chain} size={24} />
      <span class="list-row__main">
        <span class="list-row__title">{shownName(props.chain)}</span>
      </span>
      <span class="list-row__side">
        {props.fee ? (
          <span class="tx-facts__lines">
            <span>{eth(props.fee.micro)}</span>
            <span class="tx-facts__usd">{usd(props.fee.cents)}</span>
          </span>
        ) : props.left !== undefined ? (
          <span class={`state-mark state-mark--${low ? 'pending' : 'protected'}`}>
            <Glyph id={low ? 'state-part' : 'state-yes'} />
            {SECURITY_TEXTS.onetimeLeft(props.left)}
          </span>
        ) : props.state === 'done' ? (
          <span class="state-mark state-mark--protected">
            <Glyph id="state-yes" />
            {SECURITY_TEXTS.done}
          </span>
        ) : (
          <span class="state-mark state-mark--pending">
            <Glyph id="state-part" />
            {SECURITY_TEXTS.sent}
          </span>
        )}
      </span>
    </li>
  )
}

/** A row of a transaction's facts (52). */
function Fact(props: { label: ComponentChildren; children: ComponentChildren; note?: ComponentChildren; testid?: string }) {
  return (
    <div class="tx-facts__row" data-testid={props.testid}>
      <dt>{props.label}</dt>
      <dd>
        {props.note ? (
          <span class="tx-facts__lines">
            <span>{props.children}</span>
            <span class="tx-facts__note">{props.note}</span>
          </span>
        ) : (
          props.children
        )}
      </dd>
    </div>
  )
}

type Step = 'start' | 'old' | 'new' | 'confirm' | 'pair' | 'device' | 'pick' | 'gkey' | 'view' | 'ask' | 'words' | 'review' | 'sending' | 'done'

/** A change on chain: its steps in order, those in its step bar, the sample wallet it starts from,
 * the networks it acts on, and its words. */
interface Flow {
  title: string
  steps: Step[]
  bar: Step[]
  sample: Sample
  nets: number[]
  /** what the words approve, after "to approve" */
  approves: string
  /** the review's rows on what changes: label, value, a line under it */
  changes: [string, string, string?][]
  /** whose words sign: the wallet's own, and the new ones too where new words take over */
  signedWith: string
  /** who pays the fee, where it isn't the wallet */
  feePaid?: string
  hold: string
  danger?: boolean
  sending: string
  doneTitle: string
  doneLead: string
  doneNote?: string
}

const A = SAMPLES.a
const B = SAMPLES.b
const PIXEL = OTHERS[0]

/** Every change, by its route's name. */
export const FLOWS: Record<string, Flow> = {
  words24: {
    title: 'Switch to 24 words',
    steps: ['start', 'old', 'new', 'confirm', 'review', 'sending', 'done'],
    bar: ['old', 'new', 'confirm', 'review'],
    sample: A,
    nets: NETS,
    approves: 'the switch',
    changes: [
      ['Manager key', 'Made from your new 24 words', 'It manages your wallet on each network below'],
      ['Replaces', 'The key from your 12 words'],
    ],
    signedWith: 'Your 12 words and your 24 words',
    hold: 'Hold to switch to 24 words',
    sending: 'Switching to 24 words',
    doneTitle: 'Your wallet uses 24 words',
    doneLead: 'Your 24 words manage your wallet now. Your address, your funds and your devices stay as they were.',
    doneNote: 'Keep your 12 words too: on a network your wallet isn’t on yet, they still create it at this address.',
  },
  add: {
    title: 'Add a device',
    steps: ['pair', 'device', 'words', 'review', 'sending', 'done'],
    bar: ['pair', 'device', 'words', 'review'],
    sample: A,
    nets: NETS,
    approves: `adding ${NEW_DEVICE.name}`,
    changes: [['Adds', `${NEW_DEVICE.name}’s payment key`, 'It can pay and sign messages for your wallet']],
    signedWith: 'Your 12 words',
    hold: `Hold to add ${NEW_DEVICE.name}`,
    sending: `Adding ${NEW_DEVICE.name}`,
    doneTitle: `${NEW_DEVICE.name} can pay`,
    doneLead: `${NEW_DEVICE.name} pays and signs for your wallet, as this browser does.`,
  },
  move: {
    title: 'Move payments',
    steps: ['pair', 'device', 'words', 'review', 'sending', 'done'],
    bar: ['pair', 'device', 'words', 'review'],
    sample: A,
    nets: NETS,
    approves: `moving payments to ${NEW_DEVICE.name}`,
    changes: [
      ['Adds', `${NEW_DEVICE.name}’s payment key`, 'It can pay and sign messages for your wallet'],
      ['Retires', 'This browser’s payment key', 'This browser can’t pay after this'],
    ],
    signedWith: 'Your 12 words',
    hold: `Hold to move payments to ${NEW_DEVICE.name}`,
    sending: `Moving payments to ${NEW_DEVICE.name}`,
    doneTitle: 'Payments moved',
    doneLead: `${NEW_DEVICE.name} pays and signs for your wallet now. This browser’s payment key is retired.`,
  },
  onetime: {
    title: 'One-time keys',
    steps: ['start', 'words', 'review', 'sending', 'done'],
    bar: [],
    sample: A,
    nets: NETS,
    approves: 'one-time keys',
    changes: [['Adds', `One-time keys for your next ${ONETIME_PAYMENTS} payments`, 'On each network below, kept in this browser only']],
    signedWith: 'Your 12 words',
    feePaid: 'Paid by the relayer: nothing leaves your wallet',
    hold: 'Hold to set up one-time keys',
    sending: 'Setting up one-time keys',
    doneTitle: 'One-time keys are on',
    doneLead: `This browser signs your next ${ONETIME_PAYMENTS} payments on each network with them. After those, it signs with its payment key again.`,
    doneNote: 'Keep them in this browser only: never restore its data from a backup.',
  },
  remove: {
    title: 'Remove a device',
    steps: ['pick', 'words', 'review', 'sending', 'done'],
    bar: ['pick', 'words', 'review'],
    sample: A,
    nets: PIXEL.nets,
    approves: `removing ${PIXEL.name}`,
    changes: [['Removes', `${PIXEL.name}’s payment key`, 'It can’t pay or sign for your wallet after this']],
    signedWith: 'Your 12 words',
    hold: `Hold to remove ${PIXEL.name}`,
    danger: true,
    sending: `Removing ${PIXEL.name}`,
    doneTitle: `${PIXEL.name} is removed`,
    doneLead: `${PIXEL.name} can’t pay or sign for your wallet any more.`,
  },
  guardian: {
    title: 'Add a guardian',
    steps: ['start', 'gkey', 'words', 'review', 'sending', 'done'],
    bar: ['gkey', 'words', 'review'],
    sample: A,
    nets: NETS,
    approves: 'Anna as your guardian',
    changes: [['Adds', 'Anna as your guardian', 'She can reset your wallet; she can’t pay or manage devices']],
    signedWith: 'Your 12 words',
    hold: 'Hold to add Anna',
    sending: 'Adding Anna as your guardian',
    doneTitle: 'Anna is your guardian',
    doneLead: 'If you lose your words, Anna can reset your wallet: new words take over, and every other key goes, hers too.',
  },
  unguard: {
    title: 'Guardian',
    steps: ['view', 'words', 'review', 'sending', 'done'],
    bar: [],
    sample: B,
    nets: NETS,
    approves: 'removing Anna as your guardian',
    changes: [['Removes', 'Anna as your guardian', 'She can’t reset your wallet after this']],
    signedWith: 'Your 24 words',
    hold: 'Hold to remove Anna',
    danger: true,
    sending: 'Removing Anna as your guardian',
    doneTitle: 'Anna is removed',
    doneLead: 'Your wallet has no guardian now. Your words are your only way back in.',
  },
  reset: {
    title: 'Reset with Anna',
    steps: ['start', 'new', 'confirm', 'ask', 'review', 'sending', 'done'],
    bar: ['new', 'confirm', 'ask', 'review'],
    sample: B,
    nets: NETS,
    approves: 'the reset',
    changes: [
      ['Removes', 'Every key on your wallet', 'Your old words’ manager key, 3 payment keys, and Anna as guardian'],
      ['Manager key', 'Made from your new 24 words'],
      ['This browser', 'A new payment key'],
      ['Approved by', 'Anna, today at 14:02'],
    ],
    signedWith: 'Your new 24 words, and Anna’s approval',
    hold: 'Hold to reset your wallet',
    danger: true,
    sending: 'Resetting your wallet',
    doneTitle: 'Your wallet is reset',
    doneLead: 'Your new 24 words manage it, and this browser pays with a new key. Your address and your funds stay.',
    doneNote: 'Anna isn’t your guardian any more. Add a guardian again to keep a way back.',
  },
}

/** The names of a flow's steps in its step bar, for screen readers. */
const BAR_NAMES: Record<Step, string> = {
  start: 'Start', old: 'Your 12 words', new: 'Your new 24 words', confirm: 'Check your words', pair: 'Connect the device', device: 'The device', pick: 'Choose a device', gkey: 'Your guardian’s key', view: 'Guardian', ask: 'Your guardian approves', words: 'Your words', review: 'Review', sending: 'Sending', done: 'Done',
}

/** The step bar of `step` in `flow`, or none where the step isn't in it. */
function barOf(flow: Flow, step: Step): StepSpec | null {
  const at = flow.bar.indexOf(step)
  return at < 0 ? null : { label: flow.title, steps: flow.bar.map((s) => BAR_NAMES[s]), at }
}

/** A flow's route, `/security/<flow>[/<step>]` under its sample's base, its first step where none. */
export function flowRoute(p: string[]): { flow: string; step: Step } | null {
  const at = p[1] === '24' ? 2 : 1
  const flow = FLOWS[p[at]]
  if (!flow) return null
  const step = (p[at + 1] as Step) ?? flow.steps[0]
  return flow.steps.includes(step) ? { flow: p[at], step } : null
}

const routeOf = (id: string, step: Step) => `${FLOWS[id].sample.base}/${id}/${step}`

/** The step after `step`, by route. */
function nextOf(id: string, step: Step): string {
  const f = FLOWS[id]
  return routeOf(id, f.steps[f.steps.indexOf(step) + 1])
}

/** The step before `step`, or the list. */
function backOf(id: string, step: Step): string {
  const f = FLOWS[id]
  const i = f.steps.indexOf(step)
  return i > 0 ? routeOf(id, f.steps[i - 1]) : f.sample.base
}

/** Goes to `to` after the stand-in's time, as the new device, the guardian or the networks answer. */
function useStandIn(to: string) {
  useEffect(() => {
    const t = setTimeout(() => go(to), STAND_IN_MS)
    return () => clearTimeout(t)
  }, [to])
}

/** The screen's last call, in its foot with the step bar. */
function Foot(props: { href?: string; label: string; disabled?: boolean; onClick?: () => void; testid?: string }) {
  return (
    <ScreenFoot testid="security-foot">
      {props.href && !props.disabled ? (
        <a class="btn btn--primary" href={`#${props.href}`} data-testid={props.testid ?? 'security-next'}>
          {props.label}
        </a>
      ) : (
        <button type="button" class="btn btn--primary" data-testid={props.testid ?? 'security-next'} disabled={props.disabled} onClick={props.onClick}>
          {props.label}
        </button>
      )}
    </ScreenFoot>
  )
}

/** A step of a change, in the catalog. */
function FlowStep(props: { id: string; step: Step }) {
  const { id, step } = props
  const f = FLOWS[id]
  const [typed, setTyped] = useState('')
  const [picked, setPicked] = useState(PIXEL.id)
  const next = f.steps.includes(step) && step !== 'done' ? nextOf(id, step) : f.sample.base
  const steps = barOf(f, step)
  const screen = (title: string, body: ComponentChildren) => (
    <Screen title={title} back={step === 'sending' || step === 'done' ? undefined : backOf(id, step)} steps={steps} testid="security-step" data={{ flow: id, step }}>
      {body}
    </Screen>
  )
  const T = SECURITY_TEXTS
  const tip = keyTerms()
  if (step === 'new')
    return screen(
      'Your new 24 words',
      <>
        <Lead />
        <WordGrid words={SAMPLE_WORDS[24]} />
        <Foot href={next} label="I wrote them down" />
      </>,
    )
  if (step === 'confirm') return <WordCheckScreen count={24} back={routeOf(id, 'new')} steps={steps ?? undefined} next={{ href: next, label: T.next }} />
  if (step === 'old' || step === 'words') {
    const n = f.sample.words
    return screen(
      T.yourWords(n),
      <>
        <p>{T.approve(n, f.approves)}</p>
        <WordEntry count={n} value={typed} onInput={setTyped} />
        <Foot href={next} label={T.next} disabled={typedWords(typed).length !== n} />
      </>,
    )
  }
  if (step === 'pair') return <PairStep flow={f} next={next} screen={screen} />
  if (step === 'device')
    return screen(
      'The new device',
      <>
        <p>{T.deviceLead}</p>
        <div class="pair-code" data-testid="security-code" data-code={NEW_DEVICE.code}>
          <p class="pair-code__label">{T.codeLabel}</p>
          <p class="pair-code__value">
            {codeBlocks(NEW_DEVICE.code).map((b, i) => (
              <span key={i} class="pair-code__block">
                {b}
              </span>
            ))}
          </p>
        </div>
        <div class="tx-facts">
          <dl class="tx-facts__group">
            <Fact label="Device">
              {NEW_DEVICE.name} · {NEW_DEVICE.kind}
            </Fact>
            <Fact label={tip('Payment key')}>
              <code class="addr-short">{NEW_DEVICE.key}</code>
            </Fact>
            <Fact label="Proof">
              <span class="state-mark state-mark--protected">
                <Glyph id="state-yes" />
                It holds this key
              </span>
            </Fact>
          </dl>
        </div>
        <Foot href={next} label={T.codeSame} />
      </>,
    )
  if (step === 'pick')
    return screen(
      'Remove a device',
      <>
        <fieldset class="choice-group" data-testid="security-devices">
          <legend class="field__label">The device to remove</legend>
          {OTHERS.map((d) => (
            <label key={d.id} class="choice">
              <input type="radio" name="security-device" value={d.id} checked={picked === d.id} onChange={() => setPicked(d.id)} />
              <span>
                {d.name} · {d.kind}
                <small>
                  Pays on {namesOf(d.nets)}. Added {d.added}.
                </small>
              </span>
            </label>
          ))}
        </fieldset>
        <p class="t-muted t-small">To stop this browser paying, move payments to another device.</p>
        <Foot href={next} label={T.next} />
      </>,
    )
  if (step === 'gkey')
    return screen(
      'Your guardian’s key',
      <>
        <p>Ask your guardian to open Winterlock and choose “Be a guardian”, then paste the key it shows.</p>
        <label class="field">
          <span class="field__label">Their key</span>
          <textarea class="input input--mono" rows={3} spellcheck={false} readOnly value={GUARDIAN_KEY} data-testid="guardian-key" />
        </label>
        <label class="field">
          <span class="field__label">Their name, for you</span>
          <input class="input" value="Anna" readOnly data-testid="guardian-name" />
        </label>
        <Foot href={next} label={T.next} />
      </>,
    )
  if (step === 'view')
    return screen(
      T.guardian,
      <>
        <p>{T.guardianSet('Anna')} She can’t pay or manage devices.</p>
        <div class="tx-facts">
          <dl class="tx-facts__group">
            <Fact label="Guardian">Anna</Fact>
            <Fact label="Key">
              <code class="addr-short">{`${GUARDIAN_KEY.slice(0, 14)}…${GUARDIAN_KEY.slice(-8)}`}</code>
            </Fact>
            <Fact label="Networks">{namesOf(f.nets)}</Fact>
            <Fact label="Added">15 Dec 2026</Fact>
          </dl>
        </div>
        <div class="actions">
          <a class="btn btn--secondary" href={`#${f.sample.base}/reset`} data-testid="security-to-reset">
            Reset with Anna
          </a>
          <a class="btn btn--secondary" href={`#${next}`} data-testid="security-next">
            Remove Anna as guardian
          </a>
        </div>
      </>,
    )
  if (step === 'start') return screen(f.title, id === 'onetime' ? <OnetimeStart next={next} /> : <StartStep id={id} next={next} />)
  if (step === 'ask') return <AskStep next={next} screen={screen} />
  if (step === 'review') return screen(T.review, <Review flow={f} next={next} />)
  if (step === 'sending') return <SendingStep id={id} next={next} />
  return (
    <Screen title={f.doneTitle} back={f.sample.base} testid="security-step" data={{ flow: id, step }}>
      <p data-testid="security-done">{tip(f.doneLead)}</p>
      <ul class="list" aria-label="Networks">
        {f.nets.map((c) => (
          <NetRow key={c} chain={c} state="done" />
        ))}
      </ul>
      {f.doneNote && (
        <p class="note note--pending" data-testid="security-done-note">
          {f.doneNote}
        </p>
      )}
      <Foot href={id === 'reset' ? '/security/guardian' : f.sample.base} label={id === 'reset' ? 'Add a guardian' : T.backTo} />
    </Screen>
  )
}

/** What a change does, before it starts. */
function StartStep(props: { id: string; next: string }) {
  const lead = {
    words24: [
      'New 24 words take over as your wallet’s manager key on each network it’s on. Your address, your funds and your devices stay.',
      'Type your 12 words, write down your new 24, check three of them, then review: one transaction per network.',
    ],
    guardian: [
      'A guardian is someone you trust, or a device you keep apart, who can reset your wallet if you lose your words.',
      'A reset needs your new words too. It removes every key, the guardian’s as well, and the new words take over. A guardian can’t pay or manage devices.',
    ],
    reset: [
      'If you lose your words, Anna can reset your wallet. New 24 words take over, and every key on it now is removed: your old words’ manager key, every device’s payment key, and Anna as guardian.',
      'Write down your new words, check them, then ask Anna to approve.',
    ],
  }[props.id]!
  const tip = keyTerms()
  return (
    <>
      {lead.map((l, i) => (
        <p key={i}>{tip(l)}</p>
      ))}
      {props.id === 'words24' && <p class="note note--pending">{FLOWS.words24.doneNote}</p>}
      <Foot href={props.next} label={props.id === 'guardian' ? 'Add a guardian' : SECURITY_TEXTS.start} />
    </>
  )
}

/** One-time keys, where there are none: what they are and what they add, then the setup. */
function OnetimeStart(props: { next: string }) {
  const T = SECURITY_TEXTS
  const tip = keyTerms()
  return (
    <>
      <p data-testid="security-onetime-lead">{tip(T.onetimeLead)}</p>
      <p data-testid="security-onetime-adds">{tip(T.onetimeAdds)}</p>
      <p class="note note--pending" data-testid="security-onetime-keep">
        {T.onetimeKeep}
      </p>
      <Foot href={props.next} label={T.onetimeGo} />
    </>
  )
}

/** One-time keys, where they are set up: each network's payments left, and a note where they run low. */
function KeysLeftScreen(props: { sample: Sample; left: Record<number, number> }) {
  const T = SECURITY_TEXTS
  const nets = keyNets(props.left)
  const low = nets.filter((c) => props.left[c] <= ONETIME_LOW)
  const tip = keyTerms()
  return (
    <Screen title={T.onetime} back={props.sample.base} testid="security-onetime" data={{ low: low.join(' ') }}>
      <p>{tip(T.onetimeStatusLead)}</p>
      <ul class="list" aria-label="Payments left">
        {nets.map((c) => (
          <NetRow key={c} chain={c} left={props.left[c]} />
        ))}
      </ul>
      {low.length > 0 && (
        <p class="note note--pending" data-testid="security-onetime-low">
          {tip(T.onetimeLow(low))}
        </p>
      )}
      <p class="t-small t-muted">{T.onetimeKeep}</p>
    </Screen>
  )
}

/** The code the new device scans, then its answer. */
function PairStep(props: { flow: Flow; next: string; screen: (title: string, body: ComponentChildren) => JSX.Element }) {
  useStandIn(props.next)
  return props.screen(
    props.flow.title,
    <>
      <p>On the new device, open Winterlock and choose “Join a wallet”, then scan this code.</p>
      <Qr text="WINTERLOCK:JOIN:7Q4MK2XD9F3B" alphanumeric label="The code to scan on the new device" />
      <Progress step={{ label: 'Waiting for the new device' }} />
    </>,
  )
}

/** The request the guardian approves, then the approval. */
function AskStep(props: { next: string; screen: (title: string, body: ComponentChildren) => JSX.Element }) {
  useStandIn(props.next)
  return props.screen(
    'Ask Anna to approve',
    <>
      <p>Anna scans this code in her Winterlock and approves the reset there. Her approval comes back here.</p>
      <Qr text="WINTERLOCK:RESET:3KD8W2QF7M1Z" alphanumeric label="The reset for Anna to approve" />
      <Progress step={{ label: 'Waiting for Anna' }} />
    </>,
  )
}

/** A change's review: what changes; each network, a row led by its logo, with its fee; the fee in
 * all and who pays it, and how it is signed; then the hold. */
function Review(props: { flow: Flow; next: string }) {
  const f = props.flow
  const total = feeTotal(f.nets)
  const T = SECURITY_TEXTS
  const tip = keyTerms()
  // tipped in reading order: the label, the value, the line under it
  const changes = f.changes.map(([label, value, note]) => ({ key: label, label: tip(label), value: tip(value), note: note && tip(note) }))
  return (
    <>
      <div class="tx-facts" data-testid="security-review">
        <dl class="tx-facts__group" data-testid="security-changes">
          {changes.map((c) => (
            <Fact key={c.key} label={c.label} note={c.note}>
              {c.value}
            </Fact>
          ))}
        </dl>
      </div>
      <ul class="list" aria-label="Networks" data-testid="security-fees">
        {f.nets.map((c) => (
          <NetRow key={c} chain={c} fee={FEES[c]} />
        ))}
      </ul>
      <div class="tx-facts">
        <dl class="tx-facts__group">
          <Fact label={T.feeLabel} note={f.feePaid ?? T.feePaid} testid="security-fee-total">
            {eth(total.micro)}
            <span class="tx-facts__usd"> · {usd(total.cents)}</span>
          </Fact>
          <Fact label={T.signed} note={T.signedNote}>
            {f.signedWith}
          </Fact>
        </dl>
      </div>
      <p class="t-small t-muted">{T.oneEach}</p>
      <ScreenFoot testid="security-foot">
        <HoldButton label={f.hold} tone={f.danger ? 'danger' : undefined} testid="security-hold" onDone={() => go(props.next)} />
      </ScreenFoot>
    </>
  )
}

/** One transaction per network on its way; the end once every one is in. */
function SendingStep(props: { id: string; next: string }) {
  useStandIn(props.next)
  const f = FLOWS[props.id]
  return (
    <Screen title={f.sending} testid="security-step" data={{ flow: props.id, step: 'sending' }}>
      <p>{SECURITY_TEXTS.oneEach}</p>
      <ul class="list" aria-label="Networks">
        {f.nets.map((c, i) => (
          <NetRow key={c} chain={c} state={i === 0 ? 'sent' : 'done'} />
        ))}
      </ul>
    </Screen>
  )
}

/** This browser's payment key. */
function KeyScreen(props: { sample: Sample }) {
  return (
    <Screen title={SECURITY_TEXTS.key} back={props.sample.base} testid="security-key">
      <p>{keyTerms()('This browser made this key itself, never from your words. It pays and signs messages for your wallet; your manager key adds or removes it.')}</p>
      <div class="tx-facts">
        <dl class="tx-facts__group">
          <Fact label="Kept">In this browser, encrypted with your password</Fact>
          <Fact label="Can">Pay and sign messages for your wallet</Fact>
          <Fact label="Can’t">Add or remove keys</Fact>
          <Fact label="Networks">{namesOf(NETS)}</Fact>
          <Fact label="Added">10 Dec 2026</Fact>
          <Fact label="Key type">
            <Term tip="A stateless hash-based scheme of the SPHINCS family, for Winterlock’s manager and payment keys: 4,660-byte signatures. Not EIP-8141’s leanSPHINCS.">leanSphincs-f</Term>
          </Fact>
        </dl>
      </div>
      <ul class="list">
        <Row row={{ id: 'move', title: SECURITY_TEXTS.move, meta: SECURITY_TEXTS.moveMeta, href: `${props.sample.base}/move` }} />
      </ul>
    </Screen>
  )
}

/** Check my words: typed in, then whether they make the manager key. */
function CheckScreen(props: { sample: Sample; result?: 'match' | 'differ' }) {
  const [typed, setTyped] = useState('')
  const n = props.sample.words
  const T = SECURITY_TEXTS
  const base = `${props.sample.base}/check-words`
  const tip = keyTerms()
  if (props.result === 'match')
    return (
      <Screen title={T.match} back={props.sample.base} testid="security-check" data={{ result: 'match' }}>
        <p class="state-mark state-mark--protected">
          <Glyph id="state-yes" />
          They match
        </p>
        <p>{tip(T.matchLead(NETS))}</p>
        <Foot href={props.sample.base} label={T.backTo} />
      </Screen>
    )
  if (props.result === 'differ')
    return (
      <Screen title={T.differ} back={base} testid="security-check" data={{ result: 'differ' }}>
        <p class="state-mark state-mark--danger">
          <Glyph id="state-no" />
          They don’t match
        </p>
        <p>{tip(T.differLead)}</p>
        <Foot href={base} label={T.again} />
      </Screen>
    )
  const words = typedWords(typed)
  const right = words.join(' ') === SAMPLE_WORDS[n].join(' ')
  return (
    <Screen title={T.check} back={props.sample.base} testid="security-check" data={{ result: '' }}>
      <p>{tip(T.checkLead(n))}</p>
      <WordEntry count={n} value={typed} onInput={setTyped} />
      <Foot label={T.checkGo} disabled={words.length !== n} onClick={() => go(`${base}/${right ? 'match' : 'differ'}`)} testid="security-check-go" />
    </Screen>
  )
}

/** The screen a /security/… route opens, and /settings/lock, /settings/password, /settings/passkey
 * and /settings/use-password, which go back to Settings. `live`: the wallet's, This browser and its
 * recovery words. */
export function SecurityPage(props: { p: string[]; live?: boolean; backup?: Backup | null; words?: WordsSource }) {
  const p = props.p
  if (p[1] === 'lock') return <AutoLockScreen back={`/${p[0]}`} />
  if (p[1] === 'password') return <PasswordScreen back={`/${p[0]}`} />
  if (p[1] === 'passkey') return <PasskeyScreen back={`/${p[0]}`} />
  if (p[1] === 'use-password') return <UsePasswordScreen back={`/${p[0]}`} />
  if (props.live && p[1] === 'words' && props.backup && props.words) return <GuardedWords source={props.words} backup={props.backup} />
  if (props.live) return <SecurityList live sample={A} backup={props.backup} />
  const sample = p[1] === '24' ? B : A
  const rest = p.slice(sample === B ? 2 : 1)
  if (rest[0] === 'check-words') return <CheckScreen key={p.join('/')} sample={sample} result={rest[1] === 'match' || rest[1] === 'differ' ? rest[1] : undefined} />
  if (rest[0] === 'key') return <KeyScreen sample={sample} />
  if (rest[0] === 'onetime' && rest[1] === 'left' && sample.onetime) return <KeysLeftScreen sample={sample} left={sample.onetime} />
  const flow = flowRoute(p)
  if (flow) return <FlowStep key={p.join('/')} id={flow.flow} step={flow.step} />
  return <SecurityList live={false} sample={sample} />
}

/** The wallet's Security (browser-wallet.tsx): This browser, and a made wallet's recovery words. */
export default function LiveSecurity(props: { path: string; backup?: Backup | null; words?: WordsSource }) {
  return <SecurityPage key={props.path} p={props.path.split('/').filter(Boolean)} live backup={props.backup} words={props.words} />
}

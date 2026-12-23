// Adding a Safe (design/components.css, 55; Max, 17 Dec, Q206): from the switcher's "Add a Safe",
// the Safes the relayer lists with the member's Winterlock signer, or one added by its address or
// its QR code; then the Safe: a name for the member alone on top, its address, networks and check
// (safe-check.tsx), each signer named from the address book or offered to it from its row; or
// why it can't be added, from its version and settings as read (lib/safe-settings.ts,
// setupRefusal: the setup the wallet signs for); then this browser's own payment key for it, one key a Safe, which signs
// for that Safe alone: its review, the hold, one transaction a network, and the Safe opened on its
// Home. A member who isn't one of its signers can watch it, or ask its signers to add them
// (safe-ask.tsx). What it reads and does comes from a port (JoinPort): the flat wallet's
// (screens/wallet-team.tsx) finds the Safes, reads each with the wallet's own checks and grants the
// key; the play page's catalog (play/catalog.tsx, /join/…) gives its sample data (JoinSample):
// nothing is signed or sent, and the networks answer by themselves.

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { COPY_TEXTS, TEXTS as MENU, renameSafe } from '../lib/account-menu'
import { keepSafeNetworks, namesOf, readCtx, shownName } from '../lib/account-networks'
import { cameFrom, wayBack } from '../lib/came-from'
import { safeState } from '../lib/chain'
import { chooseSafe } from '../lib/current'
import { type BookEntry, addressBook, ownRows, recipientName, saveToBook } from '../lib/recipients'
import { type SafeSigners, SafeCheckError, checkSafeSigners } from '../lib/safe-check'
import { type ExposureAnswer, answerOf } from '../lib/exposure'
import { addSafe, updateSafe } from '../lib/safe-list'
import type { Env } from '../lib/flows'
import { type SetupRefusal, readSafeSettings, setupRefusal } from '../lib/safe-settings'
import { AddrBlocks, AddrPic, Chevron, ErrorLine, Glyph, HoldButton, NetworkMark, NetworkMarks, Progress, Screen, ScreenFoot, ShortAddr, type StepSpec, Term, go, useAction, useCopy } from '../ui'
import type { SignerKinds } from './owners'
import { type GuideFacts, type GuidePath, GuideStepScreen, type ModalMode, ProtectModal, guideFacts, parseGuideStep } from './join-guide'
import { keyTerms } from './key-terms'
import { NameField, hasName, useMissing } from './name-field'
import { type AskState, SafeCheckButton, SafeField, askState, askWords, readAddress } from './safe-ask'
import { TEXTS as SETTINGS_TEXTS, SafeSettingsView, useSafeSettings } from './guards'
import { BOOK_TEXTS } from './recipients'
import { type CheckState, TEXTS as CHECK, SafeCheck, type SignerBook } from './safe-check'
import { Who, useJoinedOwnState, useJoinedSafes } from './switcher'

/** A Safe the relayer lists with the member's Winterlock signer: where it is read, the networks it
 * is on, its threshold and signers, and how many of its transactions wait for the member (the
 * catalog's sample; the wallet counts them on Adding a Safe's end, JoinPort.waits). */
export interface FoundSafe {
  chain: number
  safe: Address
  chains: number[]
  threshold: number
  signers: number
  waits?: number
}

/** The catalog's sample: the network a pasted address is read on, the Safes the relayer lists, and
 * the Safe a scanned code names. */
export interface JoinSample {
  chain: number
  found: FoundSafe[]
  scanned: Address
  kinds?: Record<string, SignerKinds>
}

/** The wallet's own read of a Safe for joining: why it can't be added, else whether the member signs
 * for it and what each of its signers is (a label, never a check: owners.tsx, SignerKinds). */
export interface JoinRead {
  refused?: SetupRefusal
  signer: boolean
  kinds: SignerKinds
}

/** What Adding a Safe reads and does. The catalog's sample is one with its answers fixed: the Safes
 * found, the scanned Safe, and stand-ins for the read and the key. The wallet's finds the Safes
 * (`find`), reads a Safe with its own checks (`read`) and grants this browser's key (`grant`); it
 * has no camera. */
export interface JoinPort {
  /** the network a pasted address is read on */
  chain: number
  /** the Safes found, fixed */
  found?: FoundSafe[]
  /** the Safe a scanned code names, where there is a camera's stand-in */
  scanned?: Address
  /** the Safes listed with the member's signer, not in the list yet; `step`, what it asks now */
  find?(env: Env, step: (label: string) => void): Promise<FoundSafe[]>
  read?(env: Env, chain: number, safe: Address): Promise<JoinRead>
  /** this browser's payment key for the Safe, sent and in place; `step`, what it does now */
  grant?(env: Env, chain: number, safe: Address, step: (label: string) => void): Promise<void>
  /** whether this browser keeps its payment key for the Safe; a Safe only watched has none */
  keyed?(env: Env, chain: number, safe: Address): Promise<boolean>
  /** how many of the Safe's transactions wait for the member's signature, counted as Home counts them */
  waits?(env: Env, chain: number, safe: Address): Promise<number>
  /** what each Safe's signers are, by the Safe's lower-case address, fixed: the catalog's stand-ins
   * for the labels the wallet's read gives (JoinRead.kinds) */
  kinds?: Record<string, SignerKinds>
}

/** Every sentence of these screens, in one place. */
export const JOIN_TEXTS = {
  title: 'Add a Safe',
  watchingTitle: 'Watching this Safe',
  watchingLead: (chains: number[]) => `You’re watching this Safe on ${namesOf(chains)}. You can see its balance and activity here, and you can’t sign for it yet.`,
  seeGuide: 'See how to protect it',
  yours: 'Safes you sign for',
  yoursLead: 'Your wallet here is one of their signers.',
  yoursReading: 'Looking for your Safes',
  of: (t: number, n: number) => `${t} of ${n}`,
  address: 'Enter Safe address',
  scan: 'Scan a QR code',
  scanTitle: 'Scan a Safe’s code',
  scanLead: 'Hold the Safe’s QR code up to your camera.',
  camera: 'Your camera',
  scanning: 'Looking for a code',
  on: (chains: number[]) => `On ${namesOf(chains)}`,
  name: 'Name',
  nameHint: 'Only you see it.',
  /** the way on for one of its signers (Max, 21 Dec, #372: "Give other copy for “use this safe here”") */
  use: 'Add this Safe',
  /** why the join check refuses a Safe (lib/safe-settings.ts, SetupRefusal): its line, then "Why?"
   * and its tip; a module guard's and no handler's as the Safe's screen says them (guards.tsx) */
  refused: {
    version: ['Can’t add: the wallet doesn’t sign for this Safe’s version yet.', 'The wallet signs for Safe\u00a01.4.1 (L2) only.'],
    module: ['Can’t add: this Safe has a module.', 'It has a module, an add-on that can move funds without its signers. To add it, remove the module in Safe’s app.'],
    guard: ['Can’t add: this Safe has a guard.', 'It has a guard, a contract that can block any transaction, yours too. To add it, remove the guard in Safe’s app.'],
    'module-guard': ['Can’t add: this Safe has a module guard.', `${SETTINGS_TEXTS.heading['module-guard']()} The wallet doesn’t sign for a Safe with one.`],
    'no-handler': ['Can’t add: this Safe has no fallback handler.', `${SETTINGS_TEXTS.heading['no-handler'](false)} To add it, ask its signers to set Safe’s standard handler.`],
    handler: ['Can’t add: this Safe has its own handler.', 'It checks signatures with its own handler, which could accept a signature you never made. To add it, ask its signers to switch back to Safe’s standard handler.'],
    'handler-version': [
      'Can’t add: the wallet doesn’t sign with this Safe’s handler yet.',
      'Its fallback handler is Safe’s own, from another version. The wallet signs with Safe’s\u00a01.4.1 handler only. To add it, ask its signers to switch to that one.',
    ],
  } satisfies Record<SetupRefusal, [string, string]>,
  refusedWhy: 'Why?',
  notSigner: 'Your Winterlock signer isn’t on this Safe yet.',
  notSignerLead: 'Add it here to watch it, then choose your next step.',
  watch: 'Watch this Safe',
  ask: 'Ask to be added',
  keyTitle: 'A key for this Safe',
  keyLead: 'This browser makes a new payment key that signs for this Safe alone.',
  keyCan: 'This key can sign this Safe’s transactions.',
  keyCannot: 'This key can’t sign for your wallet or any other Safe.',
  next: 'Next',
  review: 'Review',
  changes: [
    ['Adds', 'A payment key for this Safe', 'It signs only for this Safe'],
    ['To', 'Your Winterlock signer'],
  ] as [string, string, string?][],
  fee: ['Network fee', 'Paid by the relayer', 'Free on test networks'] as [string, string, string],
  signed: ['Signed with', 'Your manager key', 'With a deadline, and sent at once'] as [string, string, string],
  oneEach: 'One transaction per network, each sent at once.',
  hold: 'Hold to add the key',
  sending: 'Adding the key',
  sent: 'Sent',
  done: 'Done',
  doneTitle: 'You can sign for this Safe',
  doneLead: (chains: number[]) => `This browser’s key for it is in place on ${namesOf(chains)}. It signs for this Safe alone.`,
  waits: (n: number) => (n === 0 ? 'Nothing waits for your signature.' : n === 1 ? '1 transaction waits for your signature.' : `${n} transactions wait for your signature.`),
  open: 'Open the Safe',
  again: 'Try again',
  unheld: 'Adding the key starts with the hold on its review.',
  askLead: 'Send the Safe’s signers your signer address. Once one of them adds it, the Safe is under “Safes you sign for” here.',
  yourAddress: 'Your signer address',
  copy: COPY_TEXTS.copy,
  copied: COPY_TEXTS.copied,
  askReading: 'Checking the Safe’s signers…',
  askFailed: 'What to ask couldn’t be worked out: its signers couldn’t be checked.',
}

/** The joining flow's steps in its step bar: the Safe, this browser's key, the review. */
const BAR = ['The Safe', 'This browser’s key', 'Review']
const barAt = (at: number): StepSpec => ({ label: JOIN_TEXTS.title, steps: BAR, at })

/** How long the catalog's stand-ins take to answer: the camera, the networks. */
export const STAND_IN_MS = 5000

/** The names typed on the Safe's screen while the flow is open, by chain and Safe. */
const names = new Map<string, string>()
/** The last Safe check and signer labels read on the Safe's screen, per database so separate play
 * states and tests never share stale reads, reused when opening the guide immediately after watching. */
const checked = new WeakMap<IDBDatabase, Map<string, { result: SafeSigners; kinds?: SignerKinds }>>()
const cachedCheck = (db: IDBDatabase, key: string) => checked.get(db)?.get(key)
function cacheCheck(db: IDBDatabase, key: string, value: { result: SafeSigners; kinds?: SignerKinds }) {
  let bySafe = checked.get(db)
  if (!bySafe) {
    bySafe = new Map()
    checked.set(db, bySafe)
  }
  bySafe.set(key, value)
}
/** What the check on a Safe's screen last answered, kept with the Safe once it is in the list
 * (lib/exposure.ts), per database as `checked` is. */
const answers = new WeakMap<IDBDatabase, Map<string, ExposureAnswer>>()
/** The Safes whose name the ask's "Watch this Safe" found empty: their screen marks the name's field
 * missing as it shows. */
const nameAsked = new Set<string>()
const keyOf = (chain: number, safe: Address) => `${chain}:${safe.toLowerCase()}`

/** The route of a step of the Safe `safe` read on `chain`; its own screen where no step is given. */
export const joinRoute = (chain: number, safe: Address, step?: string) => `/join/${chain}/${safe}${step ? `/${step}` : ''}`

/** The route of the protection guide for `safe`: the one-time modal (`/guide`, `/guide/choose`), or
 * a full-screen 2-step path (`/guide/<add|raise|rotate>/<1|2>`). */
export const joinGuideRoute = (chain: number, safe: Address, sub?: 'choose' | GuidePath, step?: 1 | 2) =>
  `/join/${chain}/${safe}/guide${sub ? `/${sub}${step ? `/${step}` : ''}` : ''}`

/** The networks the Safe is on: as the relayer listed it, else the network it was read on. */
const chainsOf = (port: JoinPort, chain: number, safe: Address) => port.found?.find((f) => isAddressEqual(f.safe, safe))?.chains ?? [chain]

/** Puts the Safe in the member's list, with the name typed and what its check answered. */
async function listSafe(db: IDBDatabase, chain: number, safe: Address) {
  await addSafe(db, chain, safe)
  const name = names.get(keyOf(chain, safe))?.trim()
  if (name) await renameSafe(db, chain, safe, name)
  const exposure = answers.get(db)?.get(keyOf(chain, safe))
  if (exposure) await updateSafe(db, chain, safe, { exposure })
}

/** Puts the Safe in the member's list, with the name typed, chooses it, and opens its Home. */
async function openSafe(db: IDBDatabase, chain: number, safe: Address) {
  await listSafe(db, chain, safe)
  await chooseSafe(db, chain, safe)
  go(`/safe/${chain}/${safe}`)
}

/** Puts a watched Safe in the member's list, chooses it, and opens the one-time next-steps modal. */
async function watchAndGuide(db: IDBDatabase, chain: number, safe: Address, read?: SafeSigners) {
  // its signers as just checked, so the bar and the menu say it is only watched from the start
  if (read) await keepSafeNetworks(db, safe, [chain], [{ chain, threshold: read.threshold, owners: read.signers.map((s) => s.address) }]).catch(() => {})
  await listSafe(db, chain, safe)
  await chooseSafe(db, chain, safe)
  go(joinGuideRoute(chain, safe))
}

/** Goes to `to` after the stand-in's time. */
function useStandIn(to: string) {
  useEffect(() => {
    const t = setTimeout(() => go(to), STAND_IN_MS)
    return () => clearTimeout(t)
  }, [to])
}

/** A row of a transaction's facts (52). */
function Fact(props: { label: string; children: ComponentChildren; note?: ComponentChildren }) {
  return (
    <div class="tx-facts__row">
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

/** Facts from rows of label, value and a line under it; `tip` tips the keys' words in them. */
const facts = (rows: [string, string, string?][], testid?: string, tip?: (s: string) => ComponentChildren) => (
  <div class="tx-facts" data-testid={testid}>
    <dl class="tx-facts__group">
      {rows.map(([label, value, note]) => {
        // tipped in reading order: the value, then the line under it
        const v = tip ? tip(value) : value
        const n = note && (tip ? tip(note) : note)
        return (
          <Fact key={label} label={label} note={n}>
            {v}
          </Fact>
        )
      })}
    </dl>
  </div>
)

/** A network's row (54, 55): its logo or mark, its name, and where its transaction is. */
function NetRow(props: { chain: number; state?: 'sent' | 'done' }) {
  return (
    <li class="list-row" data-testid="join-net" data-chain={props.chain} data-state={props.state}>
      <NetworkMark chain={props.chain} size={24} />
      <span class="list-row__main">
        <span class="list-row__title">{shownName(props.chain)}</span>
      </span>
      {props.state && (
        <span class="list-row__side">
          {props.state === 'done' ? (
            <span class="state-mark state-mark--protected">
              <Glyph id="state-yes" />
              {JOIN_TEXTS.done}
            </span>
          ) : (
            <span class="state-mark state-mark--pending">
              <Glyph id="state-part" />
              {JOIN_TEXTS.sent}
            </span>
          )}
        </span>
      )}
    </li>
  )
}

const netList = (chains: number[], state?: (i: number) => 'sent' | 'done') => (
  <ul class="list" aria-label="Networks" data-testid="join-nets">
    {chains.map((c, i) => (
      <NetRow key={c} chain={c} state={state?.(i)} />
    ))}
  </ul>
)

/** Add a Safe: the field for any Safe's address, its label the only words over it (Max, 22 Dec), or
 * its QR code; nothing else where the search found none (Max, Q400). Over it the Safes found with your
 * Winterlock signer, not in the list yet, under a heading and its line; under it the search while it
 * runs or once it failed. */
function FindScreen(props: { port: JoinPort }) {
  const T = JOIN_TEXTS
  const { port } = props
  const env = useApp().env
  const joined = useJoinedSafes()
  const [draft, setDraft] = useState('')
  const need = useMissing()
  const [wrong, setWrong] = useState('')
  // the port's search: null while it asks, with what it asks now
  const [listed, setListed] = useState<FoundSafe[] | null>(port.found ?? null)
  const [asking, setAsking] = useState<string | null>(null)
  const [failed, setFailed] = useState<string | null>(null)
  const [searches, setSearches] = useState(0)
  useEffect(() => {
    if (!port.find) return
    let live = true
    if (searches) {
      setFailed(null)
      setListed(null)
    }
    port.find(env, (label) => live && setAsking(label)).then(
      (l) => live && setListed(l),
      (e) => live && (setFailed(e instanceof Error ? e.message : String(e)), setListed([])),
    )
    return () => {
      live = false
    }
  }, [searches])
  const found = (listed ?? []).filter((f) => !joined?.some((j) => j.chain === f.chain && isAddressEqual(j.safe, f.safe)))
  useEffect(() => cameFrom('join', '/join'), [])
  return (
    <Screen title={T.title} back="/" testid="join-find">
      <section class="join" aria-label={T.title}>
        {found.length > 0 && (
          <div class="join__group" data-testid="join-yours">
            <h2 class="join__lead">{T.yours}</h2>
            <p class="t-small t-muted" data-testid="join-yours-lead">
              {T.yoursLead}
            </p>
            <ul class="list">
              {found.map((f) => (
                <li key={keyOf(f.chain, f.safe)}>
                  <a class="list-row list-row--link" href={`#${joinRoute(f.chain, f.safe)}`} data-testid="join-found" data-safe={f.safe}>
                    <AddrPic address={f.safe} />
                    <span class="list-row__main">
                      {/* the threshold beside the name, so the address keeps the row's width at 320 px */}
                      <Who
                        lines={{ name: MENU.team, chains: f.chains, said: `${namesOf(f.chains)} · ` }}
                        address={f.safe}
                        title="list-row__title"
                        tags={
                          <span class="switcher__tag" data-testid="join-found-threshold">
                            {T.of(f.threshold, f.signers)}
                          </span>
                        }
                      />
                    </span>
                    <Chevron />
                  </a>
                </li>
              ))}
            </ul>
          </div>
        )}
        <div class="join__group" data-testid="join-by-address">
          <SafeField
            id="join-form"
            label={T.address}
            draft={draft}
            onDraft={setDraft}
            named={false}
            need={need}
            wrong={wrong}
            onCheck={(e) => {
              e.preventDefault()
              const read = readAddress(draft, T.address)
              if ('address' in read) return go(joinRoute(port.chain, read.address))
              setWrong(read.wrong)
              // the field scrolled into view from the foot's Check, under a long list of Safes
              need.flag(false)
            }}
          />
          {port.scanned && (
            <a class="btn btn--quiet" href="#/join/scan" data-testid="join-scan">
              {T.scan}
            </a>
          )}
        </div>
        {/* under the field, so nothing typed there moves as the search ends with none: a search that
            failed says why, never that there is none */}
        {(listed === null || failed) && (
          <div class="join__group" data-testid="join-search">
            <h2 class="join__lead">{T.yours}</h2>
            {listed === null && <Progress step={{ label: asking ?? T.yoursReading }} />}
            <ErrorLine error={failed} />
            {failed && (
              <button type="button" class="btn btn--secondary" data-testid="join-search-again" onClick={() => setSearches(searches + 1)}>
                {T.again}
              </button>
            )}
          </div>
        )}
      </section>
      <ScreenFoot testid="join-foot">
        <SafeCheckButton named={false} form="join-form" />
      </ScreenFoot>
    </Screen>
  )
}

/** Scan a Safe's code: the camera's stage while it looks; the catalog's stand-in finds one, and
 * goes on to `to`. */
export function ScanScreen(props: { to: string; back: string }) {
  useStandIn(props.to)
  return (
    <Screen title={JOIN_TEXTS.scanTitle} back={props.back} testid="join-step" data={{ step: 'scan' }}>
      <p>{JOIN_TEXTS.scanLead}</p>
      <div class="qr-frame">
        <div class="qr-frame__inner">
          <div class="qr-frame__stage" role="img" aria-label={JOIN_TEXTS.camera} data-testid="join-camera">
            <span class="bands bands--loading" aria-hidden="true">
              {Array.from({ length: 5 }, (_, i) => (
                <span key={i} class="band" />
              ))}
            </span>
          </div>
        </div>
      </div>
      <Progress step={{ label: JOIN_TEXTS.scanning }} />
    </Screen>
  )
}

/** The refusal a play page's route names (/join/<chain>/<Safe>/refused[/<why>], a module where it
 * names none), whatever the Safe's settings; undefined for a name that is none. */
export function routeRefusal(why: string | undefined): SetupRefusal | undefined {
  const named = why ?? 'module'
  return Object.hasOwn(JOIN_TEXTS.refused, named) ? (named as SetupRefusal) : undefined
}

/** The refusal, on top of the Safe's check so it shows without scrolling (Max, 17 Dec, Q233): a
 * danger note (design/components.css, 1), one line and "Why?", its tip. */
export function Refused(props: { why: SetupRefusal }) {
  const [line, tip] = JOIN_TEXTS.refused[props.why]
  return (
    <div class="note note--danger" data-testid="join-refused" data-why={props.why}>
      <p>
        {line} <Term tip={tip}>{JOIN_TEXTS.refusedWhy}</Term>
      </p>
    </div>
  )
}

/** The Safe, in Max's order (21 Dec, #372): once the check and its version and settings have read,
 * a name for the member on top; its address beside its picture, its networks, and its check, each
 * signer named from the address book or offered to it from its row, the member's own "You"
 * (safe-check.tsx, CheckView); then for a signer "Add this Safe", else that they can watch it and
 * may ask to be added, said over the check; where the wallet doesn't sign for its setup
 * (lib/safe-settings.ts, setupRefusal), why it can't be added, above the check, and nothing to go on
 * with. The wallet's port reads it with its own checks (JoinRead), which decide; the play page's
 * reads its settings beside the check, and `refused` is its route's refusal, whatever the Safe's
 * settings. Use and Watch go on only with a name (Q242): a tap without one marks the name's field
 * missing (Q243, name-field.tsx). */
function SafeScreen(props: { chain: number; safe: Address; owner: Address; port: JoinPort; refused?: SetupRefusal }) {
  const { chain, safe, owner, port } = props
  const env = useApp().env
  const db = env.db
  const T = JOIN_TEXTS
  const [back] = useState(() => wayBack('join'))
  const [check, setCheck] = useState<CheckState>({ kind: 'reading' })
  // its version and settings, and the port's own read, again with each "Check again"
  const [reads, setReads] = useState(0)
  const settings = useSafeSettings(chain, safe, reads)
  const [name, setName] = useState(names.get(keyOf(chain, safe)) ?? '')
  // the port's own read, where it has one: it decides, the check beside it only says
  const [own, setOwn] = useState<JoinRead | { failed: string } | undefined>(undefined)
  useEffect(() => {
    // read once is read: only a read that failed is made again
    if (!port.read || (own && !('failed' in own))) return
    let live = true
    setOwn(undefined)
    port.read(env, chain, safe).then(
      (r) => live && setOwn(r),
      (e) => live && setOwn({ failed: e instanceof Error ? e.message : String(e) }),
    )
    return () => {
      live = false
    }
  }, [reads])
  const mine = own && !('failed' in own) ? own : undefined
  const chains = chainsOf(port, chain, safe)
  const kinds = mine?.kinds ?? port.kinds?.[safe.toLowerCase()]
  const checkResult = check.kind === 'read' ? check.result : undefined
  const officialSafe = !checkResult || !(checkResult.verdict?.kind === 'cannot-tell' && checkResult.verdict.reasons.some((x) => x === 'unofficial-safe' || x === 'no-threshold'))
  const read = port.read ? !!mine : check.kind === 'read' && !!settings.s
  const signer = port.read ? !!mine?.signer : check.kind === 'read' && !!settings.s && check.result.signers.some((s) => isAddressEqual(s.address, owner))
  // signing refusals apply to every Safe you'd add to sign and to unsupported versions, guards and
  // handlers; a Safe your Winterlock signer isn't on yet that only has a module can still be watched
  // and guided (both SafeCheck and the guide warn that the module can act without the signers)
  const rawRefused = port.read
    ? mine?.refused
    : read
      ? (props.refused ?? setupRefusal(settings.s!) ?? (check.kind === 'read' && check.result.modules > 0 ? 'module' : undefined))
      : undefined
  const refused = props.refused ? rawRefused : !signer && rawRefused === 'module' ? undefined : rawRefused
  const named = hasName(name)
  const need = useMissing()
  const key = keyOf(chain, safe)
  // the person's own accounts and the address book, for the signers' names; null while they are read
  const accounts = useJoinedOwnState()
  const [entries, setEntries] = useState<BookEntry[] | null>(null)
  const [said, setSaid] = useState('')
  useEffect(() => {
    addressBook(db).then(setEntries, () => setEntries([]))
  }, [])
  const book: SignerBook | undefined = entries && (accounts.own || accounts.error)
    ? {
        name: (a) => recipientName(a, accounts.own ? ownRows(accounts.own, chain, safe).every : [], entries)?.name || null,
        said,
        save: async (a, n, anyway, contract) => {
          const got = await saveToBook(db, a, n, anyway, contract)
          if ('entry' in got) {
            setEntries((had) => [...(had ?? []).filter((e) => e.address.toLowerCase() !== a.toLowerCase()), got.entry])
            setSaid(BOOK_TEXTS.added(got.entry.name))
          }
          return got
        },
      }
    : undefined
  // back from the ask's "Watch this Safe" without a name: marked once the field shows
  useEffect(() => {
    if (read && !refused && nameAsked.delete(key)) need.flag(true)
  }, [read])
  return (
    <Screen title={name.trim() || MENU.team} back={back} steps={refused || (read && !signer) ? null : barAt(0)} testid="join-step" data={{ step: 'safe', signer: read ? (signer ? 'yes' : 'no') : '' }}>
      {read && !refused && officialSafe && (
        <NameField
          label={T.name}
          hint={T.nameHint}
          placeholder={MENU.team}
          value={name}
          onValue={(v) => {
            names.set(key, v)
            setName(v)
          }}
          need={need}
          testid="join-name"
        />
      )}
      <div class="addr-pic-row" data-testid="join-safe">
        <AddrPic address={safe} size={32} />
        <AddrBlocks value={safe} testid="join-address" />
      </div>
      <p class="net-line t-small" data-testid="join-on">
        <NetworkMarks chains={chains} firstOnTop />
        {T.on(chains)}
      </p>
      {refused && <Refused why={refused} />}
      {/* the refusal's line said as it shows, in a polite live region there from the start, so a
          screen reader hears it once the check has read */}
      <p class="sr-only" aria-live="polite" data-testid="join-refused-said">
        {refused ? T.refused[refused][0] : ''}
      </p>
      {!port.read && check.kind === 'read' && settings.error && <SafeSettingsView chain={chain} safe={safe} read={settings} part="rest" />}
      {read && !signer && !refused && officialSafe && (
        <p class="note note--pending" data-testid="join-not-signer">
          <strong>{T.notSigner}</strong> {T.notSignerLead}
        </p>
      )}
      {own && 'failed' in own && (
        <>
          <ErrorLine error={own.failed} />
          {/* where the check failed too, its own "Check again" reads both */}
          {!(check.kind === 'failed' && check.retry) && (
            <button type="button" class="btn btn--secondary" data-testid="join-check-again" onClick={() => setReads(reads + 1)}>
              {CHECK.checkAgain}
            </button>
          )}
        </>
      )}
      <SafeCheck
        chain={chain}
        safe={safe}
        you={owner}
        onState={(s) => {
          // "Check again": its settings too
          if (s.kind === 'reading' && check.kind !== 'reading') setReads(reads + 1)
          if (s.kind === 'read') answers.set(db, (answers.get(db) ?? new Map()).set(key, answerOf(s.result)))
          setCheck(s)
        }}
        modulesSaid={refused === 'module'}
        kinds={kinds}
        book={book}
        signs={read && signer && !refused}
      />
      {!refused && officialSafe && (port.read ? !(own && 'failed' in own) : check.kind !== 'failed') && (
        <ScreenFoot testid="join-foot">
          {read && !signer ? (
            <button
              type="button"
              class="btn btn--primary"
              data-testid="join-watch"
              onClick={() => {
                if (!named) return need.flag(true)
                if (checkResult) cacheCheck(db, key, { result: checkResult, kinds })
                void watchAndGuide(db, chain, safe, checkResult)
              }}
            >
              {T.watch}
            </button>
          ) : signer && named ? (
            <a class="btn btn--primary" href={`#${joinRoute(chain, safe, 'key')}`} data-testid="join-use">
              {T.use}
            </a>
          ) : (
            // waits for the check; once it has read, a tap without a name marks the field
            <button type="button" class="btn btn--primary" data-testid="join-use" disabled={!signer} onClick={() => need.flag(true)}>
              {T.use}
            </button>
          )}
        </ScreenFoot>
      )}
    </Screen>
  )
}

/** This browser's key for this Safe: one sentence, then what the key can and can't do, a line each
 * (Max, 17 Dec, Q228). */
export function KeyScreen(props: { chain: number; safe: Address }) {
  const T = JOIN_TEXTS
  const tip = keyTerms()
  return (
    <Screen title={T.keyTitle} back={joinRoute(props.chain, props.safe)} steps={barAt(1)} testid="join-step" data={{ step: 'key' }}>
      <p data-testid="join-key-lead">{tip(T.keyLead)}</p>
      <ul class="key-can" data-testid="join-key-can">
        <li class="state-mark state-mark--protected">
          <Glyph id="state-yes" />
          {T.keyCan}
        </li>
        <li class="state-mark state-mark--unknown">
          <Glyph id="state-no" />
          {T.keyCannot}
        </li>
      </ul>
      <ScreenFoot testid="join-foot">
        <a class="btn btn--primary" href={`#${joinRoute(props.chain, props.safe, 'review')}`} data-testid="join-next">
          {T.next}
        </a>
      </ScreenFoot>
    </Screen>
  )
}

/** The review: what changes, each network, who pays and how it is signed; then the hold, which
 * starts the port's grant (startGrant). */
function ReviewScreen(props: { chain: number; safe: Address; port: JoinPort }) {
  const env = useApp().env
  const T = JOIN_TEXTS
  const chains = chainsOf(props.port, props.chain, props.safe)
  const tip = keyTerms()
  return (
    <Screen title={T.review} back={joinRoute(props.chain, props.safe, 'key')} steps={barAt(2)} testid="join-step" data={{ step: 'review' }}>
      {facts(T.changes, 'join-review', tip)}
      {netList(chains)}
      {facts([T.fee, T.signed], 'join-pays', tip)}
      {chains.length > 1 && <p class="t-small t-muted">{T.oneEach}</p>}
      <ScreenFoot testid="join-foot">
        <HoldButton
          label={T.hold}
          testid="join-hold"
          signs
          onDone={() => {
            if (props.port.grant) startGrant(env, props.chain, props.safe, props.port.grant)
            go(joinRoute(props.chain, props.safe, 'sending'))
          }}
        />
      </ScreenFoot>
    </Screen>
  )
}

/** One transaction per network on its way; the end once every one is in: the stand-in's, or the
 * port's grant the hold started (GrantScreen). */
function SendingScreen(props: { chain: number; safe: Address; port: JoinPort }) {
  if (props.port.grant) return <GrantScreen chain={props.chain} safe={props.safe} />
  return <StandInSending {...props} />
}

function StandInSending(props: { chain: number; safe: Address; port: JoinPort }) {
  useStandIn(joinRoute(props.chain, props.safe, 'done'))
  const chains = chainsOf(props.port, props.chain, props.safe)
  return (
    <Screen title={JOIN_TEXTS.sending} testid="join-step" data={{ step: 'sending' }}>
      {chains.length > 1 && <p>{JOIN_TEXTS.oneEach}</p>}
      {netList(chains, (i) => (i === 0 ? 'sent' : 'done'))}
    </Screen>
  )
}

/** A grant the hold started (startGrant): its run, which lists the Safe once the key is in place,
 * whether it has ended, and its step now for the screen that shows it. */
interface Grant {
  run: Promise<void>
  ended: boolean
  step?: string
  shown?: (label: string) => void
}

/** The grants the hold started, by chain and Safe, in this page's memory alone, as a send's result
 * is: a reload, another window or a visit to /sending finds none, and nothing signs that the member
 * didn't start with the hold. */
const grants = new Map<string, Grant>()

/** The hold's grant: this browser's key through the port, then the Safe in the list. A hold while
 * one is under way starts none. */
function startGrant(env: Env, chain: number, safe: Address, grant: NonNullable<JoinPort['grant']>) {
  const k = keyOf(chain, safe)
  if (grants.get(k)?.ended === false) return
  const g: Grant = { run: Promise.resolve(), ended: false }
  g.run = grant(env, chain, safe, (label) => {
    g.step = label
    g.shown?.(label)
  }).then(() => listSafe(env.db, chain, safe))
  // ended either way: a failure is the screen's to say
  g.run.then(
    () => (g.ended = true),
    () => (g.ended = true),
  )
  grants.set(k, g)
}

/** The hold's grant on its way: its steps, then the end; a failure says why. Where the hold started
 * none in this page, nothing runs. Try again goes back to the hold. */
function GrantScreen(props: { chain: number; safe: Address }) {
  const { chain, safe } = props
  const act = useAction()
  const g = grants.get(keyOf(chain, safe))
  useEffect(() => {
    if (!g) return
    void act.run(async (step) => {
      if (g.step) step(g.step)
      g.shown = step
      await g.run
      go(joinRoute(chain, safe, 'done'))
    })
  }, [])
  return (
    <Screen title={JOIN_TEXTS.sending} testid="join-step" data={{ step: 'sending' }}>
      {!g && <p data-testid="join-sending">{JOIN_TEXTS.unheld}</p>}
      {netList([chain], g && !act.error ? () => 'sent' : undefined)}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {(!g || (act.error && !act.busy)) && (
        <ScreenFoot testid="join-foot">
          <a class="btn btn--secondary" href={`#${joinRoute(chain, safe, 'review')}`} data-testid="join-again">
            {JOIN_TEXTS.again}
          </a>
        </ScreenFoot>
      )}
    </Screen>
  )
}

/** Reads the Safe's GuideFacts for DoneScreen / GuideScreen: reuses SafeScreen's cached check when
 * available, otherwise reads checkSafeSigners (falling back to on-chain Safe state on networks the
 * exposure check doesn't cover, such as Arbitrum Sepolia). `quiet`: don't show loading or push a
 * failed state when reading in the background on DoneScreen. */
function useGuideFacts(chain: number, safe: Address, owner: Address, port: JoinPort, watching: boolean, quiet = false): { loading: boolean; facts: GuideFacts | null } {
  const { env } = useApp()
  const key = keyOf(chain, safe)
  const hit = cachedCheck(env.db, key)
  const [state, setState] = useState<{ loading: boolean; facts: GuideFacts | null }>(() => ({
    loading: !quiet && !hit,
    facts: hit ? guideFacts(hit.result, owner, hit.kinds ?? port.kinds?.[safe.toLowerCase()], watching) : null,
  }))
  useEffect(() => {
    if (hit) return
    let live = true
    const run = async (): Promise<GuideFacts | null> => {
      const kinds = port.kinds?.[safe.toLowerCase()]
      try {
        const [result, own] = await Promise.all([
          checkSafeSigners(chain, safe, { db: env.db, you: owner }),
          port.read ? port.read(env, chain, safe).catch(() => undefined) : Promise.resolve(undefined),
        ])
        return guideFacts(result, owner, own?.kinds ?? kinds, watching)
      } catch (e) {
        if (!(e instanceof SafeCheckError) || e.code !== 'unsupported-network') return null
        // Network without exposure check support (e.g. Arbitrum Sepolia): read owners, threshold, modules directly.
        const ctx = await readCtx(env.db, chain)
        const [st, set] = await Promise.all([safeState(ctx, safe), readSafeSettings(ctx, safe).catch(() => null)])
        const added = st.owners.some((a) => isAddressEqual(a, owner))
        const old = st.owners.filter((a) => !isAddressEqual(a, owner) && kinds?.[a.toLowerCase()]?.kind !== 'winterlock')
        return {
          chain,
          safe,
          threshold: st.threshold,
          signers: st.owners.length,
          added,
          old,
          replaced: added && old.length < st.threshold,
          modules: set ? set.modules.length : 0,
          watching,
        }
      }
    }
    run().then(
      (facts) => live && (!quiet || facts) && setState({ loading: false, facts }),
      () => live && !quiet && setState({ loading: false, facts: null }),
    )
    return () => {
      live = false
    }
  }, [chain, safe, owner, watching])
  return state
}

/** The end: the key in place on each network, what waits for the member's signature, and the Safe
 * to open. Where the Safe still isn't protected, also lets the member open the protection guide. */
function DoneScreen(props: { chain: number; safe: Address; owner: Address; port: JoinPort }) {
  const { env } = useApp()
  const db = env.db
  const T = JOIN_TEXTS
  const chains = chainsOf(props.port, props.chain, props.safe)
  // what waits, where the port knows it: the catalog's sample, or the wallet's count once read (none
  // where its read fails)
  const [counted, setCounted] = useState<number | undefined>(undefined)
  const [guide, setGuide] = useState<{ open: boolean }>({ open: false })
  const { facts } = useGuideFacts(props.chain, props.safe, props.owner, props.port, false, true)
  useEffect(() => {
    if (!props.port.waits) return
    let live = true
    props.port.waits(env, props.chain, props.safe).then(
      (n) => live && setCounted(n),
      () => {},
    )
    return () => {
      live = false
    }
  }, [props.chain, props.safe])
  const waits = props.port.found ? (props.port.found.find((f) => isAddressEqual(f.safe, props.safe))?.waits ?? 0) : counted
  const screen = (
    <Screen title={T.doneTitle} testid="join-step" data={{ step: 'done' }}>
      <p data-testid="join-done">{T.doneLead(chains)}</p>
      {netList(chains, () => 'done')}
      {waits !== undefined && (
        <p class="note note--pending" data-testid="join-waits" data-n={waits}>
          {T.waits(waits)}
        </p>
      )}
      <ScreenFoot testid="join-foot">
        <button type="button" class="btn btn--primary" data-testid="join-open" onClick={() => openSafe(db, props.chain, props.safe)}>
          {T.open}
        </button>
        {facts && !facts.replaced && (
          <button type="button" class="btn btn--secondary" data-testid="join-guide-open" onClick={() => setGuide({ open: true })}>
            {T.seeGuide}
          </button>
        )}
      </ScreenFoot>
    </Screen>
  )
  if (!guide.open) return screen
  return (
    <ProtectModal
      open
      onClose={() => setGuide({ open: false })}
      onChoosePath={(path) => {
        setGuide({ open: false })
        go(joinGuideRoute(props.chain, props.safe, path, 1))
      }}
      facts={facts}
      initialMode="choose"
      under={screen}
    />
  )
}

/** The one-time modal over DoneScreen (watching mode or signer mode): asks whether to add your
 * signer too, then shows the three protection paths; choosing a path closes
 * the modal and navigates full-screen to the path's steps. */
function GuideModalScreen(props: { chain: number; safe: Address; owner: Address; port: JoinPort; initialMode?: ModalMode }) {
  const { env } = useApp()
  const db = env.db
  const T = JOIN_TEXTS
  const chains = chainsOf(props.port, props.chain, props.safe)
  const [guide, setGuide] = useState<{ open: boolean }>({ open: true })
  const { loading, facts } = useGuideFacts(props.chain, props.safe, props.owner, props.port, true)
  const watching = !facts?.added
  const under = (
    <Screen title={watching ? T.watchingTitle : T.doneTitle} testid="join-step" data={{ step: watching ? 'watching' : 'done' }}>
      <p data-testid={watching ? 'join-watching' : 'join-done'}>{watching ? T.watchingLead(chains) : T.doneLead(chains)}</p>
      {netList(chains, watching ? undefined : () => 'done')}
      <ScreenFoot testid="join-foot">
        <button type="button" class="btn btn--primary" data-testid="join-open" onClick={() => openSafe(db, props.chain, props.safe)}>
          {T.open}
        </button>
        <button type="button" class="btn btn--secondary" data-testid="join-guide-open" onClick={() => setGuide({ open: true })}>
          {T.seeGuide}
        </button>
      </ScreenFoot>
    </Screen>
  )
  return (
    <ProtectModal
      open={guide.open}
      onClose={() => setGuide({ open: false })}
      onChoosePath={(path) => {
        setGuide({ open: false })
        go(joinGuideRoute(props.chain, props.safe, path, 1))
      }}
      onAskToBeAdded={() => {
        setGuide({ open: false })
        go(joinRoute(props.chain, props.safe, 'ask'))
      }}
      facts={facts ? { ...facts, watching } : null}
      loading={loading}
      initialMode={props.initialMode}
      under={under}
    />
  )
}

/** Full-screen step of a chosen path (`/join/<chain>/<safe>/guide/<path>/<1|2>`). */
function GuidePathScreen(props: { chain: number; safe: Address; owner: Address; port: JoinPort; path: GuidePath; step: 0 | 1 }) {
  const { env } = useApp()
  const { loading, facts } = useGuideFacts(props.chain, props.safe, props.owner, props.port, true)
  const backRoute = props.step === 0 ? joinGuideRoute(props.chain, props.safe, 'choose') : joinGuideRoute(props.chain, props.safe, props.path, 1)
  const nextRoute = props.step === 0 ? joinGuideRoute(props.chain, props.safe, props.path, 2) : undefined
  const open = () => void openSafe(env.db, props.chain, props.safe)
  return (
    <GuideStepScreen
      path={props.path}
      step={props.step}
      facts={facts ? { ...facts, watching: !facts.added } : null}
      owner={props.owner}
      loading={loading}
      backRoute={backRoute}
      nextRoute={nextRoute}
      onClose={open}
      onOpenSafe={open}
    />
  )
}

/** The Safe's check, read for the ask (screens/safe-ask.tsx): what its signers are asked to do. */
function useAsk(chain: number, safe: Address, you: Address): AskState {
  const db = useApp().env.db
  const [state, setState] = useState<CheckState>({ kind: 'reading' })
  useEffect(() => {
    let live = true
    checkSafeSigners(chain, safe, { db, you }).then(
      (result) => live && setState({ kind: 'read', result }),
      () => live && setState({ kind: 'failed', retry: false }),
    )
    return () => {
      live = false
    }
  }, [])
  return askState(state)
}

/** Ask to be added: the member's signer address to send, and what to ask the Safe's signers. */
function AskScreen(props: { chain: number; safe: Address; owner: Address }) {
  const T = JOIN_TEXTS
  const db = useApp().env.db
  const ask = useAsk(props.chain, props.safe, props.owner)
  const [copied, copy] = useCopy(props.owner)
  const asked = ask.kind === 'reading' || ask.kind === 'failed' ? null : askWords(ask, false)
  return (
    <Screen title={T.ask} back={joinRoute(props.chain, props.safe)} testid="join-step" data={{ step: 'ask' }}>
      <p>{T.askLead}</p>
      <div class="field">
        <span class="field__label">{T.yourAddress}</span>
        <AddrBlocks value={props.owner} testid="join-your-address" />
      </div>
      <p data-testid="join-ask-signers" data-ask={ask.kind}>
        {asked ? (
          <Term tip={asked.tip}>
            {asked.before}
            {asked.key && (
              <>
                {' '}
                <ShortAddr value={asked.key} />
              </>
            )}
            {asked.after && ` ${asked.after}`}.
          </Term>
        ) : ask.kind === 'reading' ? (
          <span class="state-mark state-mark--pending">
            <Glyph id="state-part" />
            {T.askReading}
          </span>
        ) : (
          T.askFailed
        )}
      </p>
      <ScreenFoot testid="join-foot">
        <button type="button" class="btn btn--primary" data-testid="join-copy" onClick={copy}>
          {copied ? T.copied : T.copy}
        </button>
        <button
          type="button"
          class="btn btn--secondary"
          data-testid="join-watch"
          onClick={() => {
            // without a name, back to the Safe's screen, its name's field marked there (Q243)
            if (hasName(names.get(keyOf(props.chain, props.safe)) ?? '')) return openSafe(db, props.chain, props.safe)
            nameAsked.add(keyOf(props.chain, props.safe))
            go(joinRoute(props.chain, props.safe))
          }}
        >
          {T.watch}
        </button>
      </ScreenFoot>
    </Screen>
  )
}

/** The screen a /join/… route opens: Add a Safe (found Safes + by address); scan; a Safe's screen
 * and its steps; the one-time next-steps modal; full-screen path steps. */
export function JoinPage(props: { p: string[]; owner: string; port: JoinPort }) {
  const [, at, address, step, why, extra] = props.p
  const { port } = props
  const owner = getAddress(props.owner)
  if (at === 'scan' && port.scanned) return <ScanScreen to={joinRoute(port.chain, port.scanned)} back="/join" />
  // a Safe's address alone (/join/<Safe>; the tester page's Add your Safe): its own screen on the
  // port's network, checked as an address typed on Add a Safe
  if (at && !address && isAddress(at)) return <SafeScreen chain={port.chain} safe={getAddress(at)} owner={owner} port={port} />
  if (!at || !address || !isAddress(address)) return <FindScreen port={port} />
  const chain = Number(at)
  const safe = getAddress(address)
  const of = { chain, safe, port }
  if (step === 'key') return <KeyScreen chain={chain} safe={safe} />
  if (step === 'review') return <ReviewScreen {...of} />
  if (step === 'sending') return <SendingScreen {...of} />
  if (step === 'done') return <DoneScreen {...of} owner={owner} />
  if (step === 'guide') {
    const chosen = parseGuideStep(why, extra)
    if (chosen) return <GuidePathScreen {...of} owner={owner} path={chosen.path} step={chosen.step} />
    return <GuideModalScreen {...of} owner={owner} initialMode={why === 'choose' ? 'choose' : undefined} />
  }
  if (step === 'ask') return <AskScreen chain={chain} safe={safe} owner={owner} />
  // the play page's refusals, stand-ins for the wallet's read, whatever the Safe's settings:
  // refused[/<why>], a module where none is named; a name that is none, the Safe's own
  if (step === 'refused' && !port.read) return <SafeScreen {...of} owner={owner} refused={routeRefusal(why)} />
  return <SafeScreen {...of} owner={owner} />
}

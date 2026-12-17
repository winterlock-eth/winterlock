// Adding a Safe (design/components.css, 55; Max, 17 Dec, Q206): from the switcher's "Add a Safe",
// the Safes the relayer lists with the member's Winterlock signer, or one added by its address or
// its QR code; then the Safe, its check (safe-check.tsx) and a name for the member alone; then this
// browser's own payment key for it, one key a Safe, which signs for that Safe alone: its review,
// the hold, one transaction a network, and the Safe opened on its Home. A member who isn't one of
// its signers can watch it, or ask its signers to add them (safe-ask.tsx). The play page's catalog
// (play/catalog.tsx, /join/…) shows it with sample data: nothing is signed or sent, and the
// networks answer by themselves.

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { TEXTS as MENU, renameSafe } from '../lib/account-menu'
import { namesOf, shownName } from '../lib/account-networks'
import { chooseSafe } from '../lib/current'
import { NAME_MAX } from '../lib/recipients'
import { setting } from '../lib/db'
import { checkSafeSigners } from '../lib/safe-check'
import { addSafe } from '../lib/safe-list'
import { AddrBlocks, AddrPic, Chevron, Glyph, HoldButton, NetworkMark, NetworkMarks, Progress, Screen, ScreenFoot, ShortAddr, type StepSpec, Term, go, useCopy } from '../ui'
import { keyTerms } from './key-terms'
import { type AskState, SafeField, askState, askWords } from './safe-ask'
import { type CheckState, SafeCheck } from './safe-check'
import { Who, useJoinedSafes } from './switcher'

/** A Safe the relayer lists with the member's Winterlock signer: where it is read, the networks it
 * is on, its threshold and signers, and how many of its transactions wait for the member. */
export interface FoundSafe {
  chain: number
  safe: Address
  chains: number[]
  threshold: number
  signers: number
  waits: number
}

/** The catalog's sample: the network a pasted address is read on, the Safes the relayer lists, and
 * the Safe a scanned code names. */
export interface JoinSample {
  chain: number
  found: FoundSafe[]
  scanned: Address
}

/** "A key for this Safe" in three looks, compared on the play page (Q218): A, one sentence and
 * the button, what the key can do behind a fold; B, a picture of the key bound to the Safe and one
 * sentence; C, one sentence and what it can and can't do, a line each. */
export const KEY_LOOKS = ['a', 'b', 'c'] as const
export type KeyLook = (typeof KEY_LOOKS)[number]
export const KEY_LOOK_KEY = 'join:keyLook'

/** The look this browser's setting chooses, A where none is set. */
export async function keyLook(db: IDBDatabase): Promise<KeyLook> {
  const v = await setting<string>(db, KEY_LOOK_KEY).catch(() => undefined)
  return KEY_LOOKS.includes(v as KeyLook) ? (v as KeyLook) : 'a'
}

/** B's picture (55, .key-pic): the Safe, a vault as the intro's (41), and under it this browser's
 * key on a ring in its floor, the key's bow the # in amber. Each row's characters over a string of
 * their classes: " " the heading ink, "a" the light, "m" muted. */
export const KEY_ART: [string, string][] = [
  ['.====================.', ''],
  ['||  Safe       (+)  ||', ''],
  ['||                  ||', ''],
  ["'=========o=========='", ''],
  ['          |', '          m'],
  ['        .---.', ''],
  ['        ( # )', '          a'],
  ["        '---'", ''],
  ['          |', ''],
  ['          |=', ''],
  ['          |=', ''],
]

/** Every sentence of these screens, in one place. */
export const JOIN_TEXTS = {
  title: 'Add a Safe',
  yours: 'Safes you sign for',
  yoursLead: 'The relayer lists the Safes that have your Winterlock signer. Each is checked on its network before you add it.',
  none: 'None yet. Once a Safe adds your Winterlock signer, it shows here.',
  of: (t: number, n: number) => `${t} of ${n}`,
  byAddress: 'Add by address',
  address: 'Safe address',
  scan: 'Scan a QR code',
  scanTitle: 'Scan a Safe’s code',
  scanLead: 'Hold the Safe’s QR code up to your camera.',
  camera: 'Your camera',
  scanning: 'Looking for a code',
  on: (chains: number[]) => `On ${namesOf(chains)}`,
  name: 'Name, for you',
  nameHint: 'Only you see it.',
  use: 'Use this Safe here',
  notSigner: 'You’re not one of its signers.',
  notSignerLead: 'You can watch it here, its balance and activity, but not sign for it. To sign, ask its signers to add you.',
  watch: 'Watch this Safe',
  ask: 'Ask to be added',
  keyTitle: 'A key for this Safe',
  keyLead: 'This browser makes a new payment key that signs for this Safe alone.',
  keyMore: 'What can this key do?',
  keyFacts: (chains: number[]) =>
    [
      ['Can', 'Sign this Safe’s transactions'],
      ['Can’t', 'Sign for your wallet or another Safe'],
      ['Kept', 'In this browser, encrypted with your password'],
      ['Added by', 'Your manager key', `On ${namesOf(chains)}, one transaction each`],
    ] as [string, string, string?][],
  keyCan: 'Signs this Safe’s transactions',
  keyCannot: 'Never your wallet or another Safe',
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
  askLead: 'Send the Safe’s signers your signer address. Once one of them adds it, the Safe is under “Safes you sign for” here.',
  yourAddress: 'Your signer address',
  copy: 'Copy address',
  copied: 'Copied',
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
const keyOf = (chain: number, safe: Address) => `${chain}:${safe.toLowerCase()}`

/** The route of a step of the Safe `safe` read on `chain`; its own screen where no step is given. */
export const joinRoute = (chain: number, safe: Address, step?: string) => `/join/${chain}/${safe}${step ? `/${step}` : ''}`

/** The networks the Safe is on: as the relayer listed it, else the network it was read on. */
const chainsOf = (sample: JoinSample, chain: number, safe: Address) => sample.found.find((f) => isAddressEqual(f.safe, safe))?.chains ?? [chain]

/** Puts the Safe in the member's list, with the name typed, chooses it, and opens its Home. */
async function openSafe(db: IDBDatabase, chain: number, safe: Address) {
  await addSafe(db, chain, safe)
  const name = names.get(keyOf(chain, safe))?.trim()
  if (name) await renameSafe(db, chain, safe, name)
  await chooseSafe(db, chain, safe)
  go(`/safe/${chain}/${safe}`)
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

/** Add a Safe: the Safes the relayer lists with the member's signer, not in the list yet; then one
 * by its address, or by its QR code. */
function FindScreen(props: { sample: JoinSample }) {
  const T = JOIN_TEXTS
  const joined = useJoinedSafes()
  const [draft, setDraft] = useState('')
  const found = props.sample.found.filter((f) => !joined?.some((j) => j.chain === f.chain && isAddressEqual(j.safe, f.safe)))
  return (
    <Screen title={T.title} back="/" testid="join-find">
      <section class="join" aria-label={T.title}>
        <div class="join__group" data-testid="join-yours">
          <h2 class="join__head">{T.yours}</h2>
          <p class="t-small t-muted">{T.yoursLead}</p>
          {found.length ? (
            <ul class="list">
              {found.map((f) => (
                <li key={keyOf(f.chain, f.safe)}>
                  <a class="list-row list-row--link" href={`#${joinRoute(f.chain, f.safe)}`} data-testid="join-found" data-safe={f.safe}>
                    <AddrPic address={f.safe} />
                    <span class="list-row__main">
                      <Who lines={{ name: MENU.team, chains: f.chains, said: `${namesOf(f.chains)} · ` }} address={f.safe} title="list-row__title" />
                    </span>
                    <span class="list-row__side" data-testid="join-found-threshold">
                      {T.of(f.threshold, f.signers)}
                      <Chevron />
                    </span>
                  </a>
                </li>
              ))}
            </ul>
          ) : (
            <p class="t-small t-muted" data-testid="join-none">
              {T.none}
            </p>
          )}
        </div>
        <div class="join__group" data-testid="join-by-address">
          <h2 class="join__head">{T.byAddress}</h2>
          <SafeField
            label={T.address}
            draft={draft}
            onDraft={setDraft}
            named={false}
            onCheck={(e) => {
              e.preventDefault()
              if (isAddress(draft.trim())) go(joinRoute(props.sample.chain, getAddress(draft.trim())))
            }}
          />
          <a class="btn btn--quiet" href="#/join/scan" data-testid="join-scan">
            {T.scan}
          </a>
        </div>
      </section>
    </Screen>
  )
}

/** Scan a Safe's code: the camera's stage while it looks; the catalog's stand-in finds one. */
function ScanScreen(props: { sample: JoinSample }) {
  useStandIn(joinRoute(props.sample.chain, props.sample.scanned))
  return (
    <Screen title={JOIN_TEXTS.scanTitle} back="/join" testid="join-step" data={{ step: 'scan' }}>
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

/** Why the join check refuses a Safe, in a look for the play page (Q233): A, one line; B, a title,
 * why and what to do; C, a short line with "Why?" as a tip. A and C say the module case alone.
 * Stand-ins until the wallet's join check reads them (S4). */
export interface Refusal {
  look: 'a' | 'b' | 'c'
  why: 'module' | 'guard' | 'handler' | 'version'
}

export const REFUSED_TEXTS = {
  a: 'Can’t add this Safe: it has a module, an add-on that can move funds without its signers.',
  title: 'This Safe can’t be added',
  /** B's why and what to do, by case */
  b: {
    module: ['It has a module, an add-on that can move funds without its signers. Winterlock only signs for Safes that the signers alone control.', 'To add it, remove the module in Safe’s app.'],
    guard: ['It has a guard, a contract that can block any transaction, yours too.', 'To add it, remove the guard in Safe’s app.'],
    handler: ['It checks signatures with its own handler, which could accept a signature you never made.', 'To add it, ask its signers to switch back to Safe’s standard handler.'],
    version: ['It’s older than Safe 1.4. There, your approval of a payment could be passed off as your signature on a message.', 'To use Winterlock, move the funds to a newer Safe.'],
  },
  c: 'Can’t add: this Safe has a module.',
  cWhy: 'Why?',
  cTip: 'A module can move funds without the signers, so your keys wouldn’t be what keeps them safe. Remove it in Safe’s app, then add the Safe again.',
}

/** The refusal, in place of the step that adds the Safe: a danger note (design/components.css, 1). */
function Refused(props: Refusal) {
  const T = REFUSED_TEXTS
  return (
    <div class="note note--danger" data-testid="join-refused" data-look={props.look} data-why={props.why}>
      {props.look === 'a' ? (
        <p>{T.a}</p>
      ) : props.look === 'c' ? (
        <p>
          {T.c} <Term tip={T.cTip}>{T.cWhy}</Term>
        </p>
      ) : (
        <>
          <p class="note__title">{T.title}</p>
          <p>{T.b[props.why][0]}</p>
          <p>{T.b[props.why][1]}</p>
        </>
      )}
    </div>
  )
}

/** The Safe: its address, its networks, a name for the member, its check; then, for a signer, "Use
 * this Safe here", else that they can watch it and may ask to be added; `refused`, why it can't be
 * added, once the check has read. */
function SafeScreen(props: { chain: number; safe: Address; owner: Address; sample: JoinSample; refused?: Refusal }) {
  const { chain, safe, owner } = props
  const db = useApp().env.db
  const T = JOIN_TEXTS
  const [check, setCheck] = useState<CheckState>({ kind: 'reading' })
  const [name, setName] = useState(names.get(keyOf(chain, safe)) ?? '')
  const chains = chainsOf(props.sample, chain, safe)
  const read = check.kind === 'read'
  const signer = read && check.result.signers.some((s) => isAddressEqual(s.address, owner))
  return (
    <Screen title={name.trim() || MENU.team} back="/join" steps={props.refused || (read && !signer) ? null : barAt(0)} testid="join-step" data={{ step: 'safe', signer: read ? (signer ? 'yes' : 'no') : '' }}>
      <AddrBlocks value={safe} testid="join-address" />
      <p class="net-line t-small" data-testid="join-on">
        <NetworkMarks chains={chains} />
        {T.on(chains)}
      </p>
      {read && !signer && (
        <p class="note note--pending" data-testid="join-not-signer">
          <strong>{T.notSigner}</strong> {T.notSignerLead}
        </p>
      )}
      <label class="field">
        <span class="field__label">{T.name}</span>
        <input
          class="input"
          data-testid="join-name"
          maxLength={NAME_MAX}
          placeholder={MENU.team}
          autocomplete="off"
          value={name}
          onInput={(e) => {
            const v = (e.target as HTMLInputElement).value
            names.set(keyOf(chain, safe), v)
            setName(v)
          }}
        />
        <span class="field__hint">{T.nameHint}</span>
      </label>
      <SafeCheck chain={chain} safe={safe} you={owner} onState={setCheck} />
      {props.refused ? (
        read && <Refused {...props.refused} />
      ) : check.kind !== 'failed' && (
        <ScreenFoot testid="join-foot">
          {read && !signer ? (
            <>
              <a class="btn btn--primary" href={`#${joinRoute(chain, safe, 'ask')}`} data-testid="join-ask">
                {T.ask}
              </a>
              <button type="button" class="btn btn--secondary" data-testid="join-watch" onClick={() => openSafe(db, chain, safe)}>
                {T.watch}
              </button>
            </>
          ) : signer ? (
            <a class="btn btn--primary" href={`#${joinRoute(chain, safe, 'key')}`} data-testid="join-use">
              {T.use}
            </a>
          ) : (
            <button type="button" class="btn btn--primary" data-testid="join-use" disabled>
              {T.use}
            </button>
          )}
        </ScreenFoot>
      )}
    </Screen>
  )
}

/** B's picture, its rows as spans of a class each (55, .key-pic); decoration, as the lead says it. */
function KeyPic() {
  return (
    <div class="key-pic" aria-hidden="true" data-testid="join-key-pic">
      {KEY_ART.map(([row, cls], r) => (
        <span key={r} class="key-pic__row">
          {[...row].map((ch, c) => {
            const k = cls[c]?.trim()
            return k ? (
              <span key={c} class={`g-${k}`}>
                {ch}
              </span>
            ) : (
              ch
            )
          })}
        </span>
      ))}
    </div>
  )
}

/** This browser's key for this Safe, in the look `look` or the setting's (KEY_LOOKS): one sentence
 * and what the key can do, behind a fold (A), as a picture (B) or a line each (C). */
export function KeyScreen(props: { chain: number; safe: Address; sample: JoinSample; look?: KeyLook }) {
  const T = JOIN_TEXTS
  const db = useApp().env.db
  const [chosen, setChosen] = useState<KeyLook>('a')
  useEffect(() => {
    if (!props.look) keyLook(db).then(setChosen)
  }, [])
  const look = props.look ?? chosen
  const chains = chainsOf(props.sample, props.chain, props.safe)
  const tip = keyTerms()
  const lead = (
    <p data-testid="join-key-lead" class={look === 'b' ? 'key-pic__line' : undefined}>
      {tip(T.keyLead)}
    </p>
  )
  return (
    <Screen title={T.keyTitle} back={joinRoute(props.chain, props.safe)} steps={barAt(1)} testid="join-step" data={{ step: 'key', look }}>
      {look === 'b' ? (
        <>
          <KeyPic />
          {lead}
        </>
      ) : look === 'c' ? (
        <>
          {lead}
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
        </>
      ) : (
        <>
          {lead}
          <details class="disclosure" data-testid="join-key-more">
            <summary class="disclosure__summary">{T.keyMore}</summary>
            <div class="disclosure__body">{facts(T.keyFacts(chains), 'join-key-facts', tip)}</div>
          </details>
        </>
      )}
      <ScreenFoot testid="join-foot">
        <a class="btn btn--primary" href={`#${joinRoute(props.chain, props.safe, 'review')}`} data-testid="join-next">
          {T.next}
        </a>
      </ScreenFoot>
    </Screen>
  )
}

/** The review: what changes, each network, who pays and how it is signed; then the hold. */
function ReviewScreen(props: { chain: number; safe: Address; sample: JoinSample }) {
  const T = JOIN_TEXTS
  const chains = chainsOf(props.sample, props.chain, props.safe)
  const tip = keyTerms()
  return (
    <Screen title={T.review} back={joinRoute(props.chain, props.safe, 'key')} steps={barAt(2)} testid="join-step" data={{ step: 'review' }}>
      {facts(T.changes, 'join-review', tip)}
      {netList(chains)}
      {facts([T.fee, T.signed], 'join-pays', tip)}
      <p class="t-small t-muted">{T.oneEach}</p>
      <ScreenFoot testid="join-foot">
        <HoldButton label={T.hold} testid="join-hold" onDone={() => go(joinRoute(props.chain, props.safe, 'sending'))} />
      </ScreenFoot>
    </Screen>
  )
}

/** One transaction per network on its way; the end once every one is in. */
function SendingScreen(props: { chain: number; safe: Address; sample: JoinSample }) {
  useStandIn(joinRoute(props.chain, props.safe, 'done'))
  return (
    <Screen title={JOIN_TEXTS.sending} testid="join-step" data={{ step: 'sending' }}>
      <p>{JOIN_TEXTS.oneEach}</p>
      {netList(chainsOf(props.sample, props.chain, props.safe), (i) => (i === 0 ? 'sent' : 'done'))}
    </Screen>
  )
}

/** The end: the key in place on each network, what waits for the member's signature, and the Safe
 * to open. */
function DoneScreen(props: { chain: number; safe: Address; sample: JoinSample }) {
  const db = useApp().env.db
  const T = JOIN_TEXTS
  const chains = chainsOf(props.sample, props.chain, props.safe)
  const waits = props.sample.found.find((f) => isAddressEqual(f.safe, props.safe))?.waits ?? 0
  return (
    <Screen title={T.doneTitle} testid="join-step" data={{ step: 'done' }}>
      <p data-testid="join-done">{T.doneLead(chains)}</p>
      {netList(chains, () => 'done')}
      <p class="note note--pending" data-testid="join-waits" data-n={waits}>
        {T.waits(waits)}
      </p>
      <ScreenFoot testid="join-foot">
        <button type="button" class="btn btn--primary" data-testid="join-open" onClick={() => openSafe(db, props.chain, props.safe)}>
          {T.open}
        </button>
      </ScreenFoot>
    </Screen>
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
        <button type="button" class="btn btn--secondary" data-testid="join-watch" onClick={() => openSafe(db, props.chain, props.safe)}>
          {T.watch}
        </button>
      </ScreenFoot>
    </Screen>
  )
}

/** The screen a /join/… route opens: Add a Safe; the scan; a Safe's screen and its steps. */
export function JoinPage(props: { p: string[]; owner: string; sample: JoinSample }) {
  const [, at, address, step, look, why] = props.p
  const { sample } = props
  if (at === 'scan') return <ScanScreen sample={sample} />
  if (!at || !address || !isAddress(address)) return <FindScreen sample={sample} />
  const chain = Number(at)
  const safe = getAddress(address)
  const owner = getAddress(props.owner)
  const of = { chain, safe, sample }
  if (step === 'key') return <KeyScreen {...of} />
  if (step === 'review') return <ReviewScreen {...of} />
  if (step === 'sending') return <SendingScreen {...of} />
  if (step === 'done') return <DoneScreen {...of} />
  if (step === 'ask') return <AskScreen chain={chain} safe={safe} owner={owner} />
  // Q233's looks: refused/{a, b or c}[/{guard, handler or version}]
  if (step === 'refused') return <SafeScreen {...of} owner={owner} refused={{ look: look as Refusal['look'], why: (why ?? 'module') as Refusal['why'] }} />
  return <SafeScreen {...of} owner={owner} />
}

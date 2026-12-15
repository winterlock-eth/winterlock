// Activity: one list of a Safe's transactions (design/components.css, 39). First what waits in its
// queues (lib/flows.ts, queue): To sign, what waits for this browser's signer, then Waiting, what
// waits on the other signers or to be sent, each row opening the transaction's screen here, as
// Home's waiting rows do; a group with nothing in it doesn't show. Then History: its past
// transactions and the transfers in and out of it, newest first and by day, a page at a time, from
// Safe's Transaction Service (lib/activity.ts) while it is on in Settings, each row opening the
// transaction on the chain's explorer in a new tab. Home's Activity round action leads here.
//
// A row: on the left what moved, the token's logo (lib/token-logos.ts) or its letter disc, a swap's
// two tokens trading places, else the other party's picture; the kind's icon before the words
// ("Received", "Sent", "Contract call"); the other party by name where the member's own records
// or ENS name it (lib/activity.ts, partyName), over its short address; the amount on one line,
// never broken (fitAmounts). Five looks while they are compared (lib/activity.ts, activityLook):
// the ledger, the pair, the headline, the strip and the people.

import type { ComponentChildren } from 'preact'
import { useEffect, useMemo, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import {
  type ActivityAmount,
  type ActivityEntry,
  type ActivityKind,
  type ActivityLook,
  type ActivityPage,
  type ActivitySwap,
  type PartyName,
  type PendingEntry,
  activityLook,
  byDay,
  compactUnits,
  partyEnsNames,
  partyName,
  pendingEntries,
  pendingGroups,
  readActivity,
} from '../lib/activity'
import { exactUnits, rowUnits } from '../lib/amounts'
import { ctxFor, safeState } from '../lib/chain'
import { chainById } from '../lib/chains'
import { ENS_RESOLVER } from '../lib/ens'
import { queue } from '../lib/flows'
import { hiddenHashes } from '../lib/queue-hidden'
import { splitHidden } from '../lib/queue-view'
import { addressBook } from '../lib/recipients'
import { SAFE_SERVICE_ID } from '../lib/services'
import { isSoloSafe, soloSafe } from '../lib/solo'
import { tokenLogo } from '../lib/token-logos'
import { AddrPic, Glyph, HASH_WORDS, Screen, ShortAddr, icon } from '../ui'
import { TokenMark } from './safe-shared'
import { useJoinedSafes } from './switcher'

/** The sentences of this screen, in one place for the wording read. */
export const TEXTS = {
  title: 'Activity',
  /** the list's groups: what waits for this browser's signer, what waits on others, the past */
  toSign: 'To sign',
  waiting: 'Waiting',
  history: 'History',
  /** beside the signer bands while a page is read */
  reading: 'Reading your activity',
  /** a Safe with no transaction or transfer at the service */
  empty: 'Nothing yet',
  /** Safe's service switched off in Settings, and the link there */
  off: 'You switched off Safe’s Transaction Service, where your activity comes from.',
  offLink: 'Switch it on in Settings',
  /** a network where Safe runs no Transaction Service */
  unserved: (chain: string) => `Safe’s Transaction Service doesn’t run on ${chain}, so your activity can’t be read here.`,
  /** why a page couldn't be read, and the button that asks again */
  down: 'Safe’s Transaction Service didn’t answer.',
  busy: (seconds?: number) =>
    `Safe’s Transaction Service is busy. Try again in ${!seconds ? 'a minute' : seconds <= 90 ? `${seconds} seconds` : `${Math.ceil(seconds / 60)} minutes`}.`,
  http: (code?: number) => `Safe’s Transaction Service failed${code ? ` (HTTP ${code})` : ''}.`,
  unreadable: 'Safe’s Transaction Service sent something that isn’t a list.',
  again: 'Try again',
  more: 'Show more',
  /** a transaction whose call failed, where its amount would be */
  failed: 'Failed',
  /** a transaction of the Safe's own that swapped one token for another */
  swapped: 'Swapped',
  /** between a swap's two amounts, for a screen reader, where the eye sees an arrow */
  swapFor: 'for',
  /** a waiting transaction's signatures that count */
  signed: (n: number, of: number) => `${n} of ${of} signed`,
  /** a waiting entry whose fields don't hash to the hash it is listed under */
  broken: 'Broken or forged',
  /** what a screen reader hears before an amount, where the row's title doesn't say it */
  way: { in: 'received', out: 'sent' },
  /** a token's amount, on hover: the exact amount and the token behind its symbol */
  tokenTitle: (exact: string, symbol: string, token: string) => `${exact} ${symbol}, the token at ${token}`,
  /** where the name over the other party comes from, on hover: the address book, or ENS */
  bookName: (name: string) => `${name}, from your address book`,
  ensName: (name: string) => `${name}: its ENS name, chosen by whoever controls the address`,
}

/** A row's title: what happened, or for one that waits (`waits`), what it will do. */
export function titleOf(e: Pick<ActivityEntry, 'kind' | 'change' | 'calls'> & { swap?: ActivitySwap | null; broken?: boolean }, waits = false): string {
  if (e.broken) return TEXTS.broken
  if (e.swap) return TEXTS.swapped
  switch (e.kind) {
    case 'received':
      return 'Received'
    case 'sent':
      return waits ? 'Send' : 'Sent'
    case 'signers':
      if (waits) return e.change === 'add' ? 'Add signer' : e.change === 'remove' ? 'Remove signer' : e.change === 'swap' ? 'Replace signer' : 'Change threshold'
      return e.change === 'add' ? 'Signer added' : e.change === 'remove' ? 'Signer removed' : e.change === 'swap' ? 'Signer replaced' : 'Threshold changed'
    case 'call':
      return 'Contract call'
    case 'batch':
      return `Batch of ${e.calls ?? 0}`
    case 'other':
      return e.change === 'rejection' ? 'Rejection' : e.change === 'settings' ? (waits ? 'Change settings' : 'Settings changed') : 'Transaction'
  }
}

/** A row's icon (icons.svg), before its title: in, out, a swap, a signer change, a call or anything else. */
export const iconOf = (kind: ActivityKind, swap: boolean) =>
  swap ? 'activity-swap' : kind === 'received' ? 'action-receive' : kind === 'sent' ? 'action-send' : kind === 'signers' ? 'activity-signers' : 'activity-call'

/** Characters at the row's size, and a step smaller. */
export type Room = readonly [number, number]

/**
 * Characters of DM Mono an amount keeps to one line in Chrome's 320 px side panel, at the row's
 * size and a step smaller (design/components.css, 39), for each look and place:
 *   - `short` and `long`, beside the title, after its icon (1em, 16 px) and 4 px: after
 *     "Received", "Sent" or "Send" (67 px at the title's size), and after "Contract call" (94 px)
 *     or another title of a row with an amount, 12 px before the amount;
 *   - `line`, a line of its own: a swap's (its arrow counted as 3), an amount under the first, and
 *     the headline's.
 * The words have 228 px beside the 32 px art (the ledger, the headline, the people), 220 beside the
 * pair's 40 px, 272 in the strip, which has no art but sets each token's 24 px logo and 4 px before
 * its amount. The amounts are 14 px (8.4 px a character) and 13 px a step smaller (7.8; the small
 * size, the smallest text step), the headline's 16 px (9.6) and 14 px.
 */
export const ROOM: Record<ActivityLook, { short: Room; long: Room; line: Room }> = {
  ledger: { short: [15, 16], long: [12, 13], line: [27, 29] },
  pair: { short: [14, 15], long: [11, 12], line: [26, 28] },
  headline: { short: [23, 27], long: [23, 27], line: [23, 27] },
  strip: { short: [17, 18], long: [14, 15], line: [25, 27] },
  people: { short: [15, 16], long: [12, 13], line: [27, 29] },
}

/** An amount as a row may show it. */
export interface Shown {
  a: ActivityAmount
  out: boolean
  /** the sign shows: what moved, not a swap's two, whose arrow says the way */
  signed: boolean
}

/** An amount's sign as its row shows it: "+" for what came in, "−" for what left, none on a swap's
 * line; before "< 0.000001", a no-break space, so the sign keeps its place at the amount's start,
 * apart from the "<", and never parts from it: "+ < 0.000001 ETH". */
function signOf(figure: string, out: boolean, signed: boolean): string {
  return signed ? `${out ? '−' : '+'}${figure.startsWith('<') ? ' ' : ''}` : ''
}

/** The figure of `s` as a row writes it (lib/amounts.ts, rowUnits), or in compact notation
 * (lib/activity.ts, compactUnits): what left rounded up, what came in down. */
const figureOf = (s: Shown, compact: boolean) => (compact ? compactUnits : rowUnits)(s.a.value, s.a.decimals, s.out ? 'up' : 'down')

/** An amount's text as its row shows it: the sign, the figure and the symbol. */
export function amountText(s: Shown, compact = false): string {
  const f = figureOf(s, compact)
  return `${signOf(f, s.out, s.signed)}${f}${s.a.symbol ? ` ${s.a.symbol}` : ''}`
}

/** How a row shows its amounts: at its size, a step smaller (`step`), or a step smaller in compact
 * notation (`compact`). */
export interface Fit {
  step: boolean
  compact: boolean
}

/** The posters' rule, in a row (design/components.css, 4 and 39): amounts that keep to one line in
 * `room` at the row's size stay so; past that, a step smaller; past that, a step smaller in compact
 * notation ("1.23B SHIB"). `amounts` stand one to a line, the longest deciding, or share one line
 * (`swap`: a swap's two, its arrow counted as 3 characters). A symbol too long even then is cut
 * with "…" (CSS), whole in the amount's title and for a screen reader. */
export function fitAmounts(amounts: Shown[], room: Room, swap = false): Fit {
  const each = amounts.map((s) => [...amountText(s)].length)
  const n = swap ? each.reduce((a, b) => a + b, 0) + 3 : Math.max(0, ...each)
  return n <= room[0] ? { step: false, compact: false } : { step: true, compact: n > room[1] }
}

/** The exact amount, as a screen reader hears it and the title says it. */
const exactOf = (a: ActivityAmount) => `${exactUnits(a.value, a.decimals)}${a.symbol ? ` ${a.symbol}` : ''}`

type Stop = Exclude<ActivityPage, { status: 'ok' }>

/** What waits, in its two groups. */
type Pending = { toSign: PendingEntry[]; waiting: PendingEntry[] }

export function ActivityScreen(props: { chain: number; safe: Address }) {
  const app = useApp()
  const c = chainById(props.chain)
  const [list, setList] = useState<{ entries: ActivityEntry[]; next: number | null } | null>(null)
  // why the last page asked for didn't come
  const [stop, setStop] = useState<Stop | null>(null)
  const [reading, setReading] = useState(true)
  const [pending, setPending] = useState<Pending | null>(null)
  const [look, setLook] = useState<ActivityLook>('ledger')

  async function read(offset: number) {
    setReading(true)
    setStop(null)
    let p: ActivityPage
    try {
      p = await readActivity(app.env.db, props.chain, props.safe, offset)
    } catch {
      p = { status: 'failed', reason: 'unreadable' }
    }
    setReading(false)
    if (p.status !== 'ok') return setStop(p)
    const page = p
    setList((l) => {
      const seen = new Set((l?.entries ?? []).map((e) => e.id))
      return { entries: [...(l?.entries ?? []), ...page.entries.filter((e) => !seen.has(e.id))], next: page.next }
    })
  }

  /** What waits in the Safe's queues from its nonce on, as Home reads it, without the entries
   * hidden here; nothing where it can't be read (Home says why). */
  async function readPending() {
    const admin = app.adminDevice
    try {
      if (!admin) throw new Error('no signer in this browser')
      const st = await safeState(await ctxFor(app.env.db, props.chain), props.safe)
      const q = await queue(app.env, admin, props.chain, props.safe, Number(st.nonce))
      const hidden = await hiddenHashes(app.env.db, props.chain, props.safe).catch(() => new Set<string>())
      const signer = st.owners.some((o) => isAddressEqual(o, admin.owner as Address))
      const g = pendingGroups(splitHidden(q.items, hidden).shown, Number(st.threshold), signer)
      const [toSign, waiting] = await Promise.all([pendingEntries(app.env.db, props.chain, g.toSign, Number(st.threshold)), pendingEntries(app.env.db, props.chain, g.waiting, Number(st.threshold))])
      setPending({ toSign, waiting })
    } catch {
      setPending({ toSign: [], waiting: [] })
    }
  }

  useEffect(() => {
    activityLook(app.env.db).then(setLook, () => {})
    read(0)
    readPending()
  }, [])

  const nameOf = usePartyNames(props.chain, [...(list?.entries ?? []), ...(pending?.toSign ?? []), ...(pending?.waiting ?? [])])
  const home = `/safe/${props.chain}/${props.safe}`
  const you = app.adminDevice?.owner as Address | undefined
  const groups = [
    { id: 'to-sign', label: TEXTS.toSign, rows: pending?.toSign ?? [] },
    { id: 'waiting', label: TEXTS.waiting, rows: pending?.waiting ?? [] },
  ].filter((g) => g.rows.length)
  const row = (r: RowModel) => <Row r={r} look={look} chain={props.chain} you={you} name={r.party && nameOf(r.party)} />
  const history =
    !list && reading ? (
      <p class="activity__reading" role="status" data-testid="activity-reading">
        <span class="bands bands--small bands--loading" aria-hidden="true">
          {Array.from({ length: 5 }, (_, i) => (
            <span key={i} class="band" />
          ))}
        </span>
        <span>{TEXTS.reading}…</span>
      </p>
    ) : !list ? (
      stop && <Stopped stop={stop} chain={c.name} again={() => read(0)} />
    ) : !list.entries.length && list.next === null ? (
      <p class="activity__empty" data-testid="activity-empty">
        {TEXTS.empty}
      </p>
    ) : (
      <>
        {byDay(list.entries).map((d) => (
          <section key={d.key} class="activity__day" aria-labelledby={`activity-day-${d.key}`} data-testid="activity-day">
            <h3 class="activity__date" id={`activity-day-${d.key}`}>
              {d.label}
            </h3>
            <ul class="activity__rows">
              {d.entries.map((e) => (
                <li key={e.id}>{row(pastRow(e))}</li>
              ))}
            </ul>
          </section>
        ))}
        {stop ? (
          <Stopped stop={stop} chain={c.name} again={() => read(list.next ?? 0)} />
        ) : (
          list.next !== null && (
            <div class="activity__more">
              <button
                type="button"
                class="btn btn--secondary"
                data-testid="activity-more"
                aria-busy={reading ? 'true' : undefined}
                aria-disabled={reading ? 'true' : undefined}
                onClick={() => !reading && read(list.next!)}
              >
                {TEXTS.more}
              </button>
            </div>
          )
        )}
      </>
    )
  return (
    <Screen title={TEXTS.title} back={home} testid="activity">
      <section class={`activity activity--${look}`} aria-label={TEXTS.title} data-testid="activity-list" data-look={look} data-n={list?.entries.length}>
        {groups.map((g) => (
          <section key={g.id} class="activity__group" aria-labelledby={`activity-${g.id}`} data-testid={`activity-${g.id}`} data-n={g.rows.length}>
            <h2 class="activity__heading" id={`activity-${g.id}`}>
              {g.label}
            </h2>
            <ul class="activity__rows">
              {g.rows.map((p) => (
                <li key={p.id}>{row(waitingRow(p, home))}</li>
              ))}
            </ul>
          </section>
        ))}
        <section class="activity__group" aria-labelledby="activity-history" data-testid="activity-history">
          {/* its heading only beside another group; alone, the screen's title says it */}
          <h2 class={groups.length ? 'activity__heading' : 'sr-only'} id="activity-history">
            {TEXTS.history}
          </h2>
          <div class="activity__days">{history}</div>
        </section>
      </section>
    </Screen>
  )
}

/** Why a page didn't come: Safe's service off (one line and the way to Settings), a network it
 * doesn't run on, or a failure with a way to ask again. */
function Stopped(props: { stop: Stop; chain: string; again: () => void }) {
  const s = props.stop
  if (s.status === 'off')
    return (
      <div class="activity__state" data-testid="activity-off">
        <p class="activity__note">{TEXTS.off}</p>
        <a class="more-link" href={`#/settings/${SAFE_SERVICE_ID}`} data-testid="activity-settings">
          {TEXTS.offLink}
          <span aria-hidden="true"> →</span>
        </a>
      </div>
    )
  if (s.status === 'unserved')
    return (
      <div class="activity__state" data-testid="activity-unserved">
        <p class="activity__note">{TEXTS.unserved(props.chain)}</p>
      </div>
    )
  const text = s.reason === 'down' ? TEXTS.down : s.reason === 'rate-limit' ? TEXTS.busy(s.retryAfter) : s.reason === 'http' ? TEXTS.http(s.code) : TEXTS.unreadable
  return (
    <div class="activity__state" data-testid="activity-error" data-reason={s.reason}>
      <p class="activity__error" role="alert">
        {text}
      </p>
      <button type="button" class="btn btn--secondary" data-testid="activity-again" onClick={props.again}>
        {TEXTS.again}
      </button>
    </div>
  )
}

/** The names over the other parties of `entries` (lib/activity.ts, partyName): the member's own
 * accounts on `chain` (their list of Safes, and their own Winterlock Wallet), their address book,
 * read once, and the ENS names of the parties neither names, each address read once (partyEnsNames). */
function usePartyNames(chain: number, entries: { party: Address | null }[]): (party: Address) => PartyName | null {
  const app = useApp()
  const owner = app.adminDevice?.owner
  const safes = useJoinedSafes()
  const [book, setBook] = useState<Map<string, string> | null>(null)
  const [ens, setEns] = useState<Map<string, string | null>>(new Map())
  useEffect(() => {
    addressBook(app.env.db).then(
      (b) => setBook(new Map(b.map((x) => [x.address.toLowerCase(), x.name]))),
      () => setBook(new Map()),
    )
  }, [])
  const accounts = useMemo(() => {
    const own = (safes ?? []).filter((s) => s.chain === chain)
    const wallet = owner ? soloSafe(getAddress(owner)) : null
    return wallet && !own.some((s) => isAddressEqual(s.safe, wallet)) ? [...own, { safe: wallet, solo: true }] : own
  }, [safes, chain, owner])
  const parties = [...new Set(entries.flatMap((e) => (e.party ? [e.party] : [])))]
  const key = parties.join()
  useEffect(() => {
    if (!book || !safes || !parties.length || !ENS_RESOLVER[chain]) return
    let live = true
    ctxFor(app.env.db, chain)
      .then((ctx) => partyEnsNames(ctx, parties, accounts, book))
      .then(
        (got) => live && setEns((had) => new Map([...had, ...got])),
        () => {},
      )
    return () => {
      live = false
    }
  }, [key, book, accounts])
  return (party) => partyName(party, accounts, book ?? new Map(), ens)
}

/** A row as each look lays it out: what happened, what moved and with whom, when, and where it opens. */
export interface RowModel {
  key: string
  kind: ActivityKind
  title: string
  /** what moved, each amount with its way; a swap in their place */
  amounts: Shown[]
  swap: ActivitySwap | null
  party: Address | null
  ok: boolean
  /** when it was executed, or for one that waits, its signatures */
  when: { at: number } | { signed: number; of: number }
  /** where it opens: the explorer's page in a new tab (`external`), or its screen here */
  href: string | null
  external: boolean
  /** the room its amount has beside the title (ROOM): short after "Received", "Sent" and "Send" */
  short: boolean
  hash?: string
}

/** A past entry's row. What moved: the amount its call makes or the transfer's, then in the Safe's
 * own transaction what else moved in and out of it; a swap in their place. */
export function pastRow(e: ActivityEntry): RowModel {
  const out = e.kind === 'sent' || e.kind === 'call'
  return {
    key: e.id,
    kind: e.kind,
    title: titleOf(e),
    amounts: [...(e.amount ? [{ a: e.amount, out, signed: true }] : []), ...(e.moved ?? []).map((m) => ({ a: m, out: m.way === 'out', signed: true }))],
    swap: e.swap ?? null,
    party: e.party,
    ok: e.ok,
    when: { at: e.at },
    href: e.explorer,
    external: true,
    short: e.kind === 'received' || e.kind === 'sent',
    hash: e.hash,
  }
}

/** A waiting entry's row, opening its screen here (`home`: the Safe's), as Home's waiting rows do;
 * what it would send muted after a minus. */
export function waitingRow(p: PendingEntry, home: string): RowModel {
  return {
    key: p.id,
    kind: p.kind,
    title: titleOf(p, true),
    amounts: p.amount ? [{ a: p.amount, out: true, signed: true }] : [],
    swap: null,
    party: p.party,
    ok: true,
    when: { signed: p.signed, of: p.of },
    href: `#${home}/tx/${p.id}`,
    external: false,
    short: p.kind === 'sent',
  }
}

/** One row in `look` (design/components.css, 39). On the left what moved (Art), every mark one
 * size; the kind's icon before the title, on its line, where the art doesn't hold it; the other
 * party (Party), its picture with the badge where it is the member's own Winterlock signer `you` or
 * their own Winterlock Wallet; when, or the signatures; the amounts on one line each, fitted
 * (fitAmounts), a swap's two on one line; on a failed call "Failed" in their place, as nothing
 * moved. A swap names no party.
 *   - ledger: the title and the amount on the first line, the party and the time on the second;
 *   - pair: the same, the party's picture on the token's logo and its words alone, the time at
 *     the end of their line, under the amount;
 *   - headline: the amount alone first, a size larger, then the title and the time, then the
 *     party; a row with no amount as the ledger's;
 *   - strip: no art; as the ledger, each token's logo before its amount, the party's picture before
 *     its name, its short address and the time on the same line;
 *   - people: as the ledger, the party's picture on the left in the token's place, what moved in
 *     words; a swap's two tokens, and a row with no party, as the ledger's art. */
export function Row(props: { r: RowModel; look: ActivityLook; chain: number; you?: Address; name?: PartyName | null }) {
  const { r, look } = props
  const party = r.swap ? null : r.party
  const hash = !!props.you && !!party && (isAddressEqual(party, props.you) || isSoloSafe(party, props.you))
  const token = r.swap ? null : (r.amounts[0]?.a ?? null)
  const strip = look === 'strip'
  // the art holds the party's picture where nothing moved, in the pair on the token's logo, and in
  // the people in the token's place; the strip has none
  const picInArt = !strip && !!party && (!token || look === 'pair' || look === 'people')
  // the art holds the kind's icon where it holds nothing else
  const bare = !strip && !r.swap && !token && !party
  const art = !strip && <Art chain={props.chain} swap={r.swap} token={look === 'people' && party ? null : token} party={picInArt ? party : null} hash={hash} icon={bare ? iconOf(r.kind, false) : null} />
  const title = <Title text={r.title} icon={bare ? null : iconOf(r.kind, !!r.swap)} />
  const who = (after?: ComponentChildren) => party && <Party party={party} name={props.name} hash={hash} pic={!picInArt} line={strip} after={after} />
  // the strip's tokens: each logo before its amount
  const logo = strip ? props.chain : undefined
  const when = 'at' in r.when ? <When at={r.when.at} /> : <span data-testid="activity-signed" data-n={r.when.signed}>{TEXTS.signed(r.when.signed, r.when.of)}</span>
  const room = ROOM[look]
  const failed = !r.ok && (
    <span class="state-mark state-mark--danger" data-testid="activity-failed">
      <Glyph id="state-no" />
      {TEXTS.failed}
    </span>
  )
  // what moved, as amounts: none on a swap, whose line says it, nor on a failed call
  const amounts = r.ok && !r.swap ? r.amounts : []
  const rest = amounts.slice(1)
  const titled = r.kind === 'sent' || r.kind === 'received'
  const lead = r.swap ? (
    <SwapLine swap={r.swap} fit={fitAmounts(swapShown(r.swap), room.line, true)} logo={logo} />
  ) : amounts.length ? (
    <Amount s={amounts[0]} fit={fitAmounts(amounts.slice(0, 1), look === 'headline' ? room.line : r.short ? room.short : room.long)} titled={titled} logo={logo} />
  ) : null
  const more = !!rest.length && (
    <span class="activity-row__more">
      {rest.map((s) => (
        <Amount key={`${s.out} ${s.a.token ?? 'ETH'}`} s={s} fit={fitAmounts(rest, room.line)} logo={logo} />
      ))}
    </span>
  )
  const dot = <span aria-hidden="true"> · </span>
  let main: ComponentChildren
  if (look === 'headline' && lead) {
    // the amount alone, then the title and when, then the party
    main = (
      <>
        <span class="activity-row__line activity-row__line--lead">{lead}</span>
        {more}
        <span class="activity-row__flow">
          {title}
          <span class="activity-row__meta">
            {dot}
            {when}
          </span>
        </span>
        {party && <span class="activity-row__meta">{who()}</span>}
      </>
    )
  } else if (look === 'pair' && !r.swap) {
    // the party's words alone, when at the end of their line, under the amount
    main = (
      <>
        <span class="activity-row__line">
          {title}
          {failed || lead}
        </span>
        <span class="activity-row__line activity-row__line--meta activity-row__meta">
          {who() || <span />}
          <span class="activity-row__when">{when}</span>
        </span>
        {more}
      </>
    )
  } else {
    // the title and the amount, then the party and when; a swap's line under its title and when
    main = (
      <>
        <span class="activity-row__line">
          {title}
          {r.swap ? <span class="activity-row__when activity-row__meta">{when}</span> : failed || lead}
        </span>
        {r.swap ? (
          <span class="activity-row__line activity-row__line--swap">{lead}</span>
        ) : (
          <span class="activity-row__flow activity-row__meta">
            {who(
              <>
                {dot}
                {when}
              </>,
            ) || when}
          </span>
        )}
        {more}
      </>
    )
  }
  const attrs = {
    class: 'activity-row',
    'data-kind': r.kind,
    'data-swap': r.swap ? 'true' : undefined,
    'data-ok': r.ok ? undefined : 'false',
    'data-hash': r.hash,
    'data-testid': 'activity-row',
  }
  const inner = (
    <>
      {art}
      <span class="activity-row__main">{main}</span>
    </>
  )
  return r.href ? (
    <a {...attrs} href={r.href} {...(r.external ? { target: '_blank', rel: 'noreferrer noopener' } : {})}>
      {inner}
    </a>
  ) : (
    <div {...attrs}>{inner}</div>
  )
}

/** A swap's two amounts, as its line shows them: no sign, the arrow between says which way. */
const swapShown = (s: ActivitySwap): Shown[] => [
  { a: s.out, out: true, signed: false },
  { a: s.in, out: false, signed: false },
]

/** The title's words, the kind's icon before them (`icon`, none where the art holds it). */
function Title(props: { text: string; icon: string | null }) {
  return (
    <span class="activity-row__title">
      {props.icon && (
        <svg class="activity-row__icon" aria-hidden="true" focusable="false">
          <use href={icon(props.icon)} />
        </svg>
      )}
      {props.text}
    </span>
  )
}

/** When a past entry was executed: the time of its day, under the day's heading. */
function When(props: { at: number }) {
  const d = new Date(props.at)
  return <time dateTime={d.toISOString()}>{d.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })}</time>
}

/** The other party: its 24 px picture (`pic`; the art may hold it instead) beside its name, which
 * stands over its short address, or beside its short address; `after` (" · 09:41") after the name,
 * or after the short address where it has none. On one `line` (the strip), the name, its short
 * address and `after` follow each other, wrapping between them, never inside one. */
function Party(props: { party: Address; name?: PartyName | null; hash: boolean; pic: boolean; line?: boolean; after?: ComponentChildren }) {
  const n = props.name
  const cue = props.hash && <span class="sr-only">, {HASH_WORDS}</span>
  const name = n && (
    <span class="named__name" data-testid="activity-name" data-from={n.from} title={n.from === 'book' ? TEXTS.bookName(n.name) : n.from === 'ens' ? TEXTS.ensName(n.name) : undefined}>
      {n.name}
    </span>
  )
  return (
    <span class="activity-row__party">
      {props.pic && <AddrPic address={props.party} hash={props.hash} />}
      {n && props.line ? (
        <span data-testid="activity-party" data-address={props.party}>
          {name}
          <span aria-hidden="true"> · </span>
          <ShortAddr value={props.party} />
          {cue}
          {props.after}
        </span>
      ) : n ? (
        <span class="named" data-testid="activity-party" data-address={props.party}>
          <span>
            {name}
            {props.after}
          </span>
          <span class="named__addr">
            <ShortAddr value={props.party} />
            {cue}
          </span>
        </span>
      ) : (
        <span data-testid="activity-party" data-address={props.party}>
          <ShortAddr value={props.party} />
          {cue}
          {props.after}
        </span>
      )}
    </span>
  )
}

/** What moved, on the row's left (decoration), every mark one size, the large picture's, 32 px
 * (design/components.css, 39): the token's logo or its letter disc (TokenMark), in the pair with the
 * other party's 24 px picture on its top-left corner (`party`); a swap's two, smaller, both one
 * size, diagonal in the same square, trading places; where nothing moved, or in the people, the
 * party's picture; else a ruled disc with the kind's icon (`icon`). The bottom-right corner stays
 * free for the network's mark (#195). */
function Art(props: { chain: number; swap: ActivitySwap | null; token: ActivityAmount | null; party: Address | null; hash: boolean; icon: string | null }) {
  const mark = (a: ActivityAmount) => <TokenMark symbol={a.symbol} logo={tokenLogo(props.chain, a.token)} />
  if (props.swap)
    return (
      <span class="activity-art activity-art--swap" aria-hidden="true" data-testid="activity-art" data-art="swap">
        <span class="activity-art__token activity-art__token--out">{mark(props.swap.out)}</span>
        <span class="activity-art__token activity-art__token--in">{mark(props.swap.in)}</span>
      </span>
    )
  if (props.token)
    return (
      <span class={props.party ? 'activity-art activity-art--pair' : 'activity-art'} aria-hidden="true" data-testid="activity-art" data-art={props.party ? 'pair' : 'token'}>
        {mark(props.token)}
        {props.party && <AddrPic address={props.party} hash={props.hash} class="activity-art__party" />}
      </span>
    )
  if (props.party)
    return (
      <span class="activity-art activity-art--party" aria-hidden="true" data-testid="activity-art" data-art="party">
        <AddrPic address={props.party} size={32} hash={props.hash} />
      </span>
    )
  return (
    <span class="activity-art activity-art--none" aria-hidden="true" data-testid="activity-art" data-art="none">
      <svg class="activity-art__icon" focusable="false">
        <use href={icon(props.icon ?? 'activity-call')} />
      </svg>
    </span>
  )
}

/** An amount on one line, as its row fits it (fitAmounts): what came in in the text colour after a
 * plus, what left muted after a minus; its symbol cut with "…" only where nothing else fits. The
 * eye's text is hidden from a screen reader, which hears the exact amount, after "received" or
 * "sent" unless the row's title says it (`titled`) or it is a swap's; the exact amount and the
 * token behind its symbol in its title. In the strip the token's logo or letter disc on chain
 * `logo` (lib/token-logos.ts) stands before the figure. */
export function Amount(props: { s: Shown; fit: Fit; titled?: boolean; logo?: number }) {
  const { a, out, signed } = props.s
  const f = figureOf(props.s, props.fit.compact)
  return (
    <span
      class={`activity-amount${props.fit.step ? ' activity-amount--step' : ''}${out ? ' activity-amount--out' : ''}`}
      data-testid="activity-amount"
      data-way={out ? 'out' : 'in'}
      data-value={a.value.toString()}
      data-compact={props.fit.compact ? 'true' : undefined}
      title={a.token ? TEXTS.tokenTitle(exactUnits(a.value, a.decimals), a.symbol, a.token) : exactOf(a)}
    >
      {props.logo !== undefined && (
        <span class="activity-amount__logo" aria-hidden="true">
          <TokenMark symbol={a.symbol} logo={tokenLogo(props.logo, a.token)} />
        </span>
      )}
      <span class="sr-only">
        {signed && !props.titled ? `${out ? TEXTS.way.out : TEXTS.way.in} ` : ''}
        {exactOf(a)}
      </span>
      <span class="activity-amount__figure" aria-hidden="true">
        {signOf(f, out, signed)}
        {f}
      </span>
      {a.symbol && (
        <span class="activity-amount__unit" aria-hidden="true">
          {`\u00a0${a.symbol}`}
        </span>
      )}
    </span>
  )
}

/** A swap on one line: what left, the arrow, what came in ("41.86 USDC → 0.0278 WETH"), fitted as
 * one (fitAmounts), each token's logo before its amount in the strip (`logo`, the chain); a screen
 * reader hears "41.86 USDC for 0.0278 WETH", exactly. */
export function SwapLine(props: { swap: ActivitySwap; fit: Fit; logo?: number }) {
  const [out, got] = swapShown(props.swap)
  return (
    <span class={props.fit.step ? 'activity-swap activity-swap--step' : 'activity-swap'} data-testid="activity-swap">
      <Amount s={out} fit={props.fit} logo={props.logo} />
      <svg class="activity-swap__arrow" aria-hidden="true" focusable="false">
        <use href={icon('nav-arrow')} />
      </svg>
      <span class="sr-only"> {TEXTS.swapFor} </span>
      <Amount s={got} fit={props.fit} logo={props.logo} />
    </span>
  )
}

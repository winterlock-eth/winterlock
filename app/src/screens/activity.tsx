// Activity: one list of a Safe's transactions across the networks it is on (design/components.css,
// 39; #195: all networks to see, one network to act). First what waits in its queues on each network
// (lib/activity.ts, readPendingOn): To sign, what waits for this browser's signer, then Waiting, what
// waits on the other signers or to be sent, each row opening the transaction's screen here on its
// network, as Home's waiting rows do; a group with nothing in it doesn't show. Then History: its past
// transactions and the transfers in and out of it on each network, merged newest first and by day, a
// page at a time, one request a network to Safe's Transaction Service while it is on in Settings
// (lib/activity.ts, readHistories and mergeHistory), each row opening the transaction on its chain's
// explorer in a new tab. A network whose service or queues don't answer says so on its own line, at
// the top where nothing of it is read, under the days where a later page didn't come, with "Try
// again". Home's Activity round action leads here.
//
// A row, the ledger: on the left what moved, the token's logo (lib/token-logos.ts) or its letter
// disc, a swap's two tokens trading places, else the other party's picture, and on its bottom-right
// corner the network's logo; on the first line the kind's icon and the words ("Received", "Sent",
// "Swapped", "Contract call") and at its end what moved, each amount on one line, never broken
// (fitAmounts); on the second the other party by name where the member's own records or ENS name it
// (lib/activity.ts, partyName), over its short address, and when. To sign stands in a subtle amber
// tint with the count badge after its heading.
//
// At the end of the list's first heading's line (To sign's or Waiting's where one shows, else the
// first day's; a line of its own where no heading shows), a quiet icon button opens the filter's
// menu (Filter): every network or one, every token or one, a token on its network, and "Clear the
// filter" first while it filters. The button's name says what the list shows; filtered, its mark
// says so, one of three while they are compared (lib/activity.ts, filterMark). A token's page opens
// Activity filtered to that token on its network, through its route (activityRoute).

import type { ComponentChildren } from 'preact'
import { useEffect, useId, useMemo, useRef, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { namesOf, shownName } from '../lib/account-networks'
import {
  type ActivityAmount,
  type ActivityEntry,
  type ActivityFilter,
  type ActivityKind,
  type ActivityStop,
  type ActivitySwap,
  type FilterMark,
  type NetHistory,
  type NetPending,
  NO_FILTER,
  type OnNet,
  type PartyName,
  type PendingEntry,
  type TokenChoice,
  activityNetworks,
  byDay,
  compactUnits,
  filterCount,
  filterMark,
  filtering,
  mergeHistory,
  partyEnsNames,
  partyName,
  readHistories,
  readPendingOn,
  shows,
  tokenChoices,
  withNetwork,
  withToken,
} from '../lib/activity'
import { exactUnits, rowUnits } from '../lib/amounts'
import { ctxFor } from '../lib/chain'
import { ENS_RESOLVER } from '../lib/ens'
import { addressBook } from '../lib/recipients'
import { txPage } from '../lib/send-routes'
import { SAFE_SERVICE_ID } from '../lib/services'
import { isSoloSafe, soloSafe } from '../lib/solo'
import { tokenLogo } from '../lib/token-logos'
import { AddrPic, Glyph, HASH_WORDS, NetworkMark, NetworkMarks, Screen, ShortAddr, icon } from '../ui'
import { TokenMark } from './safe-shared'
import { WaitMark, useJoinedSafes } from './switcher'
import { knownLabel, routeNetwork, routeToken } from './token'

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
  /** a network where Safe runs no Transaction Service: the only one listed, or some of them */
  unserved: (chain: string) => `Safe’s Transaction Service doesn’t run on ${chain}, so your activity can’t be read here.`,
  unservedSome: (chains: string) => `Safe’s Transaction Service doesn’t run on ${chains}, so the list leaves out what happened there.`,
  /** where the account is on several networks, the network a line is about, before it */
  onNet: (chain: string, line: string) => `${chain}: ${line}`,
  /** a network whose queues didn't answer: what waits there isn't listed */
  queueDown: 'What waits to be signed couldn’t be read.',
  /** after a row's title, for a screen reader: the network it happened on (the art's logo shows it) */
  rowOn: (chain: string) => ` on ${chain}`,
  /** the filter (#195): its menu's name, its button's name, its menu's groups and their first
   * choices, the clear first in it while it filters */
  filter: 'Filter',
  filterName: (what: string) => `Filter: ${what}`,
  filterAll: 'every network and token',
  network: 'Network',
  token: 'Token',
  allNetworks: 'All networks',
  allTokens: 'All tokens',
  clearName: 'Clear the filter',
  /** a filtered list with nothing in what is read */
  none: 'Nothing here with this filter.',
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
 * size and a step smaller (design/components.css, 39), in each place:
 *   - `short` and `long`, beside the title, after its icon (1em, 16 px) and 4 px: after
 *     "Received", "Sent", "Send" or "Swapped" (67 px at the title's size), and after "Contract
 *     call" (94 px) or another title of a row with an amount, 12 px before the amount;
 *   - `line`, a line of its own: an amount under the first.
 * The words have 228 px beside the 32 px art. The amounts are 14 px (8.4 px a character) and 13 px
 * a step smaller (7.8; the small size, the smallest text step).
 */
export const ROOM: { short: Room; long: Room; line: Room } = { short: [15, 16], long: [12, 13], line: [27, 29] }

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
 * notation ("1.23B SHIB"). `amounts` stand one to a line, the longest deciding; in a `swap` the
 * arrow before what came in, its last, counts as 3 characters. A symbol too long even then is cut
 * with "…" (CSS), whole in the amount's title and for a screen reader. */
export function fitAmounts(amounts: Shown[], room: Room, swap = false): Fit {
  const n = Math.max(0, ...amounts.map((s, i) => [...amountText(s)].length + (swap && i === amounts.length - 1 ? 3 : 0)))
  return n <= room[0] ? { step: false, compact: false } : { step: true, compact: n > room[1] }
}

/** The exact amount, as a screen reader hears it and the title says it. */
const exactOf = (a: ActivityAmount) => `${exactUnits(a.value, a.decimals)}${a.symbol ? ` ${a.symbol}` : ''}`

/** What waits, in its two groups, each row on its network. */
type Pending = { toSign: OnNet<PendingEntry>[]; waiting: OnNet<PendingEntry>[] }

/** The sentence for a page that didn't come because it failed. */
function failure(s: ActivityStop): string {
  if (s.status !== 'failed') return ''
  return s.reason === 'down' ? TEXTS.down : s.reason === 'rate-limit' ? TEXTS.busy(s.retryAfter) : s.reason === 'http' ? TEXTS.http(s.code) : TEXTS.unreadable
}

/** The filter Activity's route sets (app.tsx; lib/activity.ts, activityPage), from what follows
 * /safe/{chain}/{safe}/activity: a token, its contract or "native", on the network after it, else on
 * `chain`, as a token's page names them; nothing, or anything else, every network and token. */
export function activityRoute(rest: string[], chain: number): ActivityFilter {
  const token = rest[0] ? routeToken(rest[0]) : undefined
  return token === undefined ? NO_FILTER : withToken(NO_FILTER, { chain: routeNetwork(rest[1]) ?? chain, token })
}

/** The tokens the filter's menu offers (lib/activity.ts, tokenChoices): those `rows` moved, and the
 * one `f` chooses where none of them did yet, as a token's page's route chooses it, by the symbol the
 * app knows without asking (screens/token.tsx, knownLabel), so the chip names it before its rows are
 * read. */
export function menuTokens(rows: Parameters<typeof tokenChoices>[0], nets: number[], f: ActivityFilter): TokenChoice[] {
  const t = f.token
  const label = t && knownLabel(t.chain, t.token)
  return tokenChoices([...rows, ...(t && label ? [{ chain: t.chain, amount: { token: t.token, symbol: label.symbol, decimals: label.decimals, value: 0n } }] : [])], nets)
}

/** Activity on `safe`'s home on `chain`; `filter`, what it shows first, as its route sets it
 * (activityRoute): a token's page's Activity, that token on its network. */
export function ActivityScreen(props: { chain: number; safe: Address; filter?: ActivityFilter }) {
  const app = useApp()
  // the networks it lists, in the build's order (lib/activity.ts, activityNetworks)
  const [nets, setNets] = useState<number[] | null>(null)
  // each network's History as read so far; null while the first pages are read
  const [history, setHistory] = useState<NetHistory[] | null>(null)
  // the networks whose page is being read
  const [reading, setReading] = useState<number[]>([])
  // what waits on each network; null while it is read
  const [pending, setPending] = useState<NetPending[] | null>(null)
  const [filter, setFilter] = useState<ActivityFilter>(props.filter ?? NO_FILTER)
  const [mark, setMark] = useState<FilterMark>('dot')
  // set by a choice in the filter's menu, so the button takes focus back wherever it stands next
  const refocus = useRef(false)

  /** A page of each network in `chains`: the first, or the next (readHistories). */
  async function readPages(chains: number[], had: NetHistory[]) {
    if (!chains.length) return
    setReading(chains)
    const got = await readHistories(app.env.db, props.safe, chains, had)
    setReading([])
    setHistory((h) => (h ? h.map((n) => (chains.includes(n.chain) ? (got.find((g) => g.chain === n.chain) ?? n) : n)) : got))
  }

  /** What waits on each network in `chains`, in place of what was read there. */
  async function readQueues(chains: number[], order: number[]) {
    const got = await Promise.all(chains.map((c) => readPendingOn(app.env, app.adminDevice ?? null, c, props.safe)))
    setPending((p) => [...(p ?? []).filter((x) => !chains.includes(x.chain)), ...got].sort((a, b) => order.indexOf(a.chain) - order.indexOf(b.chain)))
  }

  useEffect(() => {
    filterMark(app.env.db).then(setMark, () => {})
    let live = true
    const owner = app.adminDevice ? getAddress(app.adminDevice.owner) : null
    activityNetworks(app.env.db, props.chain, props.safe, owner)
      .catch(() => [props.chain])
      .then((on) => {
        if (!live) return
        setNets(on)
        readPages(on, [])
        readQueues(on, on)
      })
    return () => {
      live = false
    }
  }, [])

  const order = nets ?? [props.chain]
  const several = order.length > 1
  const merged = history ? mergeHistory(history, filter) : null
  const ready = (pending ?? []).flatMap((p) => ('failed' in p ? [] : [p]))
  const onNet = <T,>(chain: number, rows: T[]) => rows.map((r) => ({ ...r, chain }))
  const all: Pending = { toSign: ready.flatMap((p) => onNet(p.chain, p.toSign)), waiting: ready.flatMap((p) => onNet(p.chain, p.waiting)) }
  const shown: Pending = { toSign: all.toSign.filter((e) => shows(e, filter)), waiting: all.waiting.filter((e) => shows(e, filter)) }
  // the tokens the menu offers: those every row read moved, on the network chosen
  const loaded = (history ?? []).flatMap((n) => onNet(n.chain, n.entries))
  const tokens = menuTokens([...all.toSign, ...all.waiting, ...loaded], order, filter)
  const nameOf = usePartyNames(props.chain, [...loaded, ...all.toSign, ...all.waiting])
  const home = `/safe/${props.chain}/${props.safe}`
  const you = app.adminDevice?.owner as Address | undefined
  const groups = [
    { id: 'to-sign' as const, rows: shown.toSign },
    { id: 'waiting' as const, rows: shown.waiting },
  ].filter((g) => g.rows.length)
  const row = (r: RowModel, chain: number) => <Row r={r} chain={chain} you={you} name={r.party && nameOf(r.party, chain)} />

  // what didn't come: the service off (every network), networks it doesn't run on, networks whose
  // first page or a later one didn't come, networks whose queues didn't answer
  const stops = history ?? []
  const off = stops.find((n) => n.stop?.status === 'off')?.stop ?? null
  const unserved = stops.filter((n) => n.stop?.status === 'unserved').map((n) => n.chain)
  const failedFirst = stops.filter((n) => n.stop?.status === 'failed' && !n.entries.length)
  const failedLater = stops.filter((n) => n.stop?.status === 'failed' && n.entries.length)
  const queuesDown = (pending ?? []).filter((p) => 'failed' in p).map((p) => p.chain)
  const line = (chain: number, text: string) => (several ? TEXTS.onNet(shownName(chain), text) : text)
  const again = (failed: NetHistory[], queues: number[]) => () => {
    readPages(
      failed.map((n) => n.chain),
      history ?? [],
    )
    if (queues.length) readQueues(queues, order)
  }
  const top = (
    <Away
      testid="activity-away"
      lines={[
        ...failedFirst.map((n) => ({ chain: n.chain, text: line(n.chain, failure(n.stop!)), error: true })),
        ...queuesDown.map((c) => ({ chain: c, text: line(c, TEXTS.queueDown), error: true })),
        ...(unserved.length && unserved.length < stops.length ? [{ chains: unserved, text: TEXTS.unservedSome(namesOf(unserved)), error: false }] : []),
      ]}
      again={failedFirst.length || queuesDown.length ? again(failedFirst, queuesDown) : null}
      busy={reading.length > 0}
    />
  )
  const shownIn = (n: NetHistory) => filter.chain === null || n.chain === filter.chain
  const foot = <Away testid="activity-away-later" lines={failedLater.filter(shownIn).map((n) => ({ chain: n.chain, text: line(n.chain, failure(n.stop!)), error: true }))} again={again(failedLater, [])} busy={reading.length > 0} />
  const answered = stops.every((n) => !n.stop || n.stop.status === 'unserved')
  // the filter, where there is a choice, at the end of the list's first heading's line: To sign's or
  // Waiting's where one shows, else the first day's; a line of its own where no heading shows
  const offered = several || tokens.length > 1 || filtering(filter)
  const filterButton = offered ? <Filter nets={order} tokens={tokens} filter={filter} set={setFilter} mark={mark} refocus={refocus} /> : null
  const dated = !!merged && !off && unserved.length !== stops.length && merged.entries.length > 0
  const filterOn = groups.length ? 'group' : dated ? 'day' : 'alone'
  const historyPart = !merged ? (
    <p class="activity__reading" role="status" data-testid="activity-reading">
      <span class="bands bands--small bands--loading" aria-hidden="true">
        {Array.from({ length: 5 }, (_, i) => (
          <span key={i} class="band" />
        ))}
      </span>
      <span>{TEXTS.reading}…</span>
    </p>
  ) : off ? (
    <Stopped stop={off} chain={shownName(props.chain)} />
  ) : unserved.length === stops.length ? (
    <Stopped stop={{ status: 'unserved' }} chain={namesOf(unserved)} />
  ) : (
    <>
      {merged.entries.length
        ? byDay(merged.entries).map((d, i) => (
            <section key={d.key} class="activity__day" aria-labelledby={`activity-day-${d.key}`} data-testid="activity-day">
              <Head filter={!i && filterOn === 'day' ? filterButton : null}>
                <h3 class="activity__date" id={`activity-day-${d.key}`}>
                  {d.label}
                </h3>
              </Head>
              <ul class="activity__rows">
                {d.entries.map((e) => (
                  <li key={`${e.chain}:${e.id}`}>{row(pastRow(e), e.chain)}</li>
                ))}
              </ul>
            </section>
          ))
        : filtering(filter)
          ? !groups.length && (
              <p class="activity__note" data-testid="activity-none">
                {TEXTS.none}
              </p>
            )
          : answered &&
            !merged.more.length && (
              <p class="activity__empty" data-testid="activity-empty">
                {TEXTS.empty}
              </p>
            )}
      {foot}
      {!!merged.more.length && (
        <div class="activity__more">
          <button
            type="button"
            class="btn btn--secondary"
            data-testid="activity-more"
            data-chains={merged.more.join(' ')}
            aria-busy={reading.length ? 'true' : undefined}
            aria-disabled={reading.length ? 'true' : undefined}
            onClick={() => !reading.length && readPages(merged.more, history ?? [])}
          >
            {TEXTS.more}
          </button>
        </div>
      )}
    </>
  )
  return (
    <Screen title={TEXTS.title} back={home} testid="activity">
      <section class="activity" aria-label={TEXTS.title} data-testid="activity-list" data-n={merged?.entries.length} data-chains={order.join(' ')}>
        {filterButton && filterOn === 'alone' && <div class="activity__head">{filterButton}</div>}
        {top}
        {groups.map((g, i) => (
          <PendingGroup key={g.id} id={g.id} n={g.rows.length} filter={!i ? filterButton : null}>
            {g.rows.map((p) => (
              <li key={`${p.chain}:${p.id}`}>{row(waitingRow(p, props.safe, props.chain), p.chain)}</li>
            ))}
          </PendingGroup>
        ))}
        <section class="activity__group" aria-labelledby="activity-history" data-testid="activity-history">
          {/* its heading only beside another group; alone, the screen's title says it */}
          <h2 class={groups.length ? 'activity__heading' : 'sr-only'} id="activity-history">
            {TEXTS.history}
          </h2>
          <div class="activity__days">{historyPart}</div>
        </section>
      </section>
    </Screen>
  )
}

/** A group of what waits under its heading, its `n` rows the children: To sign in its subtle amber
 * tint edge to edge, the count badge after its heading, as on Home's Activity (WaitMark); Waiting as
 * it is. `filter`, at the end of the heading's line where the group is the list's first. */
export function PendingGroup(props: { id: 'to-sign' | 'waiting'; n: number; filter?: ComponentChildren; children: ComponentChildren }) {
  const sign = props.id === 'to-sign'
  return (
    <section class={sign ? 'activity__group activity__group--to-sign' : 'activity__group'} aria-labelledby={`activity-${props.id}`} data-testid={`activity-${props.id}`} data-n={props.n}>
      <Head filter={props.filter}>
        <h2 class="activity__heading" id={`activity-${props.id}`}>
          {sign ? TEXTS.toSign : TEXTS.waiting}
          {sign && <WaitMark n={props.n} />}
        </h2>
      </Head>
      <ul class="activity__rows">{props.children}</ul>
    </section>
  )
}

/** A heading (`children`) and, where it is the list's first, the filter at the end of its line
 * (design/components.css, 39, .activity__head). */
export function Head(props: { filter?: ComponentChildren; children: ComponentChildren }) {
  return props.filter ? (
    <div class="activity__head">
      {props.children}
      {props.filter}
    </div>
  ) : (
    <>{props.children}</>
  )
}

/** Where the whole list can't be read here: Safe's service off (one line and the way to Settings),
 * or a network it doesn't run on. */
function Stopped(props: { stop: ActivityStop; chain: string }) {
  if (props.stop.status === 'off')
    return (
      <div class="activity__state" data-testid="activity-off">
        <p class="activity__note">{TEXTS.off}</p>
        <a class="more-link" href={`#/settings/${SAFE_SERVICE_ID}`} data-testid="activity-settings">
          {TEXTS.offLink}
          <span aria-hidden="true"> →</span>
        </a>
      </div>
    )
  return (
    <div class="activity__state" data-testid="activity-unserved">
      <p class="activity__note">{TEXTS.unserved(props.chain)}</p>
    </div>
  )
}

/** A line about a network: its logo (or several networks' stacked) and its sentence, in the danger
 * text where something didn't answer. */
export interface AwayLine {
  chain?: number
  chains?: number[]
  text: string
  error: boolean
}

/** What didn't come, a line a network (design/components.css, 39, .activity__on), and "Try again"
 * where asking again may bring it (`again`); nothing where nothing is missing. */
export function Away(props: { lines: AwayLine[]; again: (() => void) | null; busy: boolean; testid: string }) {
  if (!props.lines.length) return null
  return (
    <div class="activity__state" data-testid={props.testid}>
      {props.lines.map((l) => (
        <p
          key={`${l.chain ?? l.chains?.join(' ')} ${l.text}`}
          class={`${l.error ? 'activity__error' : 'activity__note'} activity__on`}
          role={l.error ? 'alert' : undefined}
          data-testid={l.error ? 'activity-error' : 'activity-unserved'}
          data-chain={l.chain ?? l.chains?.join(' ')}
        >
          {l.chain !== undefined ? <NetworkMark chain={l.chain} /> : <NetworkMarks chains={l.chains ?? []} />}
          <span>{l.text}</span>
        </p>
      ))}
      {props.again && (
        <button type="button" class="btn btn--secondary" data-testid="activity-again" aria-busy={props.busy ? 'true' : undefined} aria-disabled={props.busy ? 'true' : undefined} onClick={() => !props.busy && props.again!()}>
          {TEXTS.again}
        </button>
      )}
    </div>
  )
}

/** The filter's words: the network chosen and the token chosen, by name and symbol; "every network
 * and token" where none is chosen. The button's name for a screen reader and its tip. */
export function filterWords(f: ActivityFilter, tokens: TokenChoice[]): { parts: string[]; name: string } {
  const t = f.token && tokens.find((c) => c.chain === f.token!.chain && (c.token === null || f.token!.token === null ? c.token === f.token!.token : isAddressEqual(c.token, f.token!.token)))
  const parts = [...(f.chain !== null ? [shownName(f.chain)] : []), ...(t ? [t.symbol] : [])]
  return { parts, name: TEXTS.filterName(parts.length ? parts.join(', ') : TEXTS.filterAll) }
}

/** A choice of the filter's menu. */
interface FilterChoice {
  key: string
  checked: boolean
  pick: ActivityFilter
  art?: ComponentChildren
  text: string
  /** the network's name after a token's symbol, muted, where the menu lists several networks' */
  meta?: string
  title?: string
}

/** The filter's choices: every network or one (where it lists several), then every token or one
 * on the network chosen, each a token on a network. */
export function filterChoices(nets: number[], tokens: TokenChoice[], f: ActivityFilter): { network: FilterChoice[]; token: FilterChoice[] } {
  const network: FilterChoice[] =
    nets.length > 1
      ? [
          { key: 'all', checked: f.chain === null, pick: withNetwork(f, null), text: TEXTS.allNetworks },
          ...nets.map((c) => ({ key: String(c), checked: f.chain === c, pick: withNetwork(f, c), art: <NetworkMark chain={c} size={24} />, text: shownName(c) })),
        ]
      : []
  const on = tokens.filter((t) => f.chain === null || t.chain === f.chain)
  const many = nets.length > 1 && f.chain === null
  const same = (t: TokenChoice) => !!f.token && f.token.chain === t.chain && (t.token === null || f.token.token === null ? t.token === f.token.token : isAddressEqual(t.token, f.token.token))
  const token: FilterChoice[] = on.length
    ? [
        { key: 'all', checked: !f.token, pick: withToken(f, null), text: TEXTS.allTokens },
        ...on.map((t) => ({
          key: `${t.chain}:${t.token ?? 'eth'}`,
          checked: same(t),
          pick: withToken(f, { chain: t.chain, token: t.token }),
          art: (
            <span class="activity-filter__token" aria-hidden="true">
              <TokenMark symbol={t.symbol} logo={tokenLogo(t.chain, t.token)} />
            </span>
          ),
          text: t.symbol,
          meta: many ? shownName(t.chain) : undefined,
          title: t.token ? `${t.symbol}, the token at ${t.token}` : undefined,
        })),
      ]
    : []
  return { network, token }
}

/** The filter (design/components.css, 39): a quiet icon button that opens a menu of choices
 * (design/components.css, 44), every network or one and every token or one, each a menuitemradio,
 * the chosen one checked, and while it filters "Clear the filter" first; choosing closes it
 * (FilterView). The menu keeps a menu's keys: open, focus on the choice made; the arrow keys, Home
 * and End move round its items; Escape, Tab, a tap outside or a choice close it, focus back on the
 * button but for Tab. A choice may move the button to another heading's line (it stands on the
 * list's first), so `refocus` asks the button, wherever it stands next, to take focus back. */
export function Filter(props: { nets: number[]; tokens: TokenChoice[]; filter: ActivityFilter; set: (f: ActivityFilter) => void; mark: FilterMark; refocus: { current: boolean } }) {
  const [open, setOpen] = useState(false)
  const id = useId()
  const button = useRef<HTMLButtonElement>(null)
  const box = useRef<HTMLDivElement>(null)
  const items = () => [...(box.current?.querySelectorAll<HTMLElement>('[role^="menuitem"]') ?? [])]
  useEffect(() => {
    if (!props.refocus.current) return
    props.refocus.current = false
    button.current?.focus()
  })
  useEffect(() => {
    if (!open) return
    const all = items()
    ;(all.find((i) => i.getAttribute('aria-checked') === 'true') ?? all[0])?.focus()
    const away = (e: PointerEvent) => {
      const t = e.target as Node | null
      if (t && !button.current?.contains(t) && !box.current?.contains(t)) setOpen(false)
    }
    document.addEventListener('pointerdown', away)
    return () => document.removeEventListener('pointerdown', away)
  }, [open])
  const close = (focus: boolean) => {
    setOpen(false)
    if (focus) button.current?.focus()
  }
  const keys = (e: KeyboardEvent) => {
    const all = items()
    const at = all.indexOf(document.activeElement as HTMLElement)
    const to = (i: number) => {
      e.preventDefault()
      all[(i + all.length) % all.length]?.focus()
    }
    if (e.key === 'Escape') {
      e.preventDefault()
      close(true)
    } else if (e.key === 'ArrowDown') to(at + 1)
    else if (e.key === 'ArrowUp') to(at < 0 ? -1 : at - 1)
    else if (e.key === 'Home') to(0)
    else if (e.key === 'End') to(-1)
    else if (e.key === 'Tab') close(false)
  }
  return (
    <FilterView
      {...props}
      open={open}
      id={id}
      button={button}
      box={box}
      keys={keys}
      toggle={() => setOpen(!open)}
      pick={(f) => {
        close(true)
        props.refocus.current = true
        props.set(f)
      }}
    />
  )
}

/** The filter as it stands (Filter keeps whether its menu is open): the button, the funnel, named by
 * what the list shows (filterWords) and, while it filters, marked as `mark` says (a dot, inverted,
 * or how many of the menu's groups filter, filterCount); the menu while `open`: "Clear the filter"
 * first while it filters, one tap back to everything, then the choices (filterChoices). */
export function FilterView(props: {
  nets: number[]
  tokens: TokenChoice[]
  filter: ActivityFilter
  set: (f: ActivityFilter) => void
  mark: FilterMark
  open: boolean
  id?: string
  button?: { current: HTMLButtonElement | null }
  box?: { current: HTMLDivElement | null }
  keys?: (e: KeyboardEvent) => void
  toggle?: () => void
  pick?: (f: ActivityFilter) => void
}) {
  const pick = props.pick ?? props.set
  const words = filterWords(props.filter, props.tokens)
  const choices = filterChoices(props.nets, props.tokens, props.filter)
  const on = filtering(props.filter)
  const group = (label: string, list: FilterChoice[], testid: string) =>
    !!list.length && (
      <li role="none">
        <ul class="menu__group" role="group" aria-label={label} data-testid={testid}>
          <li role="presentation" class="menu__label" aria-hidden="true">
            {label}
          </li>
          {list.map((c) => (
            <li role="none" key={c.key}>
              <button
                type="button"
                class="menu__item menu__item--choice"
                role="menuitemradio"
                aria-checked={c.checked ? 'true' : 'false'}
                tabIndex={-1}
                title={c.title}
                data-testid="activity-filter-choice"
                data-key={c.key}
                onClick={() => pick(c.pick)}
              >
                {c.art}
                <span>{c.text}</span>
                {c.meta && <span class="menu__meta">{c.meta}</span>}
                {c.checked && (
                  <svg class="menu__check" aria-hidden="true" focusable="false">
                    <use href={icon('state-yes')} />
                  </svg>
                )}
              </button>
            </li>
          ))}
        </ul>
      </li>
    )
  return (
    <span class="menu-anchor activity__filter" data-testid="activity-filter">
      <button
        ref={props.button}
        type="button"
        class={on ? `activity-filter activity-filter--${props.mark}` : 'activity-filter'}
        aria-haspopup="menu"
        aria-expanded={props.open}
        aria-controls={props.open ? props.id : undefined}
        aria-label={words.name}
        title={words.name}
        data-testid="activity-filter-button"
        data-filtered={on ? 'true' : undefined}
        data-mark={on ? props.mark : undefined}
        onClick={props.toggle}
        onKeyDown={(e) => {
          if (e.key === 'ArrowDown' && !props.open) {
            e.preventDefault()
            props.toggle?.()
          }
        }}
      >
        <svg class="activity-filter__icon" aria-hidden="true" focusable="false">
          <use href={icon('activity-filter')} />
        </svg>
        {on && props.mark === 'count' && (
          <span class="activity-filter__count" aria-hidden="true" data-testid="activity-filter-count">
            {filterCount(props.nets, props.filter)}
          </span>
        )}
      </button>
      {props.open && (
        <div class="menu menu--wide menu--scroll" ref={props.box} onKeyDown={props.keys} data-testid="activity-filter-menu">
          <ul class="menu__list" role="menu" id={props.id} aria-label={TEXTS.filter}>
            {on && (
              <>
                <li role="none">
                  <button type="button" class="menu__item activity-filter__clear" role="menuitem" tabIndex={-1} data-testid="activity-filter-clear" onClick={() => pick(NO_FILTER)}>
                    <svg class="activity-filter__clear-icon" aria-hidden="true" focusable="false">
                      <use href={icon('nav-close')} />
                    </svg>
                    {TEXTS.clearName}
                  </button>
                </li>
                <li role="separator" class="menu__rule" />
              </>
            )}
            {group(TEXTS.network, choices.network, 'activity-filter-networks')}
            {!!choices.network.length && !!choices.token.length && <li role="separator" class="menu__rule" />}
            {group(TEXTS.token, choices.token, 'activity-filter-tokens')}
          </ul>
        </div>
      )}
    </span>
  )
}

/** The names over the other parties of `entries` (lib/activity.ts, partyName): the member's own
 * accounts on each row's network (their list of Safes there, and their own Winterlock Wallet), their
 * address book, read once, and the ENS names of the parties neither names, each address read once
 * on `chain`, the network the screen opened on (partyEnsNames). */
function usePartyNames(chain: number, entries: { party: Address | null }[]): (party: Address, on: number) => PartyName | null {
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
  const accountsOn = useMemo(() => {
    const wallet = owner ? soloSafe(getAddress(owner)) : null
    return (on: number) => {
      const own = (safes ?? []).filter((s) => s.chain === on)
      return wallet && !own.some((s) => isAddressEqual(s.safe, wallet)) ? [...own, { safe: wallet, solo: true }] : own
    }
  }, [safes, owner])
  const parties = [...new Set(entries.flatMap((e) => (e.party ? [e.party] : [])))]
  const key = parties.join()
  useEffect(() => {
    if (!book || !safes || !parties.length || !ENS_RESOLVER[chain]) return
    let live = true
    ctxFor(app.env.db, chain)
      .then((ctx) => partyEnsNames(ctx, parties, accountsOn(chain), book))
      .then(
        (got) => live && setEns((had) => new Map([...had, ...got])),
        () => {},
      )
    return () => {
      live = false
    }
  }, [key, book, accountsOn])
  return (party, on) => partyName(party, accountsOn(on), book ?? new Map(), ens)
}

/** A row as Row lays it out: what happened, what moved and with whom, when, and where it opens. */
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

/** A waiting entry's row, opening its screen on its network, as Home's waiting rows do, with `home`
 * after it where that is another: the network the account's Home acts on, so its way back leads to
 * that Home (lib/send-routes.ts, txPage; #195); what it would send muted after a minus. */
export function waitingRow(p: OnNet<PendingEntry>, safe: Address, home: number): RowModel {
  return {
    key: p.id,
    kind: p.kind,
    title: titleOf(p, true),
    amounts: p.amount ? [{ a: p.amount, out: true, signed: true }] : [],
    swap: null,
    party: p.party,
    ok: true,
    when: { signed: p.signed, of: p.of },
    href: `#${txPage(p.chain, safe, p.id, home)}`,
    external: false,
    short: p.kind === 'sent',
  }
}

/** One row (design/components.css, 39). On the left what moved (Art), every mark one size, the
 * logo of the network it happened on (`chain`) at its bottom-right corner, the network's name after
 * the title for a screen reader; the kind's icon before the title, on its line, where the art doesn't
 * hold it. The first line: the
 * title and at its end what moved, the amount fitted (fitAmounts), or a swap's what left; on a
 * failed call "Failed" in its place, as nothing moved. The second: the other party (Party), its
 * picture with the badge where it is the member's own Winterlock signer `you` or their own
 * Winterlock Wallet, then when, or the signatures; a swap names no party, so when alone, and at the
 * line's end the arrow and what came in, under what left. So every row has its time in one place,
 * the second line's words. What else moved follows, one amount to a line. */
export function Row(props: { r: RowModel; chain: number; you?: Address; name?: PartyName | null }) {
  const { r } = props
  const party = r.swap ? null : r.party
  const hash = !!props.you && !!party && (isAddressEqual(party, props.you) || isSoloSafe(party, props.you))
  const token = r.swap ? null : (r.amounts[0]?.a ?? null)
  // the art holds the party's picture where nothing moved, the kind's icon where it holds nothing else
  const picInArt = !!party && !token
  const bare = !r.swap && !token && !party
  const art = <Art chain={props.chain} swap={r.swap} token={token} party={picInArt ? party : null} hash={hash} icon={bare ? iconOf(r.kind, false) : null} />
  const title = <Title text={r.title} icon={bare ? null : iconOf(r.kind, !!r.swap)} />
  const when = 'at' in r.when ? <When at={r.when.at} /> : <span data-testid="activity-signed" data-n={r.when.signed}>{TEXTS.signed(r.when.signed, r.when.of)}</span>
  const failed = !r.ok && (
    <span class="state-mark state-mark--danger" data-testid="activity-failed">
      <Glyph id="state-no" />
      {TEXTS.failed}
    </span>
  )
  // what moved, as amounts: none on a swap, whose two stand as a swap, nor on a failed call
  const amounts = r.ok && !r.swap ? r.amounts : []
  const rest = amounts.slice(1)
  const titled = r.kind === 'sent' || r.kind === 'received'
  // a swap's two one size, what left beside "Swapped" deciding, the arrow before what came in
  const swapFit = r.swap && fitAmounts(swapShown(r.swap), ROOM.short, true)
  const lead =
    r.swap && swapFit ? (
      <SwapPart swap={r.swap} fit={swapFit} part="out" />
    ) : amounts.length ? (
      <Amount s={amounts[0]} fit={fitAmounts(amounts.slice(0, 1), r.short ? ROOM.short : ROOM.long)} titled={titled} />
    ) : null
  const more = !!rest.length && (
    <span class="activity-row__more">
      {rest.map((s) => (
        <Amount key={`${s.out} ${s.a.token ?? 'ETH'}`} s={s} fit={fitAmounts(rest, ROOM.line)} />
      ))}
    </span>
  )
  // the second line's words: the party and when, or when alone
  const meta = (
    <span class="activity-row__flow activity-row__meta">
      {(party && (
        <Party
          party={party}
          name={props.name}
          hash={hash}
          pic={!picInArt}
          after={
            <>
              <span aria-hidden="true"> · </span>
              {when}
            </>
          }
        />
      )) ||
        when}
    </span>
  )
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
      <span class="activity-row__main">
        <span class="activity-row__line">
          {title}
          <span class="sr-only">{TEXTS.rowOn(shownName(props.chain))}</span>
          {failed || lead}
        </span>
        {r.swap && swapFit ? (
          <span class="activity-row__line">
            {meta}
            <SwapPart swap={r.swap} fit={swapFit} part="in" />
          </span>
        ) : (
          meta
        )}
        {more}
      </span>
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

/** A swap's two amounts, as a row shows them: no sign, the arrow says which way. */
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
 * or after the short address where it has none. */
function Party(props: { party: Address; name?: PartyName | null; hash: boolean; pic: boolean; after?: ComponentChildren }) {
  const n = props.name
  const cue = props.hash && <span class="sr-only">, {HASH_WORDS}</span>
  return (
    <span class="activity-row__party">
      {props.pic && <AddrPic address={props.party} hash={props.hash} />}
      {n ? (
        <span class="named" data-testid="activity-party" data-address={props.party}>
          <span>
            <span class="named__name" data-testid="activity-name" data-from={n.from} title={n.from === 'book' ? TEXTS.bookName(n.name) : n.from === 'ens' ? TEXTS.ensName(n.name) : undefined}>
              {n.name}
            </span>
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
 * (design/components.css, 39): the token's logo or its letter disc (TokenMark); a swap's two,
 * smaller, both one size, diagonal in the same square, trading places; where nothing moved, the
 * party's picture; else a ruled disc with the kind's icon (`icon`). On its bottom-right corner the
 * logo of the network it happened on (`chain`; #195), over a swap's token that came in. */
function Art(props: { chain: number; swap: ActivitySwap | null; token: ActivityAmount | null; party: Address | null; hash: boolean; icon: string | null }) {
  const mark = (a: ActivityAmount) => <TokenMark symbol={a.symbol} logo={tokenLogo(props.chain, a.token)} />
  const net = <NetworkMark chain={props.chain} class="activity-art__net" />
  if (props.swap)
    return (
      <span class="activity-art activity-art--swap" aria-hidden="true" data-testid="activity-art" data-art="swap">
        <span class="activity-art__token activity-art__token--out">{mark(props.swap.out)}</span>
        <span class="activity-art__token activity-art__token--in">{mark(props.swap.in)}</span>
        {net}
      </span>
    )
  if (props.token)
    return (
      <span class="activity-art" aria-hidden="true" data-testid="activity-art" data-art="token">
        {mark(props.token)}
        {net}
      </span>
    )
  if (props.party)
    return (
      <span class="activity-art activity-art--party" aria-hidden="true" data-testid="activity-art" data-art="party">
        <AddrPic address={props.party} size={32} hash={props.hash} />
        {net}
      </span>
    )
  return (
    <span class="activity-art activity-art--none" aria-hidden="true" data-testid="activity-art" data-art="none">
      <svg class="activity-art__icon" focusable="false">
        <use href={icon(props.icon ?? 'activity-call')} />
      </svg>
      {net}
    </span>
  )
}

/** An amount on one line, as its row fits it (fitAmounts): what came in in the text colour after a
 * plus, what left muted after a minus; its symbol cut with "…" only where nothing else fits. The
 * eye's text is hidden from a screen reader, which hears the exact amount, after "received" or
 * "sent" unless the row's title says it (`titled`) or it is a swap's; the exact amount and the
 * token behind its symbol in its title. */
export function Amount(props: { s: Shown; fit: Fit; titled?: boolean }) {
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
          {` ${a.symbol}`}
        </span>
      )}
    </span>
  )
}

/** A swap where a row's amount goes, its two fitted as one (fitAmounts), no signs: what left at the
 * end of the title's line (`part` 'out'), and under it, at the end of the second line, the arrow
 * and what came in ('in'): "41.86 USDC" over "→ 0.0278 WETH". A screen reader hears both on the
 * title's line, "41.86 USDC for 0.0278 WETH", exactly; the second line's part is for the eye. */
export function SwapPart(props: { swap: ActivitySwap; fit: Fit; part: 'out' | 'in' }) {
  const [out, got] = swapShown(props.swap)
  const cls = props.fit.step ? 'activity-swap activity-swap--step' : 'activity-swap'
  return props.part === 'out' ? (
    <span class={cls} data-testid="activity-swap" data-part="out">
      <Amount s={out} fit={props.fit} />
      <span class="sr-only">
        {' '}
        {TEXTS.swapFor} {exactOf(got.a)}
      </span>
    </span>
  ) : (
    <span class={cls} aria-hidden="true" data-testid="activity-swap" data-part="in">
      <svg class="activity-swap__arrow" aria-hidden="true" focusable="false">
        <use href={icon('nav-arrow')} />
      </svg>
      <Amount s={got} fit={props.fit} />
    </span>
  )
}

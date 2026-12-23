// A transaction's details, opened from a row of Activity's History (screens/activity.tsx; design/
// components.css, 52): what it did, whether it went through, when, on which account and network,
// with whom, what it cost, and its hash with its page on the network's explorer, "View on
// Etherscan" (Arbiscan, Basescan), in a new tab. A plain list (A, picked in Q162): the head (the
// kind's icon and title, the amount, its value today) over the facts.
//
// What it reads: the entry as Activity's list read it this session (lib/activity.ts, entryOf; read
// afresh only where the screen opens on its own, a reload); the prices Home and Activity keep
// (lib/prices.ts, quotesFor), for the values in dollars, today's; the names Activity gives the
// parties (usePartyNames: the person's accounts and Winterlock signer, their address book, ENS names
// already read); and
// one request of its own, for a multisig transaction alone: the chain's receipt of the transaction,
// for its fee and who sent it (lib/activity.ts, readFee). A transfer in or out of the Safe in
// another's transaction, or a module's, cost the Safe nothing: its sender paid, and nothing is read.
// A payment of the flat wallet's holds the relayer's fee it paid already (lib/flat-home.ts).
//
// A team Safe's multisig transaction (any account but the person's own Winterlock Wallet) adds a
// Details fold: its nonce, its SafeTx hash, who signed ("2 of 2 signed", the service's record of the
// confirmations and the threshold) and, once its receipt is read, who sent it.
//
// The other party, "From", "To" or "Contract", where neither the person's accounts nor their address
// book name it, can be added to the address book from here with Send's naming step (screens/
// recipients.tsx, BookNaming), offered as under Send's "To", "Add to address book" under the
// address (A, picked in Q193); a contract's entry is tagged as one. Saved, the name stands over the
// address here and on its rows in Activity.

import type { ComponentChildren } from 'preact'
import { useEffect, useRef, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { shownName } from '../lib/account-networks'
import { type ActivityAmount, type ActivityEntry, type FeePaid, type PartyName, entryOf, explorerName, readFee } from '../lib/activity'
import { exactUnits, feeUnits } from '../lib/amounts'
import { ctxFor, short } from '../lib/chain'
import { type Quotes, quotesFor, usdOf, usdText } from '../lib/prices'
import { type BookEntry, type Known, type LookAlike, TEXTS as CHECK_TEXTS, addressGroups, bookName, howAlike, saveToBook } from '../lib/recipients'
import { soloSafe } from '../lib/solo'
import { AddrPic, COPY_TEXTS, CopyIconButton, ErrorLine, Glyph, HoldButton, NetworkMark, Screen, ShortAddr, copyBare, icon } from '../ui'
import { Art, Away, TEXTS as ACTIVITY_TEXTS, activityBack, amountText, iconOf, titleOf, usePartyNames } from './activity'
import { BOOK_TEXTS, BookNaming, Compare } from './recipients'
import { knownLabel } from './token'

/** The sentences of this screen, in one place for the wording read. */
export const DETAIL_TEXTS = {
  title: 'Transaction',
  reading: 'Reading the transaction',
  /** an id no list read this session, and the first page of Activity doesn't hold */
  missing: 'This transaction isn’t in what Safe’s Transaction Service lists now.',
  toActivity: 'Back to Activity',
  status: 'Status',
  confirmed: 'Confirmed',
  /** under Confirmed while its block isn't final yet */
  settling: 'Final in a few minutes.',
  failed: 'Failed',
  /** under Failed: why, as far as the chain says */
  failedWhy: 'The Safe’s call failed, so nothing moved. The network fee was still paid.',
  /** a payment that never ran and can't any more: its status, why, and the transaction that ran in its place */
  never: 'Not sent',
  neverRetired: 'It never ran, and no longer can: the keys that signed it were retired. Nothing moved, and no fee was paid.',
  neverInstead: 'It never ran, and no longer can: another transaction ran in its place. Check that one before you pay again.',
  instead: 'Ran in its place',
  signed: 'Signed',
  date: 'Date',
  account: 'Account',
  network: 'Network',
  /** the other party, by what the transaction did */
  from: 'From',
  to: 'To',
  contract: 'Contract',
  signerAdded: 'Signer added',
  signerRemoved: 'Signer removed',
  newSigner: 'New signer',
  replaced: 'Replaced',
  threshold: 'Threshold',
  signatures: (n: number) => `${n} signature${n === 1 ? '' : 's'}`,
  paid: 'Paid',
  got: 'Got',
  alsoMoved: 'Also moved',
  calls: 'Calls',
  fee: 'Network fee',
  feeReading: 'Reading…',
  feeUnread: 'Couldn’t be read',
  /** who paid the fee: the Safe, back to the relayer that sent it (a refund, its fee in it), or the
   * transaction's sender, the Safe nothing */
  feeRelayer: 'Paid by this account to the relayer',
  feeSender: 'Paid by the sender',
  /** paid by the wallet, in a token it couldn't read */
  feeOwnUnread: 'Paid by this account. The amount couldn’t be read.',
  hash: 'Transaction hash',
  copyAddress: COPY_TEXTS.copy,
  copyHash: 'Copy hash',
  view: (name: string) => `View on ${name}`,
  viewAny: 'View on the explorer',
  newTab: ' (opens in a new tab)',
  /** a value in dollars at today's price */
  today: (usd: string) => `$${usd} today`,
  details: 'Details',
  nonce: 'Safe nonce',
  safeTxHash: 'SafeTx hash',
  signedBy: 'Signed by',
  sentBy: 'Sent by',
  swappedFor: 'for',
}

/** Whether a party named `name` is offered for the address book: none of the person's accounts and
 * not in their address book, its ENS name alone or no name at all. */
export const offersBook = (name: PartyName | null): boolean => !name || name.from === 'ens'

/** A party's name as the details show it: an entry saved here (`saved`) first, as the address book
 * names it, else `nameOf`'s (`signs`: the party signs). */
export const namedWith =
  (saved: readonly BookEntry[], nameOf: (a: Address, signs?: boolean) => PartyName | null) =>
  (a: Address, signs?: boolean): PartyName | null => {
    const e = saved.find((x) => isAddressEqual(x.address, a))
    return e?.name ? { name: e.name, from: 'book' } : nameOf(a, signs)
  }

/** The address book as the details reach it: `save`, `party` saved under
 * `name` (`contract`: tagged as a contract), or the look-alikes of addresses already known while not
 * `anyway` (lib/recipients.ts, saveToBook); `said`, the last save's words for a screen reader. */
export interface DetailBook {
  save: (party: Address, name: string, anyway: boolean, contract: boolean) => Promise<{ entry: BookEntry } | { alike: (Known & LookAlike)[] }>
  said: string
}

/** Thrown by a reader whose read was cut short and lacks the entry: `message` says it wasn't found,
 * `why`, how far it looked, behind "Why?". */
export class NotFound extends Error {
  constructor(
    message: string,
    readonly why: string,
  ) {
    super(message)
  }
}

/** The details of entry `id` of `safe` on network `on`, from Activity on `chain`: the way back leads
 * there. `read`: where another Activity lists it, its reader of the entry, and `missing` its words
 * where the entry isn't there; else Safe's service's (entryOf). Where the read failed, why, and Try
 * again, as Activity says it; a read that threw NotFound, its sentence and its reason. */
export function ActivityDetail(props: { chain: number; safe: Address; on: number; id: string; read?: (db: IDBDatabase) => Promise<ActivityEntry | null>; missing?: string }) {
  const app = useApp()
  const { on, safe } = props
  // undefined while it is read; null where it can't be found
  const [entry, setEntry] = useState<ActivityEntry | null | undefined>(undefined)
  // why it couldn't be read, kept while it is read again; the reads asked for
  const [error, setError] = useState<{ text: string; why?: string } | null>(null)
  const [k, setK] = useState(0)
  const [reading, setReading] = useState(true)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  // a multisig transaction's fee: undefined while its receipt is read, null where it couldn't be
  const [fee, setFee] = useState<FeePaid | null | undefined>(undefined)
  // the address book's entries saved on this screen, and what the last save said
  const [saved, setSaved] = useState<BookEntry[]>([])
  const [said, setSaid] = useState('')
  const nameOf = usePartyNames(on, entry ? [{ party: safe }, { party: entry.party }, { party: entry.replaced ?? null }, ...(entry.safeTx?.signed ?? []).map((party) => ({ party }))] : [{ party: safe }])

  useEffect(() => {
    let live = true
    quotesFor(app.env.db, on).then((q) => live && setQuotes(q), () => {})
    return () => {
      live = false
    }
  }, [])
  useEffect(() => {
    let live = true
    setReading(true)
    const read = props.read ?? ((db: IDBDatabase) => entryOf(db, on, safe, props.id))
    read(app.env.db).then(
      (e) => {
        if (!live) return
        setReading(false)
        setError(null)
        setEntry(e)
        if (e?.safeTx)
          ctxFor(app.env.db, on)
            .then((ctx) => readFee(ctx, e.hash!, safe, e.safeTx!.hash))
            .then((f) => live && setFee(f), () => live && setFee(null))
      },
      (e) => {
        if (!live) return
        setReading(false)
        setError({ text: short(e), ...(e instanceof NotFound ? { why: e.why } : {}) })
      },
    )
    return () => {
      live = false
    }
  }, [k])

  // to the list as Activity kept it, where a row of it opened these details (screens/activity.tsx, Kept)
  const back = activityBack(props.chain, safe, on, props.id)
  if (!entry)
    return (
      <Screen title={DETAIL_TEXTS.title} back={back} testid="activity-detail">
        {error !== null ? (
          <Away testid="activity-detail-away" lines={[{ chain: on, ...error, error: true }]} again={() => setK((n) => n + 1)} busy={reading} />
        ) : entry === undefined ? (
          <p class="t-muted" role="status" data-testid="activity-detail-reading">
            {DETAIL_TEXTS.reading}…
          </p>
        ) : (
          <div class="stack stack--sm" data-testid="activity-detail-missing">
            <p>{props.missing ?? DETAIL_TEXTS.missing}</p>
            <a href={`#${back}`}>{DETAIL_TEXTS.toActivity}</a>
          </div>
        )}
      </Screen>
    )

  const owner = app.safeAccount?.owner
  const wallet = owner ? soloSafe(getAddress(owner)) : null
  const team = !!entry.safeTx && !(wallet && isAddressEqual(wallet, safe))
  const usd = (a: ActivityAmount) => (quotes ? usdOf(on, { token: a.token, symbol: a.symbol, decimals: a.decimals, balance: a.value }, quotes) : null)
  const book: DetailBook = {
    said,
    save: async (party, name, anyway, contract) => {
      const got = await saveToBook(app.env.db, party, name, anyway, contract)
      if ('entry' in got) {
        setSaved((had) => [...had, got.entry])
        setSaid(BOOK_TEXTS.added(got.entry.name))
      }
      return got
    },
  }
  return <DetailView entry={entry} fee={fee} safe={safe} on={on} back={back} team={team} nameOf={namedWith(saved, (a, signs) => nameOf(a, on, signs))} usd={usd} book={book} />
}

/** The details of `entry` on network `on`, as ActivityDetail reads them: `fee`, a multisig
 * transaction's (undefined while it is read); `team`, a team Safe's multisig transaction, with its
 * Details fold; `nameOf`, a party's name (`signs`: as one who signs); `usd`, an amount's value today, null without a price;
 * `book`, the address book, where the other party can be added to it. */
export function DetailView(props: {
  entry: ActivityEntry
  fee: FeePaid | null | undefined
  safe: Address
  on: number
  back: string
  team: boolean
  nameOf: (a: Address, signs?: boolean) => PartyName | null
  usd: (a: ActivityAmount) => number | null
  book?: DetailBook
}) {
  const { entry, fee, safe, on, back, team, nameOf, usd, book } = props
  const facts = (
    <div class="tx-facts" data-testid="activity-detail-facts">
      <dl class="tx-facts__group">
        <Status ok={entry.ok} settling={entry.settling} never={entry.never} />
        <Fact label={entry.never ? DETAIL_TEXTS.signed : DETAIL_TEXTS.date} testid="activity-detail-date">
          <time dateTime={new Date(entry.at).toISOString()}>{fullDate(entry.at)}</time>
        </Fact>
        <Fact label={DETAIL_TEXTS.account} testid="activity-detail-account">
          <Who address={safe} name={nameOf(safe)} />
        </Fact>
        <Fact label={DETAIL_TEXTS.network} testid="activity-detail-network">
          <NetworkMark chain={on} />
          {shownName(on)}
        </Fact>
      </dl>
      <WhatItDid entry={entry} nameOf={nameOf} book={book} />
      {entry.hash && (
        <dl class="tx-facts__group">
          <Fact label={DETAIL_TEXTS.fee} testid="activity-detail-fee">
            <Fee entry={entry} fee={fee} chain={on} usd={usd} />
          </Fact>
          <Fact label={DETAIL_TEXTS.hash} testid="activity-detail-hash">
            <CopyValue text={entry.hash} label={DETAIL_TEXTS.copyHash} testid="activity-detail-copy-hash">
              <ShortAddr value={entry.hash} />
            </CopyValue>
            <ExplorerLink entry={entry} />
          </Fact>
        </dl>
      )}
      {entry.never?.instead && (
        <dl class="tx-facts__group">
          <Fact label={DETAIL_TEXTS.instead} testid="activity-detail-instead">
            <CopyValue text={entry.never.instead} label={DETAIL_TEXTS.copyHash} testid="activity-detail-copy-instead">
              <ShortAddr value={entry.never.instead} />
            </CopyValue>
          </Fact>
        </dl>
      )}
      {team && entry.safeTx && <TeamDetails entry={entry} fee={fee} nameOf={nameOf} />}
    </div>
  )
  return (
    <Screen title={DETAIL_TEXTS.title} back={back} testid="activity-detail" data={{ kind: entry.kind, ok: String(entry.ok) }}>
      <div class="tx-detail">
        <Head entry={entry} chain={on} usd={usd} />
        {facts}
        {book && (
          <span class="sr-only" aria-live="polite">
            {book.said}
          </span>
        )}
      </div>
    </Screen>
  )
}

/** When it was executed, in full: "Wed, 16 Dec 2026, 14:34", in this browser's way. */
export const fullDate = (at: number) => new Date(at).toLocaleString([], { weekday: 'short', day: 'numeric', month: 'short', year: 'numeric', hour: '2-digit', minute: '2-digit' })

/** The head: what moved, as the row's art shows it; the kind's icon and title, as the row's first
 * line; then the amount large with its sign (a swap's what left), its value in dollars today where
 * its token has a price, and a swap's what came in after "for", as on the row; "Failed" in their
 * place where the call failed. */
function Head(props: { entry: ActivityEntry; chain: number; usd: (a: ActivityAmount) => number | null }) {
  const e = props.entry
  const first = e.swap ? e.swap.out : e.amount
  const out = !!e.swap || e.kind === 'sent' || e.kind === 'call'
  const v = first && props.usd(first)
  const token = e.swap ? null : (e.amount ?? e.moved?.[0] ?? null)
  const party = e.swap ? null : e.party
  return (
    <section class="tx-head" aria-label={titleOf(e)} data-testid="activity-detail-head">
      <Art chain={props.chain} netMark={e.kind !== 'signers'} swap={e.swap ?? null} token={token} party={token ? null : party} icon={!e.swap && !token && !party ? iconOf(e.kind, false) : null} />
      <div class="tx-head__words">
        <p class="tx-head__title">
          <svg class="tx-head__icon" aria-hidden="true" focusable="false">
            <use href={icon(iconOf(e.kind, !!e.swap))} />
          </svg>
          {titleOf(e)}
        </p>
        {!e.ok && !e.never ? (
          <p class="tx-head__amount">
            <FailedMark />
          </p>
        ) : (
          first && (
            <>
              <p class="tx-head__amount" data-testid="activity-detail-amount" data-way={out ? 'out' : 'in'} data-value={first.value.toString()} title={exactOf(first)}>
                {amountText({ a: first, out, signed: !e.never })}
              </p>
              {v !== null && (
                <p class="tx-head__usd" data-testid="activity-detail-usd">
                  {DETAIL_TEXTS.today(usdText(v))}
                </p>
              )}
              {e.swap && (
                <p class="tx-head__usd" data-testid="activity-detail-for">
                  {DETAIL_TEXTS.swappedFor} {amountText({ a: e.swap.in, out: false, signed: false })}
                </p>
              )}
            </>
          )
        )}
      </div>
    </section>
  )
}

/** What the transaction did, by its kind, in a group of its own: the other party, whole and
 * copyable, and where `book` is given and nothing names it but its ENS name, a way to add it to the
 * address book ("From", "To" or "Contract", a contract's entry tagged as one; never a signer); a
 * signer change's signer, the one it replaced and the threshold it set; a swap's two legs; what else
 * moved; a batch's count. Nothing where it has none of these. */
function WhatItDid(props: { entry: ActivityEntry; nameOf: (a: Address, signs?: boolean) => PartyName | null; book?: DetailBook }) {
  const e = props.entry
  const T = DETAIL_TEXTS
  const partyLabel =
    e.kind === 'received'
      ? T.from
      : e.kind === 'sent'
        ? T.to
        : e.kind === 'call'
          ? T.contract
          : e.kind === 'signers'
            ? e.change === 'add'
              ? T.signerAdded
              : e.change === 'remove'
                ? T.signerRemoved
                : T.newSigner
            : null
  const rows: ComponentChildren[] = []
  if (e.party && partyLabel) {
    const name = props.nameOf(e.party, e.kind === 'signers')
    const book = props.book && e.kind !== 'signers' && offersBook(name) ? { ...props.book, contract: e.kind === 'call' } : null
    rows.push(
      <Fact key="party" label={partyLabel} wide testid="activity-detail-party">
        <Party address={e.party} name={name} book={book} />
      </Fact>,
    )
  }
  if (e.replaced)
    rows.push(
      <Fact key="replaced" label={T.replaced} wide testid="activity-detail-replaced">
        <Party address={e.replaced} name={props.nameOf(e.replaced, true)} />
      </Fact>,
    )
  if (e.threshold !== undefined)
    rows.push(
      <Fact key="threshold" label={T.threshold} testid="activity-detail-threshold">
        {T.signatures(e.threshold)}
      </Fact>,
    )
  if (e.ok && e.swap)
    rows.push(
      <Fact key="paid" label={T.paid} testid="activity-detail-paid">
        <AmountText a={e.swap.out} out />
      </Fact>,
      <Fact key="got" label={T.got} testid="activity-detail-got">
        <AmountText a={e.swap.in} out={false} />
      </Fact>,
    )
  // the relayer's fee stands in the Network fee line (Fee)
  const moved = (e.moved ?? []).filter((m) => !m.fee)
  if (!e.swap && moved.length)
    rows.push(
      <Fact key="moved" label={T.alsoMoved} testid="activity-detail-moved">
        <span class="tx-facts__lines">
          {moved.map((m) => (
            <AmountText key={`${m.token}:${m.way}`} a={m} out={m.way === 'out'} />
          ))}
        </span>
      </Fact>,
    )
  if (e.kind === 'batch' && e.calls !== undefined)
    rows.push(
      <Fact key="calls" label={T.calls} testid="activity-detail-calls">
        {e.calls}
      </Fact>,
    )
  return rows.length ? <dl class="tx-facts__group">{rows}</dl> : null
}

/** A team Safe's multisig transaction's fold: its nonce, its SafeTx hash, who signed it and how many
 * of the threshold, and once its receipt is read, who sent it. */
function TeamDetails(props: { entry: ActivityEntry; fee: FeePaid | null | undefined; nameOf: (a: Address, signs?: boolean) => PartyName | null }) {
  const t = props.entry.safeTx!
  const T = DETAIL_TEXTS
  return (
    <details class="disclosure tx-facts__fold" data-testid="activity-detail-more">
      <summary class="disclosure__summary">{T.details}</summary>
      <div class="disclosure__body">
        <dl class="tx-facts__group">
          <Fact label={T.nonce} testid="activity-detail-nonce">
            {t.nonce}
          </Fact>
          <Fact label={T.safeTxHash} testid="activity-detail-safe-tx-hash">
            <CopyValue text={t.hash} label={T.copyHash} testid="activity-detail-copy-safe-tx-hash">
              <ShortAddr value={t.hash} />
            </CopyValue>
          </Fact>
          <Fact label={T.signedBy} testid="activity-detail-signed" data={{ n: String(t.signed.length) }}>
            <span class="tx-facts__lines">
              {t.threshold !== null && <span class="tx-facts__note">{ACTIVITY_TEXTS.signed(t.signed.length, t.threshold)}</span>}
              {t.signed.map((s) => (
                <Who key={s} address={s} name={props.nameOf(s, true)} />
              ))}
            </span>
          </Fact>
          {props.fee && (
            <Fact label={T.sentBy} testid="activity-detail-sender">
              <Who address={props.fee.sender} name={props.nameOf(props.fee.sender)} />
            </Fact>
          )}
        </dl>
      </div>
    </details>
  )
}

/** One fact: its label, and its value; `wide`, the value under its label, the row's width (a whole
 * address). */
function Fact(props: { label: string; children: ComponentChildren; wide?: boolean; testid?: string; data?: Record<string, string> }) {
  const data = Object.fromEntries(Object.entries(props.data ?? {}).map(([k, v]) => [`data-${k}`, v]))
  return (
    <div class={`tx-facts__row${props.wide ? ' tx-facts__row--wide' : ''}`} data-testid={props.testid} {...data}>
      <dt>{props.label}</dt>
      <dd>{props.children}</dd>
    </div>
  )
}

/** Confirmed, in amber, with a quiet line while its block isn't final yet (`settling`), or Failed in
 * the danger colour with why; Not sent, muted, with why, for a payment that never ran (`never`). */
function Status(props: { ok: boolean; settling?: boolean; never?: ActivityEntry['never'] }) {
  if (props.never)
    return (
      <Fact label={DETAIL_TEXTS.status} testid="activity-detail-status" data={{ ok: 'false' }}>
        <span class="state-mark state-mark--unknown" data-testid="activity-detail-never">
          <Glyph id="state-no" />
          {DETAIL_TEXTS.never}
        </span>
        <span class="tx-facts__note" data-testid="activity-detail-why">
          {props.never.instead ? DETAIL_TEXTS.neverInstead : DETAIL_TEXTS.neverRetired}
        </span>
      </Fact>
    )
  return (
    <Fact label={DETAIL_TEXTS.status} testid="activity-detail-status" data={{ ok: String(props.ok) }}>
      {props.ok ? (
        <>
          <span class="state-mark state-mark--protected">
            <Glyph id="state-yes" />
            {DETAIL_TEXTS.confirmed}
          </span>
          {props.settling && (
            <span class="tx-facts__note" data-testid="activity-detail-settling">
              {DETAIL_TEXTS.settling}
            </span>
          )}
        </>
      ) : (
        <>
          <FailedMark />
          <span class="tx-facts__note" data-testid="activity-detail-why">
            {DETAIL_TEXTS.failedWhy}
          </span>
        </>
      )}
    </Fact>
  )
}

const FailedMark = () => (
  <span class="state-mark state-mark--danger" data-testid="activity-detail-failed">
    <Glyph id="state-no" />
    {DETAIL_TEXTS.failed}
  </span>
)

/** An account or a signer on one line: its picture, its name where it has one, its short address. */
function Who(props: { address: Address; name: PartyName | null }) {
  return (
    <span class="tx-who" data-address={props.address}>
      <AddrPic address={props.address} size={16} />
      {props.name && <span class="tx-who__name">{props.name.name}</span>}
      <ShortAddr value={props.address} />
    </span>
  )
}

/** The other party: its picture and name, then its whole address in blocks of four, one button that
 * copies it. `book`: a party nothing names but its ENS name, offered for the address book with
 * "Add to address book" under the address, as under Send's "To". It opens Send's naming step (BookNaming) over the address, its ENS name offered: the name field,
 * Save, and the cross that cancels it, as Escape does, focus back on the offer; saved
 * (`book.save`, a contract tagged where `book.contract`), the name the screen gives it stands over
 * the address and the offer is gone. A look-alike of an address already known shows its warning and
 * a hold to save it anyway, as Send's "To" does. */
function Party(props: { address: Address; name: PartyName | null; book?: (DetailBook & { contract: boolean }) | null }) {
  const b = props.book ?? null
  const [naming, setNaming] = useState(false)
  const [name, setName] = useState('')
  const [alike, setAlike] = useState<(Known & LookAlike)[] | null>(null)
  const [error, setError] = useState<string | null>(null)
  const field = useRef<HTMLInputElement>(null)
  // the offer, which takes focus back where the naming step is cancelled
  const offer = useRef<HTMLButtonElement>(null)
  const cancelled = useRef(false)
  useEffect(() => {
    if (naming) field.current?.focus()
    else if (cancelled.current) offer.current?.focus()
    cancelled.current = false
  }, [naming])

  function open() {
    // its ENS name is the name offered
    setName(bookName(props.name?.from === 'ens' ? props.name.name : ''))
    setNaming(true)
  }

  /** The naming step left with nothing added: the name typed, a look-alike's warning and an error go. */
  function cancel() {
    cancelled.current = true
    setNaming(false)
    setName('')
    setAlike(null)
    setError(null)
  }

  async function save(anyway: boolean) {
    if (!b || !bookName(name)) return
    try {
      const got = await b.save(props.address, name, anyway, b.contract)
      if ('alike' in got) return setAlike(got.alike)
      setNaming(false)
      setAlike(null)
      setError(null)
    } catch (e) {
      setError(short(e))
    }
  }

  const offered = !!b && !naming
  const copy = (
    <CopyValue text={props.address} label={DETAIL_TEXTS.copyAddress} testid="activity-detail-copy-address">
      {/* a copy by hand without line breaks between the blocks (#329) */}
      <span class="addr-blocks" onCopy={copyBare}>
        {addressGroups(props.address).map((g, i) => (
          <span key={g.at} class={g.bold ? 'addr-blocks__group addr-blocks__group--end' : 'addr-blocks__group'}>
            {i === 0 && <span class="addr-blocks__prefix">0x</span>}
            {g.text}
          </span>
        ))}
      </span>
    </CopyValue>
  )
  return (
    <span class="tx-party" data-address={props.address}>
      <span class="tx-party__who">
        <AddrPic address={props.address} size={24} />
        {props.name && (
          <span class="tx-who__name" data-testid="activity-detail-name" data-from={props.name.from}>
            {props.name.name}
          </span>
        )}
      </span>
      {naming && b && (
        <BookNaming
          name={name}
          onName={(n) => {
            setName(n)
            setAlike(null)
          }}
          onSave={() => void save(false)}
          onCancel={cancel}
          alike={!!alike}
          fieldRef={field}
        />
      )}
      {copy}
      {offered && (
        <button ref={offer} type="button" class="to-hint" data-testid="activity-detail-book" onClick={open}>
          <svg class="to-hint__icon" aria-hidden="true" focusable="false">
            <use href={icon('addr-book')} />
          </svg>
          <span class="to-hint__words">{BOOK_TEXTS.hint}</span>
        </button>
      )}
      {/* the warning above the hold that answers it, as under Send's "To" */}
      {naming &&
        alike?.map((k) => (
          <div key={k.address} class="error t-small" data-testid="activity-detail-book-alike" data-address={k.address}>
            <p>{CHECK_TEXTS.bookLookAlike(k.label, howAlike(k))}</p>
            <Compare a={props.address} aLabel="New" b={k.address} bLabel="Known" />
          </div>
        ))}
      {naming && alike && <HoldButton label={BOOK_TEXTS.saveAnyway} tone="danger" testid="activity-detail-book-save-anyway" onDone={() => save(true)} />}
      <ErrorLine error={error} />
    </span>
  )
}

/** A value and the copy icon as one button (the switcher's rule, design/components.css, 27): a tap
 * anywhere on it copies `text` whole; copied, the check in amber in the icon's place and "Copied"
 * said. */
export function CopyValue(props: { text: string; label: string; testid: string; children: ComponentChildren }) {
  return (
    <CopyIconButton text={props.text} class="tx-copy" iconClass="tx-copy__icon" testid={props.testid} label={props.label} ariaLabel={`${props.label}: ${props.text}`}>
      {props.children}
    </CopyIconButton>
  )
}

/** "View on Etherscan", named after the network's explorer, opening the transaction there in a new
 * tab: a link under the hash; none where the network names no explorer. */
function ExplorerLink(props: { entry: ActivityEntry }) {
  const url = props.entry.explorer
  if (!url) return null
  const name = explorerName(url)
  const words = name ? DETAIL_TEXTS.view(name) : DETAIL_TEXTS.viewAny
  return (
    <a class="tx-explorer" href={url} target="_blank" rel="noreferrer noopener" aria-label={`${words}${DETAIL_TEXTS.newTab}`} data-testid="activity-detail-explorer">
      {words}
      <svg class="tx-explorer__icon" aria-hidden="true" focusable="false">
        <use href={icon('nav-external')} />
      </svg>
    </a>
  )
}

/** The network fee: what the account paid the relayer back, or what the sender paid, in its coin and
 * dollars today, and who paid it; for a payment of the flat wallet's, the relayer's fee its entry
 * holds, alone, or that it couldn't be read; for a transfer or a module's transaction, which cost the Safe nothing, who paid
 * alone. */
function Fee(props: { entry: ActivityEntry; fee: FeePaid | null | undefined; chain: number; usd: (a: ActivityAmount) => number | null }) {
  const t = props.entry.safeTx
  const note = (words: string) => <span class="tx-facts__note">{words}</span>
  const amount = (a: ActivityAmount, paid: 'account' | 'sender') => {
    const v = props.usd(a)
    return (
      <span data-testid="activity-detail-fee-amount" data-value={a.value.toString()} data-paid={paid} title={exactOf(a)}>
        {feeUnits(a.value, a.decimals)} {a.symbol}
        {v !== null && <span class="tx-facts__usd"> · ${usdText(v)}</span>}
      </span>
    )
  }
  const own = props.entry.moved?.find((m) => m.fee)
  if (!t) return own ? amount(own, 'account') : note(props.entry.feeUnread ? DETAIL_TEXTS.feeOwnUnread : DETAIL_TEXTS.feeSender)
  if (props.fee === undefined) return note(DETAIL_TEXTS.feeReading)
  const f = props.fee
  // a refund in the transaction's gas token, its symbol and decimals as Activity read them, else as
  // the app knows them without asking; the sender's fee in the network's own coin, ETH on every
  // network here
  const coin = f && f.refund > 0n ? (t.refund ? (t.refund.label ?? knownLabel(props.chain, t.refund.token)) : null) : { symbol: 'ETH', decimals: 18 }
  if (!f || !coin) return note(DETAIL_TEXTS.feeUnread)
  const refund = f.refund > 0n
  const a: ActivityAmount = { value: refund ? f.refund : f.network, decimals: coin.decimals, symbol: coin.symbol, token: refund ? (t.refund?.token ?? null) : null }
  return (
    <>
      {amount(a, refund ? 'account' : 'sender')}
      {note(refund ? DETAIL_TEXTS.feeRelayer : DETAIL_TEXTS.feeSender)}
    </>
  )
}

/** An amount in a fact: its sign, its figure as a row writes it, its symbol; exact on hover. */
function AmountText(props: { a: ActivityAmount; out: boolean }) {
  return (
    <span class="tx-facts__amount" data-testid="activity-detail-leg" data-way={props.out ? 'out' : 'in'} data-value={props.a.value.toString()} title={exactOf(props.a)}>
      {amountText({ a: props.a, out: props.out, signed: true })}
    </span>
  )
}

const exactOf = (a: ActivityAmount) => `${exactUnits(a.value, a.decimals)}${a.symbol ? ` ${a.symbol}` : ''}`

// A transaction's details, opened from a row of Activity's History (screens/activity.tsx; design/
// components.css, 52): what it did, whether it went through, when, on which account and network,
// with whom, what it cost, and its hash with its page on the network's explorer, "View on
// Etherscan" (Arbiscan, Basescan), in a new tab. In two looks to compare, this browser's setting
// activity:detailLook (lib/activity.ts, detailLook): A, a plain list, the head (the kind's icon and
// title, the amount, its value today) over the facts; B, a summary first, the party and the amount
// as the hero, the hash and the explorer at the screen's foot.
//
// What it reads: the entry as Activity's list read it this session (lib/activity.ts, entryOf; read
// afresh only where the screen opens on its own, a reload); the prices Home and Activity keep
// (lib/prices.ts, quotesFor), for the values in dollars, today's; the names Activity gives the
// parties (usePartyNames: the person's accounts, their address book, ENS names already read); and
// one request of its own, for a multisig transaction alone: the chain's receipt of the transaction,
// for its fee and who sent it (lib/activity.ts, readFee). A transfer in or out of the Safe in
// another's transaction, or a module's, cost the Safe nothing: its sender paid, and nothing is read.
//
// A team Safe's multisig transaction (any account but the person's own Winterlock Wallet) adds a
// Details fold: its nonce, its SafeTx hash, who signed ("2 of 2 signed", the service's record of the
// confirmations and the threshold) and, once its receipt is read, who sent it.

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { shownName } from '../lib/account-networks'
import { type ActivityAmount, type ActivityEntry, type DetailLook, DETAIL_LOOKS, type FeePaid, type PartyName, detailLook, entryOf, explorerName, readFee } from '../lib/activity'
import { exactUnits, feeUnits } from '../lib/amounts'
import { ctxFor } from '../lib/chain'
import { type Quotes, quotesFor, usdOf, usdText } from '../lib/prices'
import { addressGroups } from '../lib/recipient-book'
import { soloSafe } from '../lib/solo'
import { AddrPic, Glyph, NetworkMark, Screen, ScreenFoot, ShortAddr, icon, useCopy } from '../ui'
import { Art, TEXTS as ACTIVITY_TEXTS, amountText, iconOf, titleOf, usePartyNames } from './activity'
import { PosterFigure } from './safe-home'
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
  failed: 'Failed',
  /** under Failed: why, as far as the chain says */
  failedWhy: 'The Safe’s call failed, so nothing moved. The network fee was still paid.',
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
  hash: 'Transaction hash',
  copyAddress: 'Copy address',
  copyHash: 'Copy hash',
  copied: 'Copied',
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
  /** B's hero line, the party's name or short address after it */
  sentTo: 'Sent to',
  receivedFrom: 'Received from',
  calledAt: 'Called',
  swappedFor: 'for',
}

/** The details of entry `id` of `safe` on network `on`, from Activity on `chain`: the way back leads
 * there. */
export function ActivityDetail(props: { chain: number; safe: Address; on: number; id: string }) {
  const app = useApp()
  const { on, safe } = props
  // undefined while it is read; null where it can't be found
  const [entry, setEntry] = useState<ActivityEntry | null | undefined>(undefined)
  const [look, setLook] = useState<DetailLook>(DETAIL_LOOKS[0])
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  // a multisig transaction's fee: undefined while its receipt is read, null where it couldn't be
  const [fee, setFee] = useState<FeePaid | null | undefined>(undefined)
  const nameOf = usePartyNames(on, entry ? [{ party: safe }, { party: entry.party }, { party: entry.replaced ?? null }, ...(entry.safeTx?.signed ?? []).map((party) => ({ party }))] : [{ party: safe }])

  useEffect(() => {
    let live = true
    detailLook(app.env.db).then((l) => live && setLook(l), () => {})
    quotesFor(app.env.db, on).then((q) => live && setQuotes(q), () => {})
    entryOf(app.env.db, on, safe, props.id).then(
      (e) => {
        if (!live) return
        setEntry(e)
        if (e?.safeTx)
          ctxFor(app.env.db, on)
            .then((ctx) => readFee(ctx, e.hash, safe, e.safeTx!.hash))
            .then((f) => live && setFee(f), () => live && setFee(null))
      },
      () => live && setEntry(null),
    )
    return () => {
      live = false
    }
  }, [])

  const back = `/safe/${props.chain}/${safe}/activity`
  if (!entry)
    return (
      <Screen title={DETAIL_TEXTS.title} back={back} testid="activity-detail">
        {entry === undefined ? (
          <p class="t-muted" role="status" data-testid="activity-detail-reading">
            {DETAIL_TEXTS.reading}…
          </p>
        ) : (
          <div class="stack stack--sm" data-testid="activity-detail-missing">
            <p>{DETAIL_TEXTS.missing}</p>
            <a href={`#${back}`}>{DETAIL_TEXTS.toActivity}</a>
          </div>
        )}
      </Screen>
    )

  const owner = app.safeAccount?.owner
  const wallet = owner ? soloSafe(getAddress(owner)) : null
  const team = !!entry.safeTx && !(wallet && isAddressEqual(wallet, safe))
  const usd = (a: ActivityAmount) => (quotes ? usdOf(on, { token: a.token, symbol: a.symbol, decimals: a.decimals, balance: a.value }, quotes) : null)
  return <DetailView entry={entry} look={look} fee={fee} safe={safe} on={on} back={back} team={team} nameOf={(a) => nameOf(a, on)} usd={usd} />
}

/** The details of `entry` on network `on` in `look`, as ActivityDetail reads them: `fee`, a multisig
 * transaction's (undefined while it is read); `team`, a team Safe's multisig transaction, with its
 * Details fold; `nameOf`, a party's name; `usd`, an amount's value today, null without a price. */
export function DetailView(props: {
  entry: ActivityEntry
  look: DetailLook
  fee: FeePaid | null | undefined
  safe: Address
  on: number
  back: string
  team: boolean
  nameOf: (a: Address) => PartyName | null
  usd: (a: ActivityAmount) => number | null
}) {
  const { entry, look, fee, safe, on, back, team, nameOf, usd } = props
  const summary = look === 'summary'
  const facts = (
    <div class="tx-facts" data-testid="activity-detail-facts">
      <dl class="tx-facts__group">
        <Status ok={entry.ok} />
        <Fact label={DETAIL_TEXTS.date} testid="activity-detail-date">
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
      <WhatItDid entry={entry} nameOf={nameOf} />
      <dl class="tx-facts__group">
        <Fact label={DETAIL_TEXTS.fee} testid="activity-detail-fee">
          <Fee entry={entry} fee={fee} chain={on} usd={usd} />
        </Fact>
        {!summary && (
          <Fact label={DETAIL_TEXTS.hash} testid="activity-detail-hash">
            <CopyValue text={entry.hash} label={DETAIL_TEXTS.copyHash} testid="activity-detail-copy-hash">
              <ShortAddr value={entry.hash} />
            </CopyValue>
            <ExplorerLink entry={entry} />
          </Fact>
        )}
      </dl>
      {team && entry.safeTx && <TeamDetails entry={entry} fee={fee} nameOf={nameOf} />}
    </div>
  )
  return (
    <Screen title={DETAIL_TEXTS.title} back={back} testid="activity-detail" data={{ look, kind: entry.kind, ok: String(entry.ok) }}>
      <div class={`tx-detail tx-detail--${look}`}>
        {summary ? <Hero entry={entry} chain={on} name={entry.party ? nameOf(entry.party) : null} usd={usd} /> : <Head entry={entry} chain={on} usd={usd} />}
        {facts}
      </div>
      {summary && (
        <ScreenFoot testid="activity-detail-foot">
          <div class="tx-foot">
            <p class="tx-foot__hash">
              <span class="tx-foot__label">{DETAIL_TEXTS.hash}</span>
              <CopyValue text={entry.hash} label={DETAIL_TEXTS.copyHash} testid="activity-detail-copy-hash">
                <ShortAddr value={entry.hash} />
              </CopyValue>
            </p>
            <ExplorerLink entry={entry} button />
          </div>
        </ScreenFoot>
      )}
    </Screen>
  )
}

/** When it was executed, in full: "Wed, 16 Dec 2026, 14:34", in this browser's way. */
export const fullDate = (at: number) => new Date(at).toLocaleString([], { weekday: 'short', day: 'numeric', month: 'short', year: 'numeric', hour: '2-digit', minute: '2-digit' })

/** What a head shows as moved: a swap's two legs, else the one amount its call or transfer made. */
const headAmounts = (e: ActivityEntry) =>
  e.swap ? [{ a: e.swap.out, out: true }, { a: e.swap.in, out: false }] : e.amount ? [{ a: e.amount, out: e.kind === 'sent' || e.kind === 'call' }] : []

/** A's head: what moved, as the row's art shows it; the kind's icon and title, as the row's first
 * line; then each amount large with its sign, and its value in dollars today where its token has a
 * price; "Failed" in their place where the call failed, as on the row. */
function Head(props: { entry: ActivityEntry; chain: number; usd: (a: ActivityAmount) => number | null }) {
  const e = props.entry
  const amounts = headAmounts(e)
  const token = e.swap ? null : (e.amount ?? null)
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
        {!e.ok ? (
          <p class="tx-head__amount">
            <FailedMark />
          </p>
        ) : (
          amounts.map((s) => {
            const v = props.usd(s.a)
            return (
              <div key={`${s.out}`} class="tx-head__leg">
                <p class="tx-head__amount" data-testid="activity-detail-amount" data-way={s.out ? 'out' : 'in'} data-value={s.a.value.toString()} title={exactOf(s.a)}>
                  {amountText({ a: s.a, out: s.out, signed: true })}
                </p>
                {v !== null && (
                  <p class="tx-head__usd" data-testid="activity-detail-usd">
                    {DETAIL_TEXTS.today(usdText(v))}
                  </p>
                )}
              </div>
            )
          })
        )}
      </div>
    </section>
  )
}

/** B's hero: the party's picture large (else what moved, as the row's art), the line "Sent to Bob",
 * the amount as the poster's figure and its value today; a swap's what came in after "for"; "Failed"
 * in the figure's place where the call failed. */
function Hero(props: { entry: ActivityEntry; chain: number; name: PartyName | null; usd: (a: ActivityAmount) => number | null }) {
  const e = props.entry
  const first = e.swap ? e.swap.out : e.amount
  const v = e.ok && first ? props.usd(first) : null
  const who = e.party && (props.name ? <span class="tx-hero__name">{props.name.name}</span> : <ShortAddr value={e.party} />)
  const lead = e.kind === 'sent' ? DETAIL_TEXTS.sentTo : e.kind === 'received' ? DETAIL_TEXTS.receivedFrom : e.kind === 'call' && !e.swap ? DETAIL_TEXTS.calledAt : null
  return (
    <section class="poster tx-hero" aria-label={titleOf(e)} data-testid="activity-detail-hero">
      <span class="tx-hero__mark">
        {e.party && !e.swap ? (
          <AddrPic address={e.party} size={32} />
        ) : (
          <Art chain={props.chain} netMark={false} swap={e.swap ?? null} token={e.swap ? null : (e.amount ?? null)} party={null} icon={iconOf(e.kind, !!e.swap)} />
        )}
      </span>
      <p class="tx-hero__line" data-testid="activity-detail-line">
        {lead && who ? (
          <>
            {lead} {who}
          </>
        ) : (
          titleOf(e)
        )}
      </p>
      {!e.ok ? (
        <p class="tx-hero__failed">
          <FailedMark />
        </p>
      ) : (
        first && <PosterFigure value={first.value} decimals={first.decimals} unit={first.symbol} testid="activity-detail-figure" />
      )}
      {v !== null && (
        <p class="poster__sub" data-testid="activity-detail-usd">
          {DETAIL_TEXTS.today(usdText(v))}
        </p>
      )}
      {e.ok && e.swap && (
        <p class="poster__sub" data-testid="activity-detail-for">
          {DETAIL_TEXTS.swappedFor} {amountText({ a: e.swap.in, out: false, signed: false })}
        </p>
      )}
    </section>
  )
}

/** What the transaction did, by its kind, in a group of its own: the other party, whole and
 * copyable; a signer change's signer, the one it replaced and the threshold it set; a swap's two
 * legs; what else moved; a batch's count. Nothing where it has none of these. */
function WhatItDid(props: { entry: ActivityEntry; nameOf: (a: Address) => PartyName | null }) {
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
  if (e.party && partyLabel)
    rows.push(
      <Fact key="party" label={partyLabel} wide testid="activity-detail-party">
        <Party address={e.party} name={props.nameOf(e.party)} />
      </Fact>,
    )
  if (e.replaced)
    rows.push(
      <Fact key="replaced" label={T.replaced} wide testid="activity-detail-replaced">
        <Party address={e.replaced} name={props.nameOf(e.replaced)} />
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
  if (e.ok && !e.swap && e.moved?.length)
    rows.push(
      <Fact key="moved" label={T.alsoMoved} testid="activity-detail-moved">
        <span class="tx-facts__lines">
          {e.moved.map((m) => (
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
function TeamDetails(props: { entry: ActivityEntry; fee: FeePaid | null | undefined; nameOf: (a: Address) => PartyName | null }) {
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
                <Who key={s} address={s} name={props.nameOf(s)} />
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

/** Confirmed, in amber, or Failed in the danger colour with why. */
function Status(props: { ok: boolean }) {
  return (
    <Fact label={DETAIL_TEXTS.status} testid="activity-detail-status" data={{ ok: String(props.ok) }}>
      {props.ok ? (
        <span class="state-mark state-mark--protected">
          <Glyph id="state-yes" />
          {DETAIL_TEXTS.confirmed}
        </span>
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
 * copies it. */
function Party(props: { address: Address; name: PartyName | null }) {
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
      <CopyValue text={props.address} label={DETAIL_TEXTS.copyAddress} testid="activity-detail-copy-address">
        <span class="addr-blocks">
          {addressGroups(props.address).map((g, i) => (
            <span key={g.at} class={g.bold ? 'addr-blocks__group addr-blocks__group--end' : 'addr-blocks__group'}>
              {i === 0 && <span class="addr-blocks__prefix">0x</span>}
              {g.text}
            </span>
          ))}
        </span>
      </CopyValue>
    </span>
  )
}

/** A value and the copy icon as one button (the switcher's rule, design/components.css, 27): a tap
 * anywhere on it copies `text` whole; copied, the check in amber in the icon's place and "Copied"
 * said. */
function CopyValue(props: { text: string; label: string; testid: string; children: ComponentChildren }) {
  const [done, copy] = useCopy(props.text)
  return (
    <>
      <button type="button" class={`tx-copy${done ? ' is-done' : ''}`} aria-label={`${props.label}: ${props.text}`} title={props.label} data-testid={props.testid} data-value={props.text} onClick={copy}>
        {props.children}
        <svg class="tx-copy__icon" aria-hidden="true" focusable="false">
          <use href={icon(done ? 'state-yes' : 'addr-copy')} />
        </svg>
      </button>
      <span class="sr-only" aria-live="polite">
        {done ? DETAIL_TEXTS.copied : ''}
      </span>
    </>
  )
}

/** "View on Etherscan", named after the network's explorer, opening the transaction there in a new
 * tab: a link under the hash, or (`button`) the screen's foot's button; none where the network names
 * no explorer. */
function ExplorerLink(props: { entry: ActivityEntry; button?: boolean }) {
  const url = props.entry.explorer
  if (!url) return null
  const name = explorerName(url)
  const words = name ? DETAIL_TEXTS.view(name) : DETAIL_TEXTS.viewAny
  return (
    <a class={props.button ? 'btn btn--secondary tx-explorer tx-explorer--button' : 'tx-explorer'} href={url} target="_blank" rel="noreferrer noopener" aria-label={`${words}${DETAIL_TEXTS.newTab}`} data-testid="activity-detail-explorer">
      {words}
      <svg class="tx-explorer__icon" aria-hidden="true" focusable="false">
        <use href={icon('nav-external')} />
      </svg>
    </a>
  )
}

/** The network fee: what the account paid the relayer back, or what the sender paid, in its coin and
 * dollars today, and who paid it; for a transfer or a module's transaction, which cost the Safe
 * nothing, who paid alone. */
function Fee(props: { entry: ActivityEntry; fee: FeePaid | null | undefined; chain: number; usd: (a: ActivityAmount) => number | null }) {
  const t = props.entry.safeTx
  const note = (words: string) => <span class="tx-facts__note">{words}</span>
  if (!t) return note(DETAIL_TEXTS.feeSender)
  if (props.fee === undefined) return note(DETAIL_TEXTS.feeReading)
  const f = props.fee
  // a refund in the transaction's gas token; the sender's fee in the network's own coin, ETH on every
  // network here
  const coin = f && f.refund > 0n ? (t.refund ? knownLabel(props.chain, t.refund.token) : null) : { symbol: 'ETH', decimals: 18 }
  if (!f || !coin) return note(DETAIL_TEXTS.feeUnread)
  const refund = f.refund > 0n
  const a: ActivityAmount = { value: refund ? f.refund : f.network, decimals: coin.decimals, symbol: coin.symbol, token: refund ? (t.refund?.token ?? null) : null }
  const v = props.usd(a)
  return (
    <>
      <span data-testid="activity-detail-fee-amount" data-value={a.value.toString()} data-paid={refund ? 'account' : 'sender'} title={exactOf(a)}>
        {feeUnits(a.value, a.decimals)} {a.symbol}
        {v !== null && <span class="tx-facts__usd"> · ${usdText(v)}</span>}
      </span>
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

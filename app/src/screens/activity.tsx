// Activity: a Safe's past transactions and the transfers in and out of it, newest first and by day,
// a page at a time, from Safe's Transaction Service (lib/activity.ts) while it is on in Settings.
// Each row opens the transaction on the chain's explorer in a new tab (design/components.css,
// "Activity"). Home's "Activity" row leads here. The other party shows by name where the member's
// own records or ENS name it (lib/activity.ts, partyName), over its short address.

import { useEffect, useMemo, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { type ActivityAmount, type ActivityEntry, type ActivityPage, type PartyName, byDay, partyEnsNames, partyName, readActivity } from '../lib/activity'
import { exactUnits, rowUnits } from '../lib/amounts'
import { ctxFor } from '../lib/chain'
import { chainById } from '../lib/chains'
import { ENS_RESOLVER } from '../lib/ens'
import { addressBook } from '../lib/recipients'
import { SAFE_SERVICE_ID } from '../lib/services'
import { isSoloSafe, soloSafe } from '../lib/solo'
import { AddrPic, Glyph, HASH_WORDS, Screen, ShortAddr, icon } from '../ui'
import { RowAmount } from './safe-shared'
import { useJoinedSafes } from './switcher'

/** The sentences of this screen, in one place for the wording read. */
export const TEXTS = {
  title: 'Activity',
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
  /** a transaction whose call failed, under its amount */
  failed: 'Failed',
  /** what the sign before an amount says to a screen reader, where the row's title doesn't */
  way: { in: 'received', out: 'sent' },
  /** a token's amount, on hover: the exact amount and the token behind its symbol */
  tokenTitle: (exact: string, symbol: string, token: string) => `${exact} ${symbol}, the token at ${token}`,
  /** where the name over the other party comes from, on hover: the address book, or ENS */
  bookName: (name: string) => `${name}, from your address book`,
  ensName: (name: string) => `${name}: its ENS name, chosen by whoever controls the address`,
}

/** A row's title: what happened. */
export function titleOf(e: ActivityEntry): string {
  switch (e.kind) {
    case 'received':
      return 'Received'
    case 'sent':
      return 'Sent'
    case 'signers':
      return e.change === 'add' ? 'Signer added' : e.change === 'remove' ? 'Signer removed' : e.change === 'swap' ? 'Signer replaced' : 'Threshold changed'
    case 'call':
      return 'Contract call'
    case 'batch':
      return `Batch of ${e.calls ?? 0}`
    case 'other':
      return e.change === 'rejection' ? 'Rejection' : e.change === 'settings' ? 'Settings changed' : 'Transaction'
  }
}

/** Characters of DM Mono the amounts' column holds beside the words (design/components.css, 39):
 * 7 in Chrome's 320 px side panel (63 px), 12 from 20.5rem, a 360 px panel (103 px). */
export const SIDE_CHARS = { narrow: 7, wide: 12 }

/** An amount's figure as its row shows it (Moved), as a row writes it (lib/amounts.ts, rowUnits):
 * what left rounded up, what came in down. */
const figureOf = (a: ActivityAmount, out: boolean) => rowUnits(a.value, a.decimals, out ? 'up' : 'down')

/** An amount's sign as its row shows it (Moved): "+" for what came in, "−" for what left, none
 * where nothing moved; before "< 0.000001", a no-break space, so the sign keeps its place at the
 * amount's start, apart from the "<", and never parts from it: "+ < 0.000001 ETH". */
function signOf(a: ActivityAmount, out: boolean, ok: boolean): string {
  return ok ? `${out ? '−' : '+'}${figureOf(a, out).startsWith('<') ? '\u00a0' : ''}` : ''
}

/** An amount's text as its row shows it (Moved): the sign, the figure and the symbol. */
export function amountText(a: ActivityAmount, out: boolean, ok: boolean): string {
  return `${signOf(a, out, ok)}${figureOf(a, out)}${a.symbol ? ` ${a.symbol}` : ''}`
}

/** A row's class for its amounts (design/components.css, 39): where their longest piece that keeps
 * to one line, a sign with its figure or a symbol, is wider than their column beside the words,
 * they go under the words, so a number never breaks inside: past SIDE_CHARS.narrow under 20.5rem
 * (`--long`), past SIDE_CHARS.wide at any width (`--longer`). */
export function amountsClass(texts: string[]): string {
  const n = Math.max(0, ...texts.flatMap((t) => t.split(/[ \t\n]+/)).map((p) => [...p].length))
  return n > SIDE_CHARS.wide ? 'activity-row--longer' : n > SIDE_CHARS.narrow ? 'activity-row--long' : ''
}

/** A row's direction mark (icons.svg): in, out, a signer change, a call or anything else. */
const markOf = (e: ActivityEntry) => (e.kind === 'received' ? 'action-receive' : e.kind === 'sent' ? 'action-send' : e.kind === 'signers' ? 'activity-signers' : 'activity-call')

type Stop = Exclude<ActivityPage, { status: 'ok' }>

export function ActivityScreen(props: { chain: number; safe: Address }) {
  const app = useApp()
  const c = chainById(props.chain)
  const [list, setList] = useState<{ entries: ActivityEntry[]; next: number | null } | null>(null)
  // why the last page asked for didn't come
  const [stop, setStop] = useState<Stop | null>(null)
  const [reading, setReading] = useState(true)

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

  useEffect(() => {
    read(0)
  }, [])

  const nameOf = usePartyNames(props.chain, list?.entries ?? [])
  const home = `/safe/${props.chain}/${props.safe}`
  return (
    <Screen title={TEXTS.title} back={home} testid="activity">
      {!list && reading ? (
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
        <section class="activity" aria-label={TEXTS.title} data-testid="activity-list" data-n={list.entries.length}>
          {byDay(list.entries).map((d) => (
            <section key={d.key} class="activity__day" aria-labelledby={`activity-day-${d.key}`} data-testid="activity-day">
              <h2 class="activity__date" id={`activity-day-${d.key}`}>
                {d.label}
              </h2>
              <ul class="activity__rows">
                {d.entries.map((e) => (
                  <li key={e.id}>
                    <Row e={e} you={app.adminDevice?.owner} name={e.party && nameOf(e.party)} />
                  </li>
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
        </section>
      )}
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
function usePartyNames(chain: number, entries: ActivityEntry[]): (party: Address) => PartyName | null {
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

/** One entry: its direction mark, what happened over the other party and the time, and on the
 * right what moved; a link to the transaction on the explorer, where the chain names one. The other
 * party: its 24 px picture (the badge where it is the member's own Winterlock signer `you`, or their
 * own Winterlock Wallet, which that signer signs for) beside its short address and the time, or
 * where it has a name (`name`), beside the name, which stands over the short address
 * (design/components.css, 39). What moved: the amount its call makes or the transfer's, then in the
 * Safe's own transaction what else moved in and out of it, under the words where a piece of it is
 * too wide to stand beside them (amountsClass). */
function Row(props: { e: ActivityEntry; you?: string; name?: PartyName | null }) {
  const e = props.e
  const a = e.amount
  const n = props.name
  const out = e.kind === 'sent' || e.kind === 'call'
  const hash = !!props.you && !!e.party && (isAddressEqual(e.party, props.you as Address) || isSoloSafe(e.party, props.you as Address))
  const when = new Date(e.at)
  const time = <time dateTime={when.toISOString()}>{when.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })}</time>
  const inner = (
    <>
      <span class="activity-row__mark" aria-hidden="true">
        <svg class="activity-row__icon" focusable="false">
          <use href={icon(markOf(e))} />
        </svg>
      </span>
      <span class="activity-row__main">
        <span class="activity-row__title">{titleOf(e)}</span>
        {e.party && n ? (
          <span class="activity-row__meta activity-row__party">
            <AddrPic address={e.party} hash={hash} />
            <span class="named" data-testid="activity-party" data-address={e.party}>
              <span>
                <span class="named__name" data-testid="activity-name" data-from={n.from} title={n.from === 'book' ? TEXTS.bookName(n.name) : n.from === 'ens' ? TEXTS.ensName(n.name) : undefined}>
                  {n.name}
                </span>
                {' · '}
                {time}
              </span>
              <span class="named__addr">
                <ShortAddr value={e.party} />
                {hash && <span class="sr-only">, {HASH_WORDS}</span>}
              </span>
            </span>
          </span>
        ) : e.party ? (
          <span class="activity-row__meta activity-row__party">
            <AddrPic address={e.party} hash={hash} />
            <span>
              <ShortAddr value={e.party} />
              {hash && <span class="sr-only">, {HASH_WORDS}</span>}
              {' · '}
              {time}
            </span>
          </span>
        ) : (
          <span class="activity-row__meta">{time}</span>
        )}
      </span>
      <span class="activity-row__side">
        {a && <Moved a={a} out={out} ok={e.ok} titled={e.kind === 'sent' || e.kind === 'received'} />}
        {e.moved?.map((m) => <Moved key={`${m.way} ${m.token ?? 'ETH'}`} a={m} out={m.way === 'out'} ok={e.ok} />)}
        {!e.ok && (
          <span class="state-mark state-mark--danger" data-testid="activity-failed">
            <Glyph id="state-no" />
            {TEXTS.failed}
          </span>
        )}
      </span>
    </>
  )
  const long = amountsClass([...(a ? [amountText(a, out, e.ok)] : []), ...(e.moved ?? []).map((m) => amountText(m, m.way === 'out', e.ok))])
  const attrs = { class: long ? `activity-row ${long}` : 'activity-row', 'data-kind': e.kind, 'data-ok': e.ok ? undefined : 'false', 'data-hash': e.hash, 'data-testid': 'activity-row' }
  return e.explorer ? (
    <a {...attrs} href={e.explorer} target="_blank" rel="noreferrer noopener">
      {inner}
    </a>
  ) : (
    <div {...attrs}>{inner}</div>
  )
}

/** An amount on a row's right, as a row writes it (RowAmount; #202): one that came in in the text
 * colour after a plus, one that left muted after a minus, one of a failed transaction muted
 * without either, as nothing moved; exact in its title, a token's with its contract, and below
 * 0.000001 for a screen reader in its place. The sign is hidden from a screen reader, which hears
 * "received" or "sent" instead, unless the row's title says it already (`titled`). */
export function Moved(props: { a: ActivityAmount; out: boolean; ok: boolean; titled?: boolean }) {
  const { a, out, ok } = props
  const title = a.token ? TEXTS.tokenTitle(exactUnits(a.value, a.decimals), a.symbol, a.token) : undefined
  return (
    <span class={`activity-row__amount${!ok ? ' activity-row__amount--failed' : out ? ' activity-row__amount--out' : ''}`} data-testid="activity-amount" data-way={out ? 'out' : 'in'}>
      {ok && (
        <>
          {!props.titled && <span class="sr-only">{out ? TEXTS.way.out : TEXTS.way.in} </span>}
          <span aria-hidden="true">{signOf(a, out, ok)}</span>
        </>
      )}
      <RowAmount value={a.value} decimals={a.decimals} unit={a.symbol} how={out ? 'up' : 'down'} title={title} />
    </span>
  )
}

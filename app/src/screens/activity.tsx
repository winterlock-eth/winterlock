// Activity: a Safe's past transactions and the transfers in and out of it, newest first and by day,
// a page at a time, from Safe's Transaction Service (lib/activity.ts) while it is on in Settings.
// Each row opens the transaction on the chain's explorer in a new tab (design/components.css,
// "Activity"). Home's "Activity" row leads here.

import { useEffect, useState } from 'preact/hooks'
import { type Address, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { type ActivityEntry, type ActivityPage, byDay, readActivity } from '../lib/activity'
import { exactUnits } from '../lib/amounts'
import { chainById } from '../lib/chains'
import { SAFE_SERVICE_ID } from '../lib/services'
import { AddrPic, Amount, Glyph, HashCue, Screen, ShortAddr, icon } from '../ui'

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
  /** a token's amount, on hover: the exact amount and the token behind its symbol */
  tokenTitle: (exact: string, symbol: string, token: string) => `${exact} ${symbol}, the token at ${token}`,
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
                    <Row e={e} you={app.adminDevice?.owner} />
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

/** One entry: its direction mark, what happened (led by the other party's picture) over the other
 * party (where it is the member's own Winterlock signer `you`, the # after it) and the time, and
 * its amount; a link to the transaction on the explorer, where the chain names one. The picture
 * leads the title's line, which has room for it: beside the address, the time would wrap. */
function Row(props: { e: ActivityEntry; you?: string }) {
  const e = props.e
  const a = e.amount
  const out = e.kind === 'sent' || e.kind === 'call'
  const title = a?.token ? TEXTS.tokenTitle(exactUnits(a.value, a.decimals), a.symbol, a.token) : undefined
  const when = new Date(e.at)
  const inner = (
    <>
      <span class="activity-row__mark" aria-hidden="true">
        <svg class="activity-row__icon" focusable="false">
          <use href={icon(markOf(e))} />
        </svg>
      </span>
      <span class="activity-row__main">
        <span class="activity-row__title">
          {e.party && <AddrPic address={e.party} size={16} />}
          {titleOf(e)}
        </span>
        <span class="activity-row__meta">
          {e.party && (
            <>
              <ShortAddr value={e.party} />
              {!!props.you && isAddressEqual(e.party, props.you as Address) && <HashCue />}
              {' · '}
            </>
          )}
          <time dateTime={when.toISOString()}>{when.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })}</time>
        </span>
      </span>
      <span class="activity-row__side">
        {a && (
          <span class={`activity-row__amount${!e.ok ? ' activity-row__amount--failed' : out ? ' activity-row__amount--out' : ''}`} data-testid="activity-amount">
            {e.ok && out ? '−' : ''}
            <Amount value={a.value} decimals={a.decimals} unit={a.symbol} round={out ? 'up' : 'down'} title={title} />
          </span>
        )}
        {!e.ok && (
          <span class="state-mark state-mark--danger" data-testid="activity-failed">
            <Glyph id="state-no" />
            {TEXTS.failed}
          </span>
        )}
      </span>
    </>
  )
  const attrs = { class: 'activity-row', 'data-kind': e.kind, 'data-ok': e.ok ? undefined : 'false', 'data-hash': e.hash, 'data-testid': 'activity-row' }
  return e.explorer ? (
    <a {...attrs} href={e.explorer} target="_blank" rel="noreferrer noopener">
      {inner}
    </a>
  ) : (
    <div {...attrs}>{inner}</div>
  )
}

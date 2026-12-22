// The play page's options for the Safe's screens (Max, 22 Dec; play/states-safe-tries.ts), each drawn
// in the place src/tries.ts gives it on the wallet's own screens: Add a Safe with none found, the
// guide's before and after, the account open now in the account menu, a key for an account this wallet
// signs for, and a watched Safe's exposure on its Home. Nothing here is in the wallet.

import type { ComponentChildren } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { useApp } from '../app'
import { COPY_TEXTS, TEXTS as MENU } from '../lib/account-menu'
import { SafeCheckError, type SafeSigners, checkSafeSigners } from '../lib/safe-check'
import { shortAddress } from '../lib/wallet-view'
import { checkRoute } from '../screens/check'
import { JOIN_TEXTS, joinGuideRoute } from '../screens/join'
import type { GuideFacts, GuideNumbers, GuidePath } from '../screens/join-guide'
import { TEXTS as CHECK, checkWords, failureWords } from '../screens/safe-check'
import { Chevron, CopyIconButton, Glyph, ShortAddr, icon } from '../ui'

const CSS = `
.try-empty-row { display: grid; grid-template-columns: auto minmax(0, 1fr); align-items: center; gap: var(--space-4); }
.try-picture { width: var(--picture); height: var(--picture); border: var(--rule-w) dashed var(--field-edge); border-radius: var(--radius); }
.try-ask-row { display: flex; flex-wrap: wrap; align-items: center; gap: var(--space-1) var(--space-2); }
.try-ask-row > .switcher__copy { min-height: var(--target); margin-inline-start: calc(-1 * var(--space-1)); }
.try-last { order: 1; }

.try-numbers { display: inline-flex; align-items: center; gap: var(--space-2); font-variant-numeric: tabular-nums; font-weight: var(--weight-semibold); font-size: var(--text-label); line-height: var(--leading-label); color: var(--text-main); white-space: nowrap; }
.try-numbers > svg, .try-pair > svg { flex: none; width: var(--space-4); height: var(--space-4); color: var(--text-muted); }
.try-numbers__also { font-weight: var(--weight-regular); font-size: var(--text-small); color: var(--text-muted); }
.try-lines { display: flex; flex-wrap: wrap; align-items: center; gap: var(--space-1) var(--space-3); padding-block-start: var(--space-1); }
.try-lines > .bands { gap: var(--space-1); }
.try-pair { display: inline-flex; align-items: center; gap: var(--space-2); padding-block-start: var(--space-1); }
.try-pair__box { display: inline-flex; align-items: baseline; gap: var(--space-1); padding: 0 var(--space-2); border: var(--rule-w) solid var(--rule); border-radius: var(--radius); background: var(--tint-surface); font-size: var(--text-small); line-height: var(--leading-small); color: var(--text-muted); white-space: nowrap; }
.try-pair__box > b { font-size: var(--text-label); font-variant-numeric: tabular-nums; color: var(--text-main); }
.try-pair__box--after { border-color: var(--field-edge); }

.switcher__menu .try-open-edge { position: relative; background: var(--tint-hover); }
.switcher__menu .try-open-edge::before { content: ''; position: absolute; inset-block: 0; inset-inline-start: 0; width: var(--space-1); background: var(--text-main); }
.switcher__menu .try-open-ring .addr-pic { outline: var(--rule-w-strong) solid var(--text-main); outline-offset: var(--rule-w-strong); }

.try-key { display: inline-flex; flex: none; align-items: center; gap: var(--space-1); color: var(--text-muted); font-size: var(--text-small); font-weight: var(--weight-regular); line-height: var(--leading-small); white-space: nowrap; }
.try-key--signs { color: var(--text-amber); }
.try-key > svg { flex: none; width: var(--space-4); height: var(--space-4); }
.ready-over__line > .try-key, .note > .try-key, p.note .try-key { margin-inline-end: var(--space-1); vertical-align: text-bottom; }

.poster > .try-exposure { display: inline-flex; align-items: center; justify-content: center; min-height: var(--target); gap: var(--space-2); padding: 0; border: 0; background: none; color: var(--text-main); font: inherit; text-decoration: none; cursor: pointer; }
.poster > .try-exposure > .list-row__chevron { width: var(--space-4); height: var(--space-4); }
.try-exposure__again { text-decoration: underline; }
.poster > .try-exposure:is(a, button):hover { text-decoration: underline; }
.try-card { display: flex; flex-direction: column; gap: var(--space-3); padding: var(--space-4); border: var(--rule-w) solid var(--rule); border-radius: var(--radius); background: var(--tint-surface); }
.try-card > :is(p, h2) { margin: 0; }
.try-card > .btn { width: 100%; }
.try-card__head { display: flex; flex-wrap: wrap; align-items: center; justify-content: space-between; gap: var(--space-2) var(--space-3); }
.try-card__of { font-size: var(--text-small); line-height: var(--leading-small); color: var(--text-muted); }
.band[data-state="unknown"] { background: none; border: var(--rule-w) dashed var(--text-muted); }
`
const Style = () => <style>{CSS}</style>
const Icon = (props: { id: string }) => (
  <svg aria-hidden="true" focusable="false">
    <use href={icon(props.id)} />
  </svg>
)

// --- Add a Safe, none found ---

/** `field`: the address first, the list one quiet line under it; `ask`: what to do about it, your
 * signer's address to send; `row`: the list's own row, empty, where a Safe will stand. */
export function NoSafes(props: { look: 'field' | 'ask' | 'row'; owner: Address }) {
  const { look, owner } = props
  if (look === 'field')
    return (
      <p class="t-small t-muted try-last" data-testid="try-none">
        <Style />
        No Safe has your Winterlock signer yet. Once one adds it, it shows here.
      </p>
    )
  if (look === 'ask')
    return (
      <div class="join__group" data-testid="try-none">
        <Style />
        <h2 class="join__lead">No Safe has your signer yet</h2>
        <p class="t-small t-muted">Send your signer’s address to a Safe’s signers. Once they add it, the Safe shows here.</p>
        <div class="try-ask-row">
          <CopyIconButton text={owner} ariaLabel={`${COPY_TEXTS.copy}: ${shortAddress(owner)}`} class="switcher__meta switcher__copy" iconClass="switcher__copy-icon" testid="try-copy-signer">
            <ShortAddr value={owner} />
          </CopyIconButton>
        </div>
      </div>
    )
  return (
    <div class="join__group" data-testid="try-none">
      <Style />
      <h2 class="join__lead">{JOIN_TEXTS.yours}</h2>
      <ul class="list">
        <li class="list-row try-empty-row">
          <span class="try-picture" aria-hidden="true" />
          <span class="list-row__main">
            <span class="list-row__title">None yet</span>
            <span class="list-row__meta">A Safe shows here once it adds your Winterlock signer.</span>
          </span>
        </li>
      </ul>
    </div>
  )
}

// --- the guide's before and after ---

/** The threshold, the signers and how many of them are old, before a path and after it; null where
 * the path has nothing left to change. */
export function beforeAfter(path: GuidePath, f: GuideFacts, g: GuideNumbers): [[number, number, number], [number, number, number]] | null {
  const now: [number, number, number] = [g.t, g.n, g.old]
  if (path === 'add') return f.added ? null : [now, [g.t, g.addAfterN, g.old]]
  if (path === 'raise') return [now, [g.raiseTo, g.raiseAfterN, g.old]]
  if (f.replaced) return null
  return f.added && g.n === 2 && g.t === 1 && g.old === 1 ? [now, [1, 1, 0]] : [now, [g.t, g.n, g.oldLeft]]
}

const replacedWords = (path: GuidePath, g: GuideNumbers) => (path === 'rotate' && g.n > 1 ? `${g.toReplace} replaced` : null)

/** One look of the numbers: `arrow`, "3/5", the arrow, "3/6"; `bands`, a band for each signer after
 * it, a hash-based one amber; `pair`, two small boxes, Now and After. */
export function PathNumbers(props: { look: 'arrow' | 'bands' | 'pair'; path: GuidePath; f: GuideFacts; g: GuideNumbers }) {
  const { look, path, f, g } = props
  const is = beforeAfter(path, f, g)
  if (!is) return null
  const [[t, n], [toT, toN, toOld]] = is
  const also = replacedWords(path, g)
  const said = `${JOIN_TEXTS.of(t, n)} to ${JOIN_TEXTS.of(toT, toN)}${also ? `, ${also}` : ''}`
  return (
    <span data-testid="try-numbers">
      <Style />
      <span class="sr-only">{said}</span>
      {look === 'arrow' && (
        <span class="try-numbers" aria-hidden="true">
          {t}/{n}
          <Icon id="nav-arrow" />
          {toT}/{toN}
          {also && <span class="try-numbers__also">{also}</span>}
        </span>
      )}
      {look === 'bands' && (
        <span class="try-lines" aria-hidden="true">
          <span class="bands bands--small">
            {Array.from({ length: toN }, (_, i) => (
              <span key={i} class="band" data-state={i < toN - toOld ? 'signed' : undefined} />
            ))}
          </span>
          <span class="try-numbers">
            {toT}/{toN}
            <span class="try-numbers__also">{toN - toOld === 1 ? '1 hash-based' : `${toN - toOld} hash-based`}</span>
          </span>
        </span>
      )}
      {look === 'pair' && (
        <span class="try-pair" aria-hidden="true">
          <span class="try-pair__box">
            Now{' '}
            <b>
              {t}/{n}
            </b>
          </span>
          <Icon id="nav-arrow" />
          <span class="try-pair__box try-pair__box--after">
            After{' '}
            <b>
              {toT}/{toN}
            </b>
          </span>
        </span>
      )}
    </span>
  )
}

// --- the account open now ---

export const OPEN_ROWS: Record<'word' | 'edge' | 'ring', { mark: ComponentChildren; class?: string }> = {
  word: { mark: <span class="switcher__tag">Open now</span> },
  edge: {
    mark: (
      <span class="sr-only">
        <Style />
        Open now
      </span>
    ),
    class: 'try-open-edge',
  },
  ring: {
    mark: (
      <span class="sr-only">
        <Style />
        Open now
      </span>
    ),
    class: 'try-open-ring',
  },
}

// --- a key for an account this wallet signs for ---

/** The key, amber where this wallet is one of the account's signers; struck through and quiet where
 * it isn't. `words` beside it, or for a screen reader and in its tip alone. */
export function Key(props: { signs: boolean; words?: 'shown' | 'said' | 'none' }) {
  const text = props.signs ? 'You can sign' : 'Watching only'
  return (
    <span class={`try-key${props.signs ? ' try-key--signs' : ''}`} title={props.words === 'said' ? text : undefined} data-testid="try-key" data-signs={props.signs ? 'yes' : 'no'}>
      <Style />
      <Icon id={props.signs ? 'signer-here' : 'signer-not-here'} />
      {props.words !== 'none' && <span class={props.words === 'said' ? 'sr-only' : undefined}>{text}</span>}
    </span>
  )
}

// --- a watched Safe's exposure on its Home ---

export type ExposureLook = 'row' | 'card' | 'balance'
/** How the state's check goes: read for real on the sample chain, or held at reading or failed. */
export type ExposureRun = 'read' | 'reading' | 'failed'

type Answer = { kind: 'reading' } | { kind: 'failed'; text: string; retry: boolean } | { kind: 'read'; result: SafeSigners }

/** The Safe's check, run as its Home opens, with nothing to tap. */
function useExposure(chain: number, safe: Address, run: ExposureRun): [Answer, () => void] {
  const { env, safeAccount } = useApp()
  const [answer, setAnswer] = useState<Answer>({ kind: 'reading' })
  const [round, setRound] = useState(0)
  useEffect(() => {
    let live = true
    setAnswer({ kind: 'reading' })
    if (run === 'reading') return
    const read = run === 'failed' ? Promise.reject(new SafeCheckError('rpc', 'unreachable')) : checkSafeSigners(chain, safe, { db: env.db, you: safeAccount?.owner })
    read.then(
      (result) => live && setAnswer({ kind: 'read', result }),
      (e) => live && setAnswer({ kind: 'failed', ...failureWords(e, chain) }),
    )
    return () => {
      live = false
    }
  }, [chain, safe, round])
  return [answer, () => setRound(round + 1)]
}

const GLYPHS = { protected: 'state-yes', danger: 'state-no', unknown: 'state-unknown' } as const

/** What the check found, in the check's own words: the state's mark, the sentence under it, and the
 * one way on, into the guide only where the check found the Safe exposed. */
function exposureOf(result: SafeSigners) {
  const w = checkWords(result)
  const { chain, safe, threshold } = result
  const n = result.signers.length
  const old = result.signers.filter((s) => s.quantumSafe === false).length
  const unknown = result.signers.filter((s) => s.quantumSafe === null).length
  const check = { href: `#${checkRoute(chain, safe)}`, text: 'See the check', short: 'See why' }
  if (w.verdict.kind === 'not-protected')
    return {
      state: 'danger' as const,
      title: w.verdict.title,
      line: old === n ? CHECK.noneSafe(n) : `${old} of its ${n} signers can sign without a hash-based one.`,
      way: { href: `#${joinGuideRoute(chain, safe)}`, text: JOIN_TEXTS.seeGuide, short: 'Protect it' },
    }
  if (w.verdict.kind === 'protected') return { state: 'protected' as const, title: w.verdict.title, line: `Any ${threshold} that sign include one designed to resist quantum computers.`, way: check }
  return { state: 'unknown' as const, title: w.verdict.title, line: unknown ? `The check can’t tell how ${unknown === 1 ? 'one of its signers signs' : `${unknown} of its signers sign`}.` : 'The check can’t judge this Safe.', way: check }
}

/** `row`: a line of its own after the round actions, as Pending transactions has; `card`: the
 * signers as bands, the answer, one sentence and a button; `balance`: one line under the balance. */
export function Exposure(props: { look: ExposureLook; run: ExposureRun; chain: number; safe: Address }) {
  const { look } = props
  const [a, again] = useExposure(props.chain, props.safe, props.run)
  const x = a.kind === 'read' ? exposureOf(a.result) : null
  const loading = (
    <span class="bands bands--small bands--loading" aria-hidden="true">
      {Array.from({ length: 5 }, (_, i) => (
        <span key={i} class="band" />
      ))}
    </span>
  )
  const mark = x && (
    <span class={`state-mark state-mark--${x.state}${look === 'row' && x.state !== 'protected' ? ' state-mark--chip' : ''}`}>
      <Glyph id={GLYPHS[x.state]} />
      {/* on its own under the balance, “Can’t tell” wouldn't say what */}
      {look === 'balance' && x.state === 'unknown' ? 'Exposure: can’t tell' : x.title}
    </span>
  )
  const data = { 'data-testid': 'try-exposure', 'data-look': look, 'data-state': x?.state ?? a.kind }
  if (look === 'balance') {
    if (x)
      return (
        <a class="try-exposure" href={x.way.href} {...data}>
          <Style />
          {mark}
          <span class="sr-only">. {x.way.text}</span>
          <Chevron />
        </a>
      )
    return a.kind === 'failed' ? (
      <button type="button" class="try-exposure" onClick={again} {...data}>
        <Style />
        <span class="state-mark state-mark--unknown">Exposure not checked</span>
        <span class="t-small try-exposure__again">{CHECK.checkAgain}</span>
      </button>
    ) : (
      <span class="try-exposure t-small t-muted" role="status" {...data}>
        <Style />
        {loading} {CHECK.reading}…
      </span>
    )
  }
  if (look === 'row')
    return (
      <section class="pending-block" aria-label={MENU.exposure} {...data}>
        <Style />
        <h2 class="pending-block__head">{MENU.exposure}</h2>
        <ul class="list">
          <li>
            {x ? (
              <a class="list-row list-row--link" href={x.way.href}>
                <span class="list-row__main">
                  <span class="pending-block__line">
                    {mark}
                    <span class="pending-block__review">
                      {x.way.short}
                      <Chevron />
                    </span>
                  </span>
                </span>
              </a>
            ) : a.kind === 'failed' ? (
              <button type="button" class="list-row list-row--link" onClick={again}>
                <span class="list-row__main">
                  <span class="pending-block__line">
                    <span class="state-mark state-mark--unknown state-mark--chip">
                      <Glyph id="state-unknown" />
                      Not checked
                    </span>
                    <span class="pending-block__review">{CHECK.checkAgain}</span>
                  </span>
                  <span class="list-row__meta">{a.text}</span>
                </span>
              </button>
            ) : (
              <span class="list-row" role="status">
                <span class="list-row__main">
                  <span class="pending-block__line t-small t-muted">
                    {loading} {CHECK.reading}…
                  </span>
                </span>
              </span>
            )}
          </li>
        </ul>
      </section>
    )
  return (
    <section class="try-card" aria-label={MENU.exposure} {...data}>
      <Style />
      {a.kind === 'read' && x ? (
        <>
          <div class="try-card__head">
            <span class="bands bands--small" aria-hidden="true">
              {a.result.signers.map((s) => (
                <span key={s.address} class="band" data-state={s.quantumSafe === true ? 'signed' : s.quantumSafe === false ? 'danger' : 'unknown'} />
              ))}
            </span>
            <span class="try-card__of">
              {JOIN_TEXTS.of(a.result.threshold, a.result.signers.length)} {CHECK.needs(a.result.signers.length)}
            </span>
          </div>
          <h2 class={`state-mark state-mark--${x.state}`}>
            <Glyph id={GLYPHS[x.state]} />
            {x.title}
          </h2>
          <p class="t-small t-muted">{x.line}</p>
          <a class="btn btn--secondary" href={x.way.href}>
            {x.way.text}
          </a>
        </>
      ) : a.kind === 'failed' ? (
        <>
          <h2 class="state-mark state-mark--unknown">
            <Glyph id="state-unknown" />
            Exposure not checked
          </h2>
          <p class="t-small t-muted">{a.text}</p>
          <button type="button" class="btn btn--secondary" onClick={again}>
            {CHECK.checkAgain}
          </button>
        </>
      ) : (
        <p class="t-small t-muted pending-block__line" role="status">
          {loading} {CHECK.reading}…
        </p>
      )}
    </section>
  )
}

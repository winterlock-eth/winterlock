// The play page's options for the Safe's screens (Max, 23 Dec; play/states-safe-tries.ts), each drawn
// in the place src/tries.ts gives it on the wallet's own screens: Add a Safe with none found, a
// watched Safe's exposure on its Home or in the bar's menu, and where a watched Safe says "View only"
// and how it asks for the member to be added. Nothing here is in the wallet.

import type { ComponentChildren } from 'preact'
import { useState } from 'preact/hooks'
import type { Address } from 'viem'
import { useApp } from '../app'
import { TEXTS as MENU } from '../lib/account-menu'
import { SafeCheckError, type SafeSigners, checkSafeSigners } from '../lib/safe-check'
import { ASK_TEAM_TEXTS, KEY_TEXTS, SignerCopy } from '../screens/ask-team'
import { checkRoute } from '../screens/check'
import { joinGuideRoute } from '../screens/join'
import { TEXTS as CHECK, checkWords, failureWords } from '../screens/safe-check'
import { readAt } from '../screens/safe-home'
import { Chevron, Glyph, icon } from '../ui'

const CSS = `
.try-line { display: flex; flex-wrap: wrap; align-items: center; gap: 0 var(--space-2); margin: 0; padding-inline: var(--space-2); font-size: var(--text-small); line-height: var(--leading-small); color: var(--text-muted); }
.try-link { min-height: var(--target); padding: 0; border: 0; background: none; color: var(--text-main); font: inherit; text-decoration: underline; cursor: pointer; }
.try-line:has(> .try-link) { margin-block: calc(-1 * var(--space-2)); }
.pending-block + .try-exposure { margin-block-start: calc(-1 * var(--space-2)); }
.menu__item:has(> .try-mark) { flex-wrap: wrap; column-gap: var(--space-2); }
.try-mark { display: inline-flex; }
.try-mark > svg { width: var(--space-4); height: var(--space-4); }
.try-mark__line { flex: 1 0 100%; font-size: var(--text-small); line-height: var(--leading-small); color: var(--text-muted); }
.try-view { display: inline-flex; align-items: center; justify-content: center; gap: var(--space-1); margin: 0; font-size: var(--text-small); line-height: var(--leading-small); color: var(--text-muted); }
.try-view > svg { flex: none; width: var(--space-4); height: var(--space-4); }
.try-view--above { margin-block-end: calc(-1 * var(--space-2)); }
.poster:has(> .try-view--corner) { position: relative; }
.try-view--corner { position: absolute; inset-block-start: calc(-1 * var(--space-3)); inset-inline-end: 0; }
.try-ask { display: flex; flex-direction: column; gap: var(--space-3); padding: var(--space-4); border: var(--rule-w) solid var(--rule); border-radius: var(--radius); background: var(--tint-surface); }
.try-ask > :is(h2, p) { margin: 0; }
.try-ask-row { border-block: var(--rule-w) solid var(--rule); }
.try-ask-row .list-row { border: 0; }
`
const Style = () => <style>{CSS}</style>
const Icon = (props: { id: string }) => (
  <svg aria-hidden="true" focusable="false">
    <use href={icon(props.id)} />
  </svg>
)

// --- Add a Safe, none found ---

/** `field`: the address first, the list one quiet line under it. `watch`: start by watching a Safe,
 * and under the field, folded, what to send the team to sign for one. `after`: the same start, and
 * the asking left for after the Safe is added, which it says. */
export function NoSafes(props: { look: 'field' | 'watch' | 'after'; at: 'top' | 'foot'; signer: Address }) {
  const { look, at } = props
  if (at === 'top')
    return look === 'field' ? null : (
      <div class="join__group" data-testid="try-none">
        <h2 class="join__lead">Start by watching a Safe</h2>
        <p class="t-small t-muted">See its balance and activity here. You don’t have to be one of its signers.</p>
      </div>
    )
  if (look === 'field')
    return (
      <p class="t-small t-muted" data-testid="try-none">
        No Safe has your Winterlock signer yet. Once one adds it, it shows here.
      </p>
    )
  if (look === 'after')
    return (
      <p class="t-small t-muted" data-testid="try-none-later">
        Want to sign for it too? Once it’s added, you can choose to add your signer.
      </p>
    )
  return (
    <details class="disclosure disclosure--link" data-testid="try-none-later">
      <summary class="disclosure__summary">
        <span class="disclosure__link">Want to sign for one?</span>
      </summary>
      <div class="disclosure__body join__group">
        <p class="t-small">{ASK_TEAM_TEXTS.how}</p>
        <SignerCopy signer={props.signer} />
      </div>
    </details>
  )
}

/** The question once a Safe is watched, in the words of the flow that starts by watching. */
export const WATCHED = {
  title: 'Add your signer too?',
  lead: 'You’re watching this Safe now. You can see it, but not sign for it.',
  yes: 'I’m one of its signers',
  yesMeta: 'See how to add your Winterlock signer with the wallet you sign with today.',
  no: 'Ask its signers',
  noMeta: 'Get your signer’s address to send to them.',
  later: 'No, just watch',
}

// --- a watched Safe's exposure, only when asked ---

/** What the check answered, and when. `old`: from an earlier time the wallet was open. */
type Answer = { kind: 'none' } | { kind: 'reading' } | { kind: 'failed'; text: string } | { kind: 'read'; result: SafeSigners; at: number; old?: boolean }

/** How the state's check goes: read on the sample chain, held at reading, failed; `kept`: an answer
 * of three days ago is there already, read as the sample is made. */
export type ExposureRun = 'read' | 'reading' | 'failed'

const GLYPHS = { protected: 'state-yes', danger: 'state-no', unknown: 'state-unknown' } as const

/** What the check found, in the check's own words, and the one way on: into the guide only where it
 * found the Safe exposed. */
export function exposureOf(result: SafeSigners) {
  const { verdict } = checkWords(result)
  const { chain, safe } = result
  if (verdict.kind === 'not-protected') return { state: 'danger' as const, title: verdict.title, way: { href: `#${joinGuideRoute(chain, safe)}`, text: 'Protect it' } }
  return { state: verdict.kind === 'protected' ? ('protected' as const) : ('unknown' as const), title: verdict.title, way: { href: `#${checkRoute(chain, safe)}`, text: 'See why' } }
}

/** A row after the round actions and what waits, as Pending transactions has: "Not checked yet" and
 * Check; then the answer with its time and Check again. An answer from before is said to be old, in
 * the quiet ink, and its way on is to check again. */
export function Exposure(props: { run: ExposureRun; kept?: { result: SafeSigners; at: number }; chain: number; safe: Address }) {
  const { env, safeAccount } = useApp()
  const { chain, safe, run } = props
  const [a, setAnswer] = useState<Answer>(props.kept ? { kind: 'read', old: true, ...props.kept } : { kind: 'none' })
  const check = () => {
    setAnswer({ kind: 'reading' })
    if (run === 'reading') return
    const read = run === 'failed' ? Promise.reject(new SafeCheckError('rpc', 'unreachable')) : checkSafeSigners(chain, safe, { db: env.db, you: safeAccount?.owner })
    read.then(
      (result) => setAnswer({ kind: 'read', result, at: Date.now() }),
      (e) => setAnswer({ kind: 'failed', text: failureWords(e, chain).text }),
    )
  }
  const x = a.kind === 'read' ? exposureOf(a.result) : null
  const old = a.kind === 'read' && !!a.old
  const mark = (state: 'protected' | 'danger' | 'unknown', glyph: ComponentChildren, words: string) => (
    <span class={`state-mark state-mark--${state} state-mark--chip`}>
      {glyph}
      {words}
    </span>
  )
  const line = (chip: ComponentChildren, way?: string) => (
    <span class="list-row__main">
      <span class="pending-block__line">
        {chip}
        {way && (
          <span class="pending-block__review">
            {way}
            <Chevron />
          </span>
        )}
      </span>
    </span>
  )
  return (
    <section class="pending-block try-exposure" aria-label={MENU.exposure} data-testid="try-exposure" data-state={x?.state ?? a.kind} data-old={old ? 'yes' : undefined}>
      <Style />
      <h2 class="pending-block__head">{MENU.exposure}</h2>
      <ul class="list">
        <li>
          {a.kind === 'reading' ? (
            <span class="list-row" role="status">
              <span class="list-row__main">
                <span class="pending-block__line t-small t-muted">
                  <span class="bands bands--small bands--loading" aria-hidden="true">
                    {Array.from({ length: 5 }, (_, i) => (
                      <span key={i} class="band" />
                    ))}
                  </span>
                  {CHECK.reading}…
                </span>
              </span>
            </span>
          ) : x && !old ? (
            <a class="list-row list-row--link" href={x.way.href}>
              {line(mark(x.state, <Glyph id={GLYPHS[x.state]} />, x.title), x.way.text)}
            </a>
          ) : (
            <button type="button" class="list-row list-row--link" data-testid="try-check" onClick={check}>
              {line(mark('unknown', x && <Glyph id={GLYPHS[x.state]} />, x ? x.title : 'Not checked yet'), x || a.kind === 'failed' ? CHECK.checkAgain : 'Check')}
            </button>
          )}
        </li>
      </ul>
      {a.kind === 'failed' && <p class="try-line">{a.text}</p>}
      {a.kind === 'read' && (
        <p class="try-line" data-testid="try-checked-at">
          {old ? `Checked ${readAt(a.at)}. It may have changed since.` : `Checked ${readAt(a.at)}`}
          {!old && (
            <button type="button" class="try-link" data-testid="try-check" onClick={check}>
              {CHECK.checkAgain}
            </button>
          )}
        </p>
      )}
    </section>
  )
}

/** The same in "This Safe" of the bar's menu: after "Exposure check" its mark, and under it the
 * answer in words with its time; an `old` answer's mark in the quiet ink. The row opens the check,
 * which reads the Safe anew. */
export function ExposureInMenu(props: { found: 'none' | { result: SafeSigners; at: number; old: boolean } }) {
  const { found } = props
  const x = found === 'none' ? null : exposureOf(found.result)
  return (
    <>
      <Style />
      <span class={`try-mark${x && found !== 'none' ? ` state-mark state-mark--${found.old ? 'unknown' : x.state}` : ' t-muted'}`} data-testid="try-menu-mark" data-state={x?.state ?? 'none'}>
        {x ? <Glyph id={GLYPHS[x.state]} /> : <Icon id="token-show" />}
      </span>
      <span class="try-mark__line">{found === 'none' ? 'Not checked yet' : `${x!.title}, checked ${readAt(found.at)}${found.old ? '. It may have changed.' : ''}`}</span>
    </>
  )
}

// --- a watched Safe's Home: "View only", and asking to be added ---

export type ViewOnlyLook = 'above' | 'corner' | 'row'

/** `above`: small over the round actions, and at the end the asking open, the signer to send in it.
 * `corner`: at Home's top right, and at the end one row that opens what Send opens. `row`: one row
 * over the round actions that says both, and nothing at the end. */
export function ViewOnly(props: { look: ViewOnlyLook; at: 'corner' | 'actions' | 'foot'; ask: () => void; signer: Address }) {
  const { look, at, ask } = props
  const words = (place: string) => (
    <p class={`try-view try-view--${place}`} data-testid="try-view-only">
      <Style />
      <Icon id="signer-not-here" />
      {KEY_TEXTS.watching}
    </p>
  )
  const row = (title: ComponentChildren, side?: ComponentChildren) => (
    <div class="try-ask-row" data-testid="try-ask">
      <Style />
      <button type="button" class="list-row list-row--link" data-testid="try-ask-open" onClick={ask}>
        <span class="list-row__main">{title}</span>
        {side ?? <Chevron />}
      </button>
    </div>
  )
  if (look === 'above' && at === 'actions') return words('above')
  if (look === 'corner' && at === 'corner') return words('corner')
  if (look === 'row' && at === 'actions')
    return row(
      <span class="pending-block__line" data-testid="try-view-only">
        <span class="try-view">
          <Icon id="signer-not-here" />
          {KEY_TEXTS.watching}
        </span>
        <span class="pending-block__review">
          Ask to be added
          <Chevron />
        </span>
      </span>,
      <span />,
    )
  if (at !== 'foot' || look === 'row') return null
  if (look === 'corner') return row(<span class="list-row__title">{ASK_TEAM_TEXTS.title}</span>)
  return (
    <section class="try-ask" aria-label={ASK_TEAM_TEXTS.title} data-testid="try-ask">
      <h2 class="panel__title">{ASK_TEAM_TEXTS.title}</h2>
      <SignerCopy signer={props.signer} />
      <p class="t-small t-muted">{ASK_TEAM_TEXTS.how}</p>
    </section>
  )
}

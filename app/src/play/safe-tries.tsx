// The play page's options for a watched Safe's Home (Max, 23 Dec; play/states-safe-tries.ts), each
// drawn in the place src/tries.ts gives it on the wallet's own screen: where it says "View only" and
// how it asks for the member to be added. Nothing here is in the wallet.

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { ASK_TEAM_TEXTS, KEY_TEXTS } from '../screens/ask-team'
import { AddrFull, Chevron, icon } from '../ui'

const CSS = `
.try-view { display: inline-flex; align-items: center; justify-content: center; gap: var(--space-1); margin: 0; font-size: var(--text-small); line-height: var(--leading-small); color: var(--text-muted); }
.try-view > svg { flex: none; width: var(--space-4); height: var(--space-4); }
.try-view--free > svg { margin-block-end: calc((1lh - var(--space-4)) / 2); }
.try-view--above { margin-block-end: calc(-1 * var(--space-2)); }
.try-view--free { align-items: flex-end; height: 0; margin-block-end: calc(-1 * var(--space-5)); transform: translateY(calc(-1 * var(--space-2))); }
.poster:has(> .try-view--corner) { position: relative; }
.try-view--corner { position: absolute; inset-block-start: calc(-1 * var(--space-3)); inset-inline-end: 0; }
.try-ask { display: flex; flex-direction: column; gap: var(--space-3); padding: var(--space-4); border: var(--rule-w) solid var(--rule); border-radius: var(--radius); background: var(--tint-surface); }
.try-ask > :is(h2, p) { margin: 0; }
.try-ask-row { border-block: var(--rule-w) solid var(--rule); }
.try-ask-row .list-row { border: 0; }
`
const Style = () => <style>{CSS}</style>

export type ViewOnlyLook = 'above' | 'free' | 'corner'

/** `above`: small over the round actions, on a line of its own; `free`: the same in the free room
 * between the horizon and the round actions, which stay where every Home has them; both with the
 * asking open at the end, the signer to send in it. `corner`: at Home's top right, and at the end one
 * row that opens what Send opens. */
export function ViewOnly(props: { look: ViewOnlyLook; at: 'corner' | 'actions' | 'foot'; ask: () => void; signer: Address }): ComponentChildren {
  const { look, at, ask } = props
  if (at === (look === 'corner' ? 'corner' : 'actions'))
    return (
      <p class={`try-view try-view--${look}`} data-testid="try-view-only">
        <Style />
        <svg aria-hidden="true" focusable="false">
          <use href={icon('signer-not-here')} />
        </svg>
        {KEY_TEXTS.watching}
      </p>
    )
  if (at !== 'foot') return null
  if (look === 'corner')
    return (
      <div class="try-ask-row" data-testid="try-ask">
        <button type="button" class="list-row list-row--link" data-testid="try-ask-open" onClick={ask}>
          <span class="list-row__main">
            <span class="list-row__title">{ASK_TEAM_TEXTS.title}</span>
          </span>
          <Chevron />
        </button>
      </div>
    )
  return (
    <section class="try-ask" aria-label={ASK_TEAM_TEXTS.title} data-testid="try-ask">
      <h2 class="panel__title">{ASK_TEAM_TEXTS.title}</h2>
      <AddrFull value={props.signer} name={ASK_TEAM_TEXTS.signer} testid="signer-address" copyTestid="signer-copy-icon" />
      <p class="t-small t-muted">{ASK_TEAM_TEXTS.how}</p>
    </section>
  )
}

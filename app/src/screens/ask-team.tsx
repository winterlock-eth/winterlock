// A Safe the member only watches (Max, 23 Dec, Q393): what Send opens on its Home, "Ask your team to
// add you", a dialog over Home with the member's signer to send to one of the Safe's signers. It
// signs nothing and leads into no review. And the key that says who signs (Q374, Q395;
// design/components.css, 27): crossed out on a Safe only watched, amber beside "You can sign" alone.

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { AddrFull, icon } from '../ui'
import { OverModal } from './ready-over'

export const ASK_TEAM_TEXTS = {
  title: 'Ask your team to add you',
  why: 'You only watch this Safe, so you can’t send from it.',
  how: 'Send this address to one of its signers and ask them to add it as a signer.',
  signer: 'Your Winterlock signer',
  done: 'Done',
}

export const KEY_TEXTS = { signs: 'You can sign', watching: 'View only' }

/** Whether the member signs for a Safe: crossed out and quiet, its words in the tip and for a screen
 * reader; `signs`, amber, with its words beside it. */
export function SignKey(props: { signs?: boolean }) {
  const words = props.signs ? KEY_TEXTS.signs : KEY_TEXTS.watching
  return (
    <span class={props.signs ? 'sign-key sign-key--signs' : 'sign-key'} title={props.signs ? undefined : words} data-testid="sign-key" data-signs={props.signs ? 'yes' : 'no'}>
      <svg aria-hidden="true" focusable="false">
        <use href={icon(props.signs ? 'signer-here' : 'signer-not-here')} />
      </svg>
      {props.signs ? words : <span class="sr-only">{words}</span>}
    </span>
  )
}

/** "View only" on a watched Safe's Home, in the free room over its round actions, which stay where
 * every Home has them (Max, Q412). */
export function ViewOnly() {
  return (
    <p class="view-only" data-testid="view-only">
      <svg aria-hidden="true" focusable="false">
        <use href={icon('signer-not-here')} />
      </svg>
      {KEY_TEXTS.watching}
    </p>
  )
}

/** At the end of that Home: the signer to send to one of the Safe's signers. */
export function AskTeamPanel(props: { signer: Address }) {
  const T = ASK_TEAM_TEXTS
  return (
    <section class="ask-team" aria-label={T.title} data-testid="not-owner">
      <h2 class="panel__title">{T.title}</h2>
      <AddrFull value={props.signer} name={T.signer} testid="not-owner-signer" copyTestid="not-owner-copy" />
      <p class="t-small t-muted">{T.how}</p>
    </section>
  )
}

/** The dialog over Home (`under`), closed by Done or Escape. */
export function AskTeam(props: { open: boolean; onClose: () => void; signer: Address; under: ComponentChildren }) {
  const T = ASK_TEAM_TEXTS
  return (
    <OverModal open={props.open} onClose={props.onClose} labelledBy="ask-team-title" testid="ask-team" panelClass="ask-over__panel" under={props.under}>
      <h2 class="ready-over__title" id="ask-team-title">
        {T.title}
      </h2>
      <p>{T.why}</p>
      <AddrFull value={props.signer} name={T.signer} testid="signer-address" copyTestid="signer-copy-icon" />
      <p>{T.how}</p>
      <button type="button" class="btn btn--primary" data-testid="ask-team-done" onClick={props.onClose}>
        {T.done}
      </button>
    </OverModal>
  )
}

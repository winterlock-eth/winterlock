// A Safe the member only watches (Max, 23 Dec, Q393): what Send opens on its Home, "Ask your team to
// add you", a dialog over Home with the member's signer to send to one of the Safe's signers. It
// signs nothing and leads into no review. And the key that says who signs (Q374, Q395;
// design/components.css, 27): crossed out on a Safe only watched, amber beside "You can sign" alone.

import type { ComponentChildren } from 'preact'
import type { Address } from 'viem'
import { AddrBlocks, AddrPic, CopyIconButton, icon } from '../ui'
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

/** The member's signer to send, as Send's review shows a recipient: its picture, its name, its
 * address whole, and the copy icon right beside it. */
export function SignerCopy(props: { signer: Address }) {
  return (
    <div class="signer-copy" data-testid="signer-copy">
      <div class="signer-copy__row">
        <AddrPic address={props.signer} size={32} />
        <p class="signer-copy__name">{ASK_TEAM_TEXTS.signer}</p>
        <AddrBlocks value={props.signer} testid="signer-address" whole />
        <CopyIconButton text={props.signer} class="menu-button addr-copy" iconClass="menu-button__icon" testid="signer-copy-icon" />
      </div>
    </div>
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
      <SignerCopy signer={props.signer} />
      <p>{T.how}</p>
      <button type="button" class="btn btn--primary" data-testid="ask-team-done" onClick={props.onClose}>
        {T.done}
      </button>
    </OverModal>
  )
}

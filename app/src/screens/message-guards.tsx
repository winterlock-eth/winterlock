// The message screen's guards (lib/message-guards.ts, lib/no-1271.ts), on screens/dapp-ask.tsx: a
// refused message with its reason, a warning on 32 bytes, a dapp on Winterlock's list of those that
// don't take a Safe's signature, and the buttons each leaves the member. A refused request opens as
// a refusal: its heading, reason and Close first, the request's data folded under them (#81). An
// unlimited permit is held to sign, as 32 bytes are, and on both Reject is the first button (#80,
// #81, #94).

import type { ComponentChildren } from 'preact'
import { permitUnlimited, suppliesIn } from '../lib/approvals'
import { type Ask, asksFor, reject } from '../lib/dapp-ext'
import { closeRefused } from '../lib/message-guards'
import { no1271For } from '../lib/no-1271'
import { FootBox, HoldButton, Panel, ScreenFoot, SignButton } from '../ui'
import type { PermitReads } from './approvals'

type MessageWant = Extract<Ask['want'], { kind: 'message' }>

/** The sentences #81 added or changed here, in one place (wl-market reads them). `who`: "site" or
 * "dapp". */
export const TEXTS = {
  /** a refused request's screen title and the bar on other screens, after "A site" or the site's
   * name, in place of "asks for a signature" (#94 point 1) */
  refusedAsks: 'asked for a signature Winterlock doesn’t give',
  /** a refused request's heading (data-testid="dapp-refusal") */
  refusedTitle: 'Winterlock doesn’t sign this',
  /** under the reason, where the site hears it (data-testid="dapp-refusal-next", data-told="yes") */
  nextTold: (who: string) => `Nothing was signed. Close it, and the ${who} is told why. If you expected this request, the ${who} has to ask in another form: Winterlock won’t sign this one.`,
  /** where the reason is about the member's own accounts (data-testid="dapp-refusal-next", data-told="no") */
  nextPrivate: (who: string) =>
    `Nothing was signed. Close it, and the ${who} is told only that you rejected it: the reason is about your own accounts, and stays here. If you expected this request, the ${who} has to ask in another form: Winterlock won’t sign this one.`,
  close: 'Close',
  /** the fold with the request's data (data-testid="dapp-refusal-request") */
  whatAsked: (who: string) => `What the ${who} asked to sign`,
  /** in that fold: the account it was asked of */
  askedOf: (it: string) => `Asked of ${it}`,
  /** the hold that signs past a warning: 32 bytes, an unlimited permit (data-testid="dapp-sign-hold") */
  hold: 'Hold to sign anyway',
}

/** What a request asks for, after its sender's name (lib/dapp-ext.ts, asksFor), in the panel's title
 * and the bar: a message Winterlock refuses says so from the start (#94 point 1). */
export function asksOrRefused(a: Ask): string {
  return a.want.kind === 'message' && a.want.check?.refused ? TEXTS.refusedAsks : asksFor(a.want)
}

/** What the checks found, above the buttons: 32 bytes, a dapp on the list. A refused request is
 * RefusedMessage's. */
export function MessageNotes(props: { a: Ask }) {
  const w = props.a.want as MessageWant
  const who = props.a.via ? 'dapp' : 'site'
  const listed = no1271For(props.a.origin)
  if (w.check?.refused) return null
  // danger notes at the body's size: warnings that protect, on screen, never folded
  return (
    <>
      {w.check?.hashLike && (
        <div class="note note--danger">
          <p class="error" data-testid="dapp-hash-like">
            This message is 32 bytes long, the length of a hash. A {who} can have you sign the hash of something it doesn’t show you, such as an order or a transaction, and the signature may
            approve it. Sign it only if you know what it is the hash of.
          </p>
        </div>
      )}
      {listed && (
        <div class="note note--danger">
          <p class="error" data-testid="dapp-no-1271">
            {listed.name} is on Winterlock’s list of dapps that don’t take a Safe’s signature (EIP-1271): {listed.note} (last checked {listed.lastChecked},{' '}
            <a href={listed.source} target="_blank" rel="noreferrer noopener">
              source
            </a>
            ). This signature likely won’t work there.
          </p>
        </div>
      )}
    </>
  )
}

/**
 * A refused message, as a refusal (#81): the heading and reason first, Close at hand, and what the
 * site asked folded under them (`children`, with `account`, the account it was asked of). Closed,
 * the site hears why with -32602 (closeRefused); one refused for what this browser knows
 * (`privately`) is answered as a rejection, 4001, so that the site doesn't learn it. Either way the
 * panel goes straight on, with no answer's screen.
 */
export function RefusedMessage(props: { a: Ask; account: ComponentChildren; children: ComponentChildren }) {
  const w = props.a.want as MessageWant
  const refused = w.check!.refused!
  const who = props.a.via ? 'dapp' : 'site'
  const told = !w.check?.privately
  return (
    <>
      <Panel title={TEXTS.refusedTitle} tone="danger" testid="dapp-refusal">
        <p class="error" data-testid="dapp-refusal-reason">
          {refused}
        </p>
        <p class="t-small" data-testid="dapp-refusal-next" data-told={told ? 'yes' : 'no'}>
          {told ? TEXTS.nextTold(who) : TEXTS.nextPrivate(who)}
        </p>
        <details class="disclosure" data-testid="dapp-refusal-request">
          <summary class="disclosure__summary">{TEXTS.whatAsked(who)}</summary>
          <div class="disclosure__body">
            {props.account}
            {props.children}
          </div>
        </details>
      </Panel>
      {/* the last call, pinned, out of the note's bar (design/components.css, 28); straight on, with
          no answer's screen: the refusal said what happens (lib/message-guards.ts) */}
      <ScreenFoot testid="dapp-foot">
        <button class="btn btn--primary" type="button" data-testid="dapp-close" onClick={() => closeRefused(props.a, w.check!)}>
          {TEXTS.close}
        </button>
      </ScreenFoot>
    </>
  )
}

/** The buttons of a message Winterlock signs: hold to sign on 32 bytes and on an unlimited permit
 * (the largest numbers, or more than the token's total supply: #89), the hold a secondary button
 * beside a first Reject on both (#94 point 5); otherwise Sign. Each asks for the passkey where one
 * locks the wallet (ui.tsx). A permit's Sign waits, disabled, until its tokens'
 * supplies are read (`reads`): whether it is unlimited in practice isn't known before. `foot`: the
 * request's sheet, whose foot they are (ui.tsx, FootBox). */
export function MessageButtons(props: { a: Ask; reads: PermitReads; onSign: () => void; onReject?: () => void; disabled?: boolean; foot?: boolean }) {
  const w = props.a.want as MessageWant
  if (w.check?.refused) return null
  const permit = w.view.typed?.permit
  const hold = w.check?.hashLike ? 'hash' : permit && permitUnlimited(permit, suppliesIn(props.reads.tokens)) ? 'unlimited' : undefined
  const waiting = !hold && !!permit && !props.reads.settled
  const buttons = (
    <>
      {hold ? (
        <HoldButton key={props.a.id} label={TEXTS.hold} testid="dapp-sign-hold" signs tone="secondary" disabled={props.disabled} onDone={props.onSign} />
      ) : (
        <SignButton key={props.a.id} label="Sign" asks="Sign message" testid="dapp-sign" disabled={waiting || props.disabled} onDone={props.onSign} />
      )}
      {/* past the warning of 32 bytes or an unlimited permit, Reject is the first button */}
      <button type="button" class={hold ? 'btn btn--primary' : 'btn btn--secondary'} data-testid="dapp-reject" disabled={props.disabled} onClick={props.onReject ?? (() => reject(props.a))}>
        Reject
      </button>
    </>
  )
  const data = { hold, waiting: waiting ? 'supply' : undefined }
  return props.foot ? (
    <FootBox testid="dapp-buttons" data={data}>
      {buttons}
    </FootBox>
  ) : (
    <div class="actions row" data-testid="dapp-buttons" data-hold={data.hold} data-waiting={data.waiting}>
      {buttons}
    </div>
  )
}

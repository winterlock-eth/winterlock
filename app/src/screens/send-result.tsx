// The screen after signing a payment (design/components.css, 53): what was sent and to whom, its
// state in words, "Sending" from the hold on, "Sent" once the relayer has put it on its way, "In block 21,345,678",
// "Paid" or "Failed", the transaction's hash with its copy and, right of it, the way to its page on
// the network's explorer, the way back to Home and, where the host gives it, the way to its details
// as Activity opens them. All of it stands on the buttons; the height it leaves free over the amount
// is the picture's (design/visuals/paid.js, V-44): the 64 characters of the hash shown, floating in a
// turning field while it is sent, which fly together into the check once paid, or into the cross on a
// failure. With
// reduced motion, and where `still` asks for it, one still frame a phase. The line under the state
// keeps its room in every phase, and the foot its rows from Sending to Paid, or to a failure's two
// buttons, so nothing moves; the explorer's link has its room before there is a transaction hash. A team Safe's payment waits for signatures first: "Waiting for
// signatures", with its count, the field turning slowly.
//
// Props only: the host reads the payment, checks its receipt and sends it again; this screen reads
// nothing and writes nothing. Its test ids are the flat wallet's pending screen's
// (screens/wallet-send.tsx): send-pending while it waits, pending-hash, check-receipt,
// retry-payment, pending-kind before its block (Sending and Sent) and pending-included in it; send-result once it is
// done, with done (data-status) and paid-to.

import type { ComponentChildren } from 'preact'
import { useLayoutEffect } from 'preact/hooks'
import type { Address, Hex } from 'viem'
import { LOOKS } from '../../../design/visuals/paid.js'
import { shownName } from '../lib/account-networks'
import { explorerName } from '../lib/activity'
import { CHAINS } from '../lib/chains'
import { AddrPic, Glyph, HoldButton, NetworkMark, PicAddr, Screen, ScreenFoot, ShortAddr, icon } from '../ui'
import { CopyValue, DETAIL_TEXTS } from './activity-detail'
import { PaidPicture } from './paid-picture'
import { endMotion } from './pay-motion'
import { PosterFigure } from './safe-home'

/** The sentences of this screen, in one place for the wording read. */
export const RESULT_TEXTS = {
  title: 'Payment',
  to: 'to',
  /** a team Safe's payment, before it has the signatures it needs, as the waiting screen counts them */
  signatures: 'Waiting for signatures',
  /** a team Safe's payment with every signature it needs, not handed to the relayer, or refused by it */
  unsent: 'Not sent',
  signaturesNote: (have: number, of: number) => `${have} of ${of} signatures`,
  sending: 'Sending',
  /** a team Safe's payment while this browser signs it, before it waits for the other signatures */
  signing: 'Signing',
  /** under Sending, until the signed payment is saved in this browser */
  signingNote: 'Signing it.',
  signingRelayed: 'Signing it, then on to the relayer.',
  /** under Sending, through a relayer, until it says the payment is on its way (Sent) */
  handing: 'Handing it to the relayer.',
  /** the relayer has put it on its way: not in a block yet */
  sent: 'Sent',
  sendingNote: 'Usually in a block within a minute.',
  /** a team Safe's payment the relayer holds behind the Safe's earlier transaction at `nonce` */
  sendingBehind: (nonce: bigint) => `Waits for the Safe’s transaction at nonce ${nonce} to go first.`,
  inBlock: (block: bigint) => `In block ${block.toLocaleString('en-US')}`,
  inBlockNote: 'Usually final within 15 minutes.',
  paid: 'Paid',
  /** under Paid while its block isn't final yet */
  settling: 'Final in a few minutes.',
  failed: 'Failed',
  failedNote: 'Nothing was sent.',
  network: 'Network',
  hash: 'Transaction hash',
  /** short, so it clears the hash and the explorer's room at 320 px */
  safeTxHash: 'Safe tx hash',
  check: 'Check receipt',
  resend: 'Hold to send it again',
  again: 'Try again',
  changeRpc: 'Change RPC',
  review: 'Review again',
  home: 'Back to Home',
  details: 'Transaction details',
}

/** Where the payment stands: a team Safe's waiting for signatures, being sent, sent on its way by
 * the relayer (`sent`, its word alone, before the wallet has seen it in a block), in a block not final yet whose outcome isn't Paid, paid (from its block on: `settling`), or failed. */
export type ResultPhase = 'signatures' | 'sending' | 'sent' | 'included' | 'paid' | 'failed'

export interface SendResultProps {
  phase: ResultPhase
  /** what was sent, in the token's smallest unit */
  amount: { value: bigint; decimals: number; unit: string }
  to: Address
  /** the recipient's name in the person's own records, where it has one */
  name?: string | null
  chain: number
  /** the transaction's hash, once one is known; until then the Safe transaction's hash stands */
  hash: Hex | null
  safeTxHash: Hex
  /** the block it is in, while that block isn't final */
  block?: bigint
  /** paid in a block that isn't final yet: said in a quiet line under Paid */
  settling?: boolean
  /** a failure's words, where the host knows why */
  why?: string
  /** while it waits for signatures: those that count, of the threshold */
  signatures?: { have: number; of: number }
  /** it has them all, and it is still here: said in the place of Waiting for signatures */
  unsent?: boolean
  /** this browser is still signing it: nothing was handed on yet */
  signing?: boolean
  /** while it is sending: the Safe's nonce, where it waits behind that earlier transaction */
  behind?: bigint
  /** it goes out through a relayer, whose Sent follows Sending */
  relayed?: boolean
  /** one still picture a phase, as with reduced motion */
  still?: boolean
  /** the account's Home */
  home: string
  /** the route of its details, as a row of Activity opens them (lib/activity.ts, detailPage), once
   * the account's Activity lists it: Paid, or Failed on chain */
  details?: string
  busy?: boolean
  /** "Check receipt", while it waits */
  onCheck?: () => void
  /** a hold that sends the same signed payment again, where it still can be */
  onResend?: () => void
  /** "Try again", after a failure */
  onAgain?: () => void
  /** the RPC endpoint stopped it, and the member can set another: Change RPC in the place of Back to Home */
  changeRpc?: boolean
  /** "Review again", in the place of Hold to resend: a new review at today's price */
  onReview?: () => void
  /** the host's progress and error lines */
  children?: ComponentChildren
}

export function SendResult(props: SendResultProps) {
  const { phase, chain, hash } = props
  // what is still on its way here from the review ends with this screen (pay-motion.ts)
  useLayoutEffect(() => endMotion, [])
  const sending = phase === 'sending' || phase === 'sent' || phase === 'included'
  const waiting = phase === 'signatures' || sending
  const explorer = CHAINS.find((c) => c.id === chain)?.explorer
  const url = explorer && hash ? `${explorer}/tx/${hash}` : null
  const named = explorerName(url)
  const view = named ? DETAIL_TEXTS.view(named) : DETAIL_TEXTS.viewAny
  const primaryTaken = (phase === 'failed' && !!props.onAgain) || (waiting && (!!props.onResend || !!props.onReview))
  const acts = !!props.onCheck || !!props.onResend || !!props.onReview
  // the foot's second row: Transaction details, its place while there are none to open yet, or Back
  // to Home under another button
  const second = props.details ? 'details' : (phase === 'failed' && props.onAgain) || (sending && acts) ? 'home' : sending ? 'later' : null
  return (
    <Screen title={RESULT_TEXTS.title} back={props.home} testid={waiting ? 'send-pending' : 'send-result'} data={{ phase }}>
      <div class="send-result">
        <div class="send-result__stage" aria-hidden="true" data-testid="send-result-stage">
          {/* in a block with an outcome other than Paid, it still waits */}
          <PaidPicture look={LOOKS.airy} phase={phase === 'included' ? 'sent' : phase} hash={hash ?? props.safeTxHash} still={props.still} />
        </div>
        <section class="poster" aria-label={RESULT_TEXTS.title}>
          <PosterFigure value={props.amount.value} decimals={props.amount.decimals} unit={props.amount.unit} testid="result-amount" />
          <p class="send-result__to" data-testid={phase === 'paid' ? 'paid-to' : 'result-to'} data-address={props.to}>
            {RESULT_TEXTS.to}
            {props.name ? (
              <>
                <AddrPic address={props.to} size={16} />
                <span class="send-result__name">{props.name}</span>
              </>
            ) : (
              <PicAddr value={props.to} copy />
            )}
          </p>
        </section>
        <State {...props} />
        <div class="tx-facts">
          <dl class="tx-facts__group">
            <div class="tx-facts__row" data-testid="result-network">
              <dt>{RESULT_TEXTS.network}</dt>
              <dd>
                <NetworkMark chain={chain} />
                {shownName(chain)}
              </dd>
            </div>
            <div class="tx-facts__row" data-testid={waiting ? 'pending-hash' : 'result-hash'} data-value={hash ?? props.safeTxHash}>
              <dt>{hash ? RESULT_TEXTS.hash : RESULT_TEXTS.safeTxHash}</dt>
              <dd>
                <span class="send-result__hash">
                  <CopyValue text={hash ?? props.safeTxHash} label={DETAIL_TEXTS.copyHash} testid="result-copy-hash">
                    <ShortAddr value={hash ?? props.safeTxHash} />
                  </CopyValue>
                  {/* its room from the start, so the hash stays where it is once there is a link */}
                  {!url && explorer && <span class="send-result__room" aria-hidden="true" />}
                  {url && (
                    <a class="send-result__explorer" href={url} target="_blank" rel="noreferrer noopener" title={view} aria-label={`${view}${DETAIL_TEXTS.newTab}`} data-testid="result-explorer">
                      <svg aria-hidden="true" focusable="false">
                        <use href={icon('nav-external')} />
                      </svg>
                    </a>
                  )}
                </span>
              </dd>
            </div>
          </dl>
        </div>
        {props.children}
      </div>
      <ScreenFoot testid="send-result-foot">
        {phase === 'failed' && props.onAgain && (
          <button type="button" class="btn btn--primary" disabled={props.busy} data-testid="try-again" onClick={props.onAgain}>
            {RESULT_TEXTS.again}
          </button>
        )}
        {waiting && props.onCheck && (
          <button type="button" class="btn btn--secondary" disabled={props.busy} data-testid="check-receipt" onClick={props.onCheck}>
            {RESULT_TEXTS.check}
          </button>
        )}
        {waiting && props.onResend && <HoldButton label={RESULT_TEXTS.resend} disabled={props.busy} testid="retry-payment" signs onDone={props.onResend} />}
        {waiting && props.onReview && (
          <button type="button" class="btn btn--primary" disabled={props.busy} data-testid="review-again" onClick={props.onReview}>
            {RESULT_TEXTS.review}
          </button>
        )}
        {props.changeRpc ? (
          <a class="btn btn--secondary" href="#/settings/networks" data-testid="change-rpc">
            {RESULT_TEXTS.changeRpc}
          </a>
        ) : (
          <a class={`btn ${primaryTaken ? 'btn--secondary' : 'btn--primary'}${second === 'home' ? ' send-result__home' : ''}`} href={`#${props.home}`} data-testid="result-home">
            {RESULT_TEXTS.home}
          </a>
        )}
        {props.details && (
          <a class="btn btn--secondary send-result__details" href={`#${props.details}`} data-testid="result-details">
            {RESULT_TEXTS.details}
          </a>
        )}
        {second === 'later' && (
          <button type="button" class="btn btn--secondary send-result__details" disabled data-testid="result-details-later">
            {RESULT_TEXTS.details}
          </button>
        )}
      </ScreenFoot>
    </Screen>
  )
}

/** The state in words, a glyph and a word as every state mark (design/components.css, 5), and a
 * line under it, empty under a final Paid; said as it changes. */
function State(props: SendResultProps) {
  const { phase } = props
  const [testid, mark, glyph, words, note] =
    phase === 'signatures' && props.signing
      ? (['pending-signing', 'pending', 'state-part', RESULT_TEXTS.signing, ''] as const)
      : phase === 'signatures'
      ? (['pending-signatures', 'pending', 'state-part', props.unsent ? RESULT_TEXTS.unsent : RESULT_TEXTS.signatures, props.signatures ? RESULT_TEXTS.signaturesNote(props.signatures.have, props.signatures.of) : ''] as const)
      : phase === 'sending'
      ? (['pending-kind', 'pending', 'state-part', RESULT_TEXTS.sending, props.signing ? (props.relayed ? RESULT_TEXTS.signingRelayed : RESULT_TEXTS.signingNote) : props.behind !== undefined ? RESULT_TEXTS.sendingBehind(props.behind) : props.relayed ? RESULT_TEXTS.handing : RESULT_TEXTS.sendingNote] as const)
      : phase === 'sent'
      ? (['pending-kind', 'pending', 'state-part', RESULT_TEXTS.sent, RESULT_TEXTS.sendingNote] as const)
      : phase === 'included'
        ? (['pending-included', 'pending', 'state-part', RESULT_TEXTS.inBlock(props.block ?? 0n), RESULT_TEXTS.inBlockNote] as const)
        : phase === 'paid'
          ? (['done', 'protected', 'state-yes', RESULT_TEXTS.paid, props.settling ? RESULT_TEXTS.settling : ''] as const)
          : (['done', 'danger', 'state-no', RESULT_TEXTS.failed, props.why ?? RESULT_TEXTS.failedNote] as const)
  const data = phase === 'included' ? { 'data-block': String(props.block ?? '') } : testid === 'done' ? { 'data-status': phase, 'data-hash': props.hash ?? undefined } : {}
  return (
    <div class="send-result__state" role="status" data-testid={testid} {...data}>
      <p class={`state-mark state-mark--${mark}`}>
        <Glyph id={glyph} />
        {words}
      </p>
      <p class="send-result__note">{note}</p>
    </div>
  )
}

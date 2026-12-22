// The screen after signing a payment (design/components.css, 53): what was sent and to whom, its
// state in words, "Sending", "In block 21,345,678", "Paid" or "Failed", the transaction's hash with
// its copy and its page on the network's explorer ("View on Etherscan", as a transaction's details
// name it), the way back to Home and, where the host gives it, the way to its details as Activity
// opens them. Above the amount the blocks (design/visuals/paid.js, V-44) from the moment it is
// sent: hex filling from the left and switching while it waits, then the check once paid, or the
// cross on a failure. With reduced motion, and where `still` asks for it, the blocks stand still
// while it waits and their end frame shows at once. The blocks are drawn at two sizes, the full
// grid and half of it (paid-art-short), and the panel's height shows one: on a short panel the
// smaller, so the screen fits without scrolling. The line under the state keeps its room in every
// phase, so nothing under it moves. A team Safe's payment waits for signatures first: "Waiting for
// signatures", with its count.
//
// Props only: the host reads the payment, checks its receipt and sends it again; this screen reads
// nothing and writes nothing. Its test ids are the flat wallet's pending screen's
// (screens/wallet-send.tsx): send-pending while it waits, pending-hash, check-receipt,
// retry-payment, pending-kind before its block and pending-included in it; send-result once it is
// done, with done (data-status) and paid-to.

import type { ComponentChildren } from 'preact'
import type { Address, Hex } from 'viem'
import { COLS, ROWS, blocksArt } from '../../../design/visuals/paid.js'
import { shownName } from '../lib/account-networks'
import { explorerName } from '../lib/activity'
import { CHAINS } from '../lib/chains'
import { AddrPic, Glyph, HoldButton, NetworkMark, Screen, ScreenFoot, ShortAddr, icon } from '../ui'
import { CopyValue, DETAIL_TEXTS } from './activity-detail'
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
  safeTxHash: 'Safe transaction hash',
  check: 'Check receipt',
  resend: 'Hold to send it again',
  again: 'Try again',
  review: 'Review again',
  home: 'Back to Home',
  details: 'Transaction details',
}

/** Where the payment stands: a team Safe's waiting for signatures, sent and waiting for a block,
 * in a block not final yet whose outcome isn't Paid, paid (from its block on: `settling`), or failed. */
export type ResultPhase = 'signatures' | 'sending' | 'included' | 'paid' | 'failed'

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
  /** while it is sending: the Safe's nonce, where it waits behind that earlier transaction */
  behind?: bigint
  /** the blocks still while it waits and their end frame at once, as with reduced motion */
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
  /** "Review again", in the place of Hold to resend: a new review at today's price */
  onReview?: () => void
  /** the host's progress and error lines */
  children?: ComponentChildren
}

export function SendResult(props: SendResultProps) {
  const { phase, chain, hash } = props
  const waiting = phase === 'signatures' || phase === 'sending' || phase === 'included'
  const explorer = hash ? CHAINS.find((c) => c.id === chain)?.explorer : undefined
  const url = explorer ? `${explorer}/tx/${hash}` : null
  const named = explorerName(url)
  const view = named ? DETAIL_TEXTS.view(named) : DETAIL_TEXTS.viewAny
  const primaryTaken = (phase === 'failed' && !!props.onAgain) || (waiting && (!!props.onResend || !!props.onReview))
  return (
    <Screen title={RESULT_TEXTS.title} back={props.home} testid={waiting ? 'send-pending' : 'send-result'} data={{ phase }}>
      <div class="send-result">
        <div class="send-result__stage" data-testid="send-result-stage">
          <Blocks phase={phase} still={!!props.still} />
        </div>
        <section class="poster" aria-label={RESULT_TEXTS.title}>
          <PosterFigure value={props.amount.value} decimals={props.amount.decimals} unit={props.amount.unit} testid="result-amount" />
          <p class="send-result__to" data-testid={phase === 'paid' ? 'paid-to' : 'result-to'} data-address={props.to}>
            {RESULT_TEXTS.to}
            <AddrPic address={props.to} size={16} />
            {props.name ? <span class="send-result__name">{props.name}</span> : <ShortAddr value={props.to} />}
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
                <CopyValue text={hash ?? props.safeTxHash} label={DETAIL_TEXTS.copyHash} testid="result-copy-hash">
                  <ShortAddr value={hash ?? props.safeTxHash} />
                </CopyValue>
                {url && (
                  <a class="tx-explorer" href={url} target="_blank" rel="noreferrer noopener" aria-label={`${view}${DETAIL_TEXTS.newTab}`} data-testid="result-explorer">
                    {view}
                    <svg class="tx-explorer__icon" aria-hidden="true" focusable="false">
                      <use href={icon('nav-external')} />
                    </svg>
                  </a>
                )}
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
        {waiting && props.onResend && <HoldButton label={RESULT_TEXTS.resend} disabled={props.busy} testid="retry-payment" onDone={props.onResend} />}
        {waiting && props.onReview && (
          <button type="button" class="btn btn--primary" disabled={props.busy} data-testid="review-again" onClick={props.onReview}>
            {RESULT_TEXTS.review}
          </button>
        )}
        <a class={`btn ${primaryTaken ? 'btn--secondary' : 'btn--primary'}`} href={`#${props.home}`} data-testid="result-home">
          {RESULT_TEXTS.home}
        </a>
        {props.details && (
          <a class="btn btn--secondary send-result__details" href={`#${props.details}`} data-testid="result-details">
            {RESULT_TEXTS.details}
          </a>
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
    phase === 'signatures'
      ? (['pending-signatures', 'pending', 'state-part', props.unsent ? RESULT_TEXTS.unsent : RESULT_TEXTS.signatures, props.signatures ? RESULT_TEXTS.signaturesNote(props.signatures.have, props.signatures.of) : ''] as const)
      : phase === 'sending'
      ? (['pending-kind', 'pending', 'state-part', RESULT_TEXTS.sending, props.behind !== undefined ? RESULT_TEXTS.sendingBehind(props.behind) : RESULT_TEXTS.sendingNote] as const)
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

/** The blocks of a payment at both sizes, the full grid and, for a short panel, half of it; the
 * design copy shows one by the panel's height (design/components.css, 53). */
function Blocks(props: { phase: ResultPhase; still: boolean }) {
  const end = props.phase === 'paid' || props.phase === 'failed' ? props.phase : 'waiting'
  return (
    <>
      <Art end={end} still={props.still} />
      <Art end={end} still={props.still} short />
    </>
  )
}

/** The blocks on the full grid, or on half of it where `short`: waiting, paid or failed on the
 * picture, each cell with its hex and the hex it switches to (`data-h`, `data-alt`), when it shows
 * and first switches (`--fill`, `--swap`), and its character at the end and when it changes
 * (`--at`), in ms. The cells keep their place from one phase to the next, so the blocks run on from
 * waiting to their end. */
function Art(props: { end: 'waiting' | 'paid' | 'failed'; still: boolean; short?: boolean }) {
  const { end, short } = props
  const cols = short ? COLS / 2 : COLS
  const cells = blocksArt(end, cols, short ? ROWS / 2 : ROWS)
  const rows = Array.from({ length: cells.length / cols }, (_, r) => cells.slice(r * cols, (r + 1) * cols))
  return (
    <p
      class={`paid-art${short ? ' paid-art--short' : ''} is-${end}${props.still ? ' is-still' : ''}`}
      aria-hidden="true"
      data-testid={short ? 'paid-art-short' : 'paid-art'}
    >
      {rows.map((row, r) => (
        <span key={r} class="paid-art__row">
          {row.map((x, c) => (
            <span
              key={c}
              class={x.amber ? 'paid-art__cell is-amber' : x.danger ? 'paid-art__cell is-danger' : 'paid-art__cell'}
              data-h={x.hex}
              data-alt={x.alt}
              style={{ '--fill': String(x.fill), '--swap': String(x.swap), '--at': String(x.at) }}
            >
              {x.ch}
            </span>
          ))}
        </span>
      ))}
    </p>
  )
}

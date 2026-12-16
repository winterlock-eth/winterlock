// The screen after signing a payment (design/components.css, 53): what was sent and to whom, its
// state in words, "Sending", "In block 21,345,678", "Paid" or "Failed", the transaction's hash with
// its copy and its page on the network's explorer ("View on Etherscan", as a transaction's details
// name it), and the way back to Home. While it waits the signer bands' light crosses them; a failure
// lays them flat; once paid, a picture of it, in one of four looks to compare, this browser's
// setting send:successLook (SUCCESS_LOOKS): the # mark drawing itself from its characters, the
// alpenglow rising behind the amount, hex resolving into a check (design/visuals/paid.js, V-44), or
// the blocks: that hex from the moment it is sent, in place of the bands, filling from the left and
// switching while it waits, then the check, or the cross on a failure. With reduced motion, and
// where `still` asks for it, the picture's end frame shows at once, and the blocks stand still
// while it waits.
//
// Props only: the host reads the payment, checks its receipt and sends it again; this screen reads
// nothing and writes nothing. Its test ids are the flat wallet's pending screen's
// (screens/wallet-send.tsx): send-pending while it waits, pending-hash, check-receipt,
// retry-payment, pending-kind before its block and pending-included in it; send-result once it is
// done, with done (data-status) and paid-to.

import type { ComponentChildren } from 'preact'
import type { Address, Hex } from 'viem'
import { type BlocksCell, COLS, type PaidCell, blocksArt, paidArt } from '../../../design/visuals/paid.js'
import { shownName } from '../lib/account-networks'
import { explorerName } from '../lib/activity'
import { CHAINS } from '../lib/chains'
import { setting } from '../lib/db'
import { AddrPic, Glyph, HoldButton, NetworkMark, Screen, ScreenFoot, ShortAddr, icon } from '../ui'
import { CopyValue, DETAIL_TEXTS } from './activity-detail'
import { PosterFigure } from './safe-home'

/** The four pictures of a payment paid, compared on the play page. */
export const SUCCESS_LOOKS = ['mark', 'ridge', 'check', 'blocks'] as const
export type SuccessLook = (typeof SUCCESS_LOOKS)[number]
export const SUCCESS_LOOK_KEY = 'send:successLook'

/** The look this browser's setting chooses, the mark where none is set. */
export async function successLook(db: IDBDatabase): Promise<SuccessLook> {
  const v = await setting<string>(db, SUCCESS_LOOK_KEY).catch(() => undefined)
  return (SUCCESS_LOOKS as readonly string[]).includes(v ?? '') ? (v as SuccessLook) : SUCCESS_LOOKS[0]
}

/** The sentences of this screen, in one place for the wording read. */
export const RESULT_TEXTS = {
  title: 'Payment',
  to: 'to',
  sending: 'Sending',
  sendingNote: 'Waiting for a block, usually under a minute.',
  inBlock: (block: bigint) => `In block ${block.toLocaleString('en-US')}`,
  inBlockNote: 'Waiting for the network to confirm it, usually within 15 minutes.',
  paid: 'Paid',
  failed: 'Failed',
  failedNote: 'Nothing was sent.',
  network: 'Network',
  hash: 'Transaction hash',
  safeTxHash: 'Safe transaction hash',
  check: 'Check receipt',
  resend: 'Hold to send it again',
  again: 'Try again',
  home: 'Back to Home',
}

/** Where the payment stands: sent and waiting for a block, in a block not final yet, paid, or
 * failed. */
export type ResultPhase = 'sending' | 'included' | 'paid' | 'failed'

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
  /** a failure's words, where the host knows why */
  why?: string
  look: SuccessLook
  /** the picture's end frame at once, as with reduced motion */
  still?: boolean
  /** the account's Home */
  home: string
  busy?: boolean
  /** "Check receipt", while it waits */
  onCheck?: () => void
  /** a hold that sends the same signed payment again, where it still can be */
  onResend?: () => void
  /** "Try again", after a failure */
  onAgain?: () => void
  /** the host's progress and error lines */
  children?: ComponentChildren
}

const BANDS = [0, 1, 2, 3, 4]

export function SendResult(props: SendResultProps) {
  const { phase, look, chain, hash } = props
  const waiting = phase === 'sending' || phase === 'included'
  const explorer = hash ? CHAINS.find((c) => c.id === chain)?.explorer : undefined
  const url = explorer ? `${explorer}/tx/${hash}` : null
  const named = explorerName(url)
  const view = named ? DETAIL_TEXTS.view(named) : DETAIL_TEXTS.viewAny
  const primaryTaken = (phase === 'failed' && !!props.onAgain) || (waiting && !!props.onResend)
  return (
    <Screen title={RESULT_TEXTS.title} back={props.home} testid={waiting ? 'send-pending' : 'send-result'} data={{ phase, look }}>
      <div class="send-result">
        <div class="send-result__stage" data-testid="send-result-stage">
          {phase === 'paid' || look === 'blocks' ? (
            <PaidArt look={look} phase={phase} still={!!props.still} />
          ) : (
            <div class={`bands ${phase === 'failed' ? 'bands--failed' : 'bands--loading'}`} aria-hidden="true">
              {BANDS.map((i) => (
                <span key={i} class="band" />
              ))}
            </div>
          )}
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
        <a class={`btn ${primaryTaken ? 'btn--secondary' : 'btn--primary'}`} href={`#${props.home}`} data-testid="result-home">
          {RESULT_TEXTS.home}
        </a>
      </ScreenFoot>
    </Screen>
  )
}

/** The state in words, a glyph and a word as every state mark (design/components.css, 5), and a
 * line under it; said as it changes. */
function State(props: SendResultProps) {
  const { phase } = props
  const [testid, mark, glyph, words, note] =
    phase === 'sending'
      ? (['pending-kind', 'pending', 'state-part', RESULT_TEXTS.sending, RESULT_TEXTS.sendingNote] as const)
      : phase === 'included'
        ? (['pending-included', 'pending', 'state-part', RESULT_TEXTS.inBlock(props.block ?? 0n), RESULT_TEXTS.inBlockNote] as const)
        : phase === 'paid'
          ? (['done', 'protected', 'state-yes', RESULT_TEXTS.paid, null] as const)
          : (['done', 'danger', 'state-no', RESULT_TEXTS.failed, props.why ?? RESULT_TEXTS.failedNote] as const)
  const data = phase === 'included' ? { 'data-block': String(props.block ?? '') } : testid === 'done' ? { 'data-status': phase, 'data-hash': props.hash ?? undefined } : {}
  return (
    <div class="send-result__state" role="status" data-testid={testid} {...data}>
      <p class={`state-mark state-mark--${mark}`}>
        <Glyph id={glyph} />
        {words}
      </p>
      {note && <p class="send-result__note">{note}</p>}
    </div>
  )
}

/** The picture of a payment, in `look`: the ridge in CSS alone; the mark and the check in
 * characters once paid, each a cell that changes at its time (`--at`, and the ring's `--ring`, in
 * ms); the blocks from the moment it is sent, waiting, paid or failed on the picture, each cell with
 * its hex and the hex it switches to (`data-h`, `data-alt`), and when it shows and first switches
 * (`--fill`, `--swap`). The cells keep their place from one phase to the next, so the blocks run on
 * from waiting to their end. */
function PaidArt(props: { look: SuccessLook; phase: ResultPhase; still: boolean }) {
  const still = props.still ? ' is-still' : ''
  if (props.look === 'ridge') return <span class={`paid-glow${still}`} aria-hidden="true" data-testid="paid-art" data-look="ridge" />
  const end = props.phase === 'paid' || props.phase === 'failed' ? props.phase : 'waiting'
  const cells: (PaidCell & Partial<BlocksCell>)[] = props.look === 'blocks' ? blocksArt(end) : paidArt(props.look)
  const state = props.look === 'blocks' ? ` is-${end}` : ''
  const rows = Array.from({ length: cells.length / COLS }, (_, r) => cells.slice(r * COLS, (r + 1) * COLS))
  return (
    <p class={`paid-art paid-art--${props.look}${state}${still}`} aria-hidden="true" data-testid="paid-art" data-look={props.look}>
      {rows.map((row, r) => (
        <span key={r} class="paid-art__row">
          {row.map((x, c) =>
            x.ch === ' ' && !x.hex ? (
              ' '
            ) : (
              <span
                key={c}
                class={x.amber ? 'paid-art__cell is-amber' : x.danger ? 'paid-art__cell is-danger' : 'paid-art__cell'}
                data-h={x.hex}
                data-alt={x.alt}
                style={{
                  '--at': String(x.at),
                  ...(x.ring === null ? {} : { '--ring': String(x.ring) }),
                  ...(x.fill === undefined ? {} : { '--fill': String(x.fill), '--swap': String(x.swap) }),
                }}
              >
                {x.ch}
              </span>
            ),
          )}
        </span>
      ))}
    </p>
  )
}

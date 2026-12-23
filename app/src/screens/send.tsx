// New transfer (design/components.css, 50) through the host Send runs in, its SendPort
// (lib/send-port.ts): the list of what can be sent, the form on one token, the review and the
// signature. The host gives the list's rows, the token's balance, the prices and the person's own
// accounts, reviews what the form holds and signs it; the screens read and act through nothing
// else, and name the network as the host does. The amount's line is G5: the share slider, the
// amount in the other unit, "Max" and the switch to dollars on one line, close under the amount.
// The address book opens upward over "To" from its button beside the field, which turns to a
// cross while the book is open. Signing is a hold, A: a filled primary held 0.9 s while a lighter
// sweep crosses it (lib/send-hold.ts).

import type { ComponentChildren } from 'preact'
import { useEffect, useId, useLayoutEffect, useRef, useState } from 'preact/hooks'
import { type Address, getAddress, zeroAddress } from 'viem'
import { feeCeiling } from '../lib/amounts'
import type { TokenInfo } from '../lib/balance-changes'
import { short } from '../lib/chain'
import { flatTestnets } from '../lib/flat-networks'
import { ensAddress, nameChainOf, namesOn } from '../lib/ens'
import { type Transfer, parseAddress } from '../lib/flows'
import { type Quotes, coinOf, feeUsdText, oneOf, usdOf, usdText } from '../lib/prices'
import { isOwnWallet, needsHold } from '../lib/recipients'
import { aboutEndpoint } from '../lib/rpc-errors'
import { SEND_HOLD } from '../lib/send-hold'
import { FEE_TEXTS, type FeeChoice, NORMAL, SPEEDS, type SendFees, choiceWords, feeFor, lowGasOn, tipGwei, waitWords } from '../lib/send-fees'
import { type TokenAt, TokenRefused } from '../lib/recipient-wallets'
import type { RelayedView } from '../lib/relayer'
import { exactUnits, parseUnits } from '../lib/safe'
import { AMOUNT_FIELD, MAX, balanceUnits, balanceUsd, shareFill, shareOf, snapShare, tokensFor, usdFor, widestUnits } from '../lib/send-amount'
import type { FeeCoin } from '../lib/send-max'
import type { ListRow, SendPort, SendReview } from '../lib/send-port'
import { tokenLogo } from '../lib/token-logos'
import { AddrFull, Amount, ErrorLine, HoldButton, NetworkMark, Panel, PicAddr, Progress, Screen, ScreenFoot, Term, go, icon, useAction } from '../ui'
import { useWallet } from '../wallet-context'
import { BookButton, ContractElsewhere, NAME_TEXTS, type NameShown, NameState, type NamedTo, OwnAccountsContext, RecipientBook, RecipientNotes, ToRecipient, TokenInstead, nameFailure, nameShown, useContractElsewhere } from './recipients'
import { reviewLeaves } from './pay-motion'
import { PosterAmount, RowAmount, TokenMark, TokenRow, TxDetails } from './safe-shared'
import { knownLabel, routeNetwork, routeToken } from './token'
import { ListWarning } from './warning-lists'

/** Send's words, in one place. */
export const SEND_TEXTS = {
  /** the list's title, and the form's with the token it sends */
  title: 'Send',
  titleOf: (unit: string) => `Send ${unit}`,
  reading: 'Reading…',
  /** the list's last fold: a token by its contract */
  otherToken: 'Another token',
  tokenContract: 'Token contract',
  next: 'Next',
  /** the share slider and the $ switch */
  slider: 'Share of the balance',
  share: (s: number) => (s >= 100 ? 'Max, all of it' : `${s} %`),
  inUsd: 'Amount in dollars',
  balance: 'Balance: ',
  /** the balance on the amount's line, the button that sets Max: "Max: 0.42" */
  max: 'Max: ',
  /** its name after its words */
  balanceMax: 'set the amount to Max',
  /** data-testid="send-max-less": on the review, the amount at Max less the fee */
  maxLess: 'Max, less the fee.',
  /** the network the form acts on, between the amount and "To", and in the review's sentence */
  on: 'On',
  onReview: 'on',
  review: 'Review',
  check: 'Check before you sign',
  /** data-testid="relayer-cost": the fee, and its tip */
  fee: 'Fee',
  atMost: 'at most',
  feeTip: (wallet: boolean) => `The most ${wallet ? 'your wallet' : 'this account'} pays the relayer for sending it.`,
  noFee: 'No fee.',
  /** data-testid="send-total": what leaves at most, the amount and the fee, where both are ETH */
  total: 'Total at most',
  /** under Details */
  feeTo: 'Fee recipient',
  key: 'Signed with',
  /** the sign control, and where the host can't sign */
  hold: 'Hold to sign and send',
  holdAnyway: 'Hold to sign and send anyway',
  /** where the hold signs alone: a team Safe's proposal that waits for other signatures */
  holdSign: 'Hold to sign',
  holdSignAnyway: 'Hold to sign anyway',
  signElsewhere: 'Sign in the wallet',
  change: 'Change',
  /** after a payment the RPC endpoint stopped before anything was sent (Max, Q406) */
  again: 'Try again',
  changeRpc: 'Change RPC',
  /** on the review, a payment that failed before the signed payment was saved: `why`, the reason */
  unsent: (why: string) => `Nothing was sent. ${why}`,
}

const TEXTS = SEND_TEXTS

/** A fee coin's decimals. */
const FEE_DECIMALS: Record<FeeCoin, number> = { ETH: 18, USDC: 6 }

// Use the very same decimals to interpret the input and to show what will be signed (#137).
// The review and the receipt never consult the form's changing token label.
type TypedTransfer = Transfer & { decimals: number; unit: string }

type TokenHint = { chain: number; text: string; info: TokenInfo }

// Ignore a previous selection immediately, even before the next effect runs.
export function hintFor(label: TokenHint | null, chain: number, text: string) {
  return label?.chain === chain && label.text === text ? label.info : null
}

function tokenUnit(symbol?: string) {
  const name = symbol?.trim()
  return name && name.toUpperCase() !== 'ETH' && !/\p{C}/u.test(name) ? name : 'tokens'
}

export function reviewTransfer(to: Address, amount: string, token: Address | null, info: TokenInfo | null): TypedTransfer {
  if (token === null) return { to, amount: parseUnits(amount, 18), decimals: 18, unit: 'ETH' }
  const decimals = info?.decimals
  if (decimals === undefined || !Number.isInteger(decimals) || decimals < 0 || decimals > 255) {
    throw new Error('Couldn’t read this token’s decimals. Check the token contract and choose Review to try again.')
  }
  return { to, token, amount: parseUnits(amount, decimals), decimals, unit: tokenUnit(info?.symbol) }
}

/** Whether "To"'s text is a name to look up on ENS: no address's 0x, a dot between two labels. */
export const looksLikeName = (text: string) => {
  const t = text.trim()
  return !/^0x/i.test(t) && /[^.]\.[^.]/.test(t)
}

/** How long typing stops before a name typed into "To" is looked up. */
export const NAME_WAIT_MS = 400

/** "To" as typed, as an address: the one place the field's text becomes one, for the review and the
 * picture under the field. A name, where Send takes names (`named` given, lib/ens.ts, namesOn), is
 * the address its lookup gave while that lookup is for the text as it stands: never a fresh one.
 * Throws, in the screen's words, where the text isn't an address or the name gave none. */
export function recipientOf(text: string, named?: NamedTo | null): Address {
  if (named === undefined || !looksLikeName(text)) return parseAddress(text)
  if (!named || named.typed !== text.trim() || !named.got) throw new Error(NAME_TEXTS.stillReading(text.trim()))
  if (!named.got.ok) throw new Error(nameFailure(named.got, named.typed, named.chain))
  return named.got.address
}

/** Send's routes, from what follows a host's Send path: nothing, the list; token/{token}, the form
 * on a token from its page; pick/{token}, the form on a token picked in the list. A token is its
 * contract, or "native" for the network's ETH. After a form's token, home/{chain ID} names the
 * network the account's Home acts on, where it is another than the form's (`home`). Anything else:
 * the list. */
export function sendRoute(rest: string[]): { token?: Address | null; from?: 'list' | 'token'; home?: number } {
  const token = (rest[0] === 'token' || rest[0] === 'pick') && rest[1] ? routeToken(rest[1]) : undefined
  if (token === undefined) return {}
  const home = rest[2] === 'home' ? routeNetwork(rest[3]) : undefined
  return { token, from: rest[0] === 'token' ? 'token' : 'list', ...(home !== undefined ? { home } : {}) }
}

/** What the host shows over Send from the hold on: `over`, the payment's screen, in the place of the
 * review, which keeps what it held; `unsent`, once that payment failed before the signed payment was
 * saved: the review is back, with why, and its hold is gone until Change leads to a fresh one. A new
 * object for each such failure. */
export interface SendOver {
  over?: ComponentChildren
  unsent?: { why: string } | null
}

/** Send through `port`: its list where no token is chosen (`token` undefined), else the form on
 * `token` (null: ETH). `back`: where the form's way back leads, the list where none is given (a
 * token's page gives its own). */
export function Send(props: { port: SendPort; token?: Address | null; back?: string } & SendOver) {
  if (props.token === undefined) return props.over ? <>{props.over}</> : <SendList port={props.port} />
  return <SendForm port={props.port} token={props.token} back={props.back ?? props.port.paths.list} over={props.over} unsent={props.unsent} />
}

/** A row's value in dollars on Send's list, as Home's row shows it: its balance at the price
 * `quotes` give its token on its network; null where they give none, there are no quotes, or its
 * balance couldn't be read. */
export const rowUsd = (r: ListRow, quotes: Quotes | null): number | null => (quotes && r.balance !== null ? usdOf(r.chain, { token: r.token, symbol: r.symbol, decimals: r.decimals, balance: r.balance }, quotes) : null)

/** Send's list's rows, in the host's order: each a token row (data-testid="token-row"), one link to
 * the form on its token on its network (`href`), its amount, and under it its value in dollars
 * where it has a price (rowUsd). */
export function SendRows(props: { rows: ListRow[]; quotes: Quotes | null; href: (r: ListRow) => string }) {
  return (
    <ul class="list token-list" aria-label="Tokens" data-testid="send-tokens">
      {props.rows.map((r) => (
        <TokenRow key={`${r.chain}:${r.token ?? 'native'}`} chain={r.chain} symbol={r.symbol} logo={tokenLogo(r.chain, r.token)} href={props.href(r)} testid="send-token" token={r.token ?? undefined} usd={rowUsd(r, props.quotes)}>
          {r.balance !== null && <RowAmount value={r.balance} decimals={r.decimals} unit={r.symbol} />}
        </TokenRow>
      ))}
    </ul>
  )
}

/** Send's list: every row the host gives (SendRows), with the prices it gives; where its rows can't
 * be read, the network's ETH alone and why. Then, where the host takes it, "Another token": the
 * form on a token by its contract. */
function SendList(props: { port: SendPort }) {
  const { port } = props
  const [rows, setRows] = useState<ListRow[] | null>(null)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  const [error, setError] = useState<string | null>(null)
  const [contract, setContract] = useState('')
  const [contractError, setContractError] = useState<string | null>(null)
  useEffect(() => {
    let live = true
    port.quotes().then(
      (q) => live && setQuotes(q),
      () => {},
    )
    port.rows().then(
      (r) => live && setRows(r),
      (e) => {
        if (!live) return
        setError(short(e))
        setRows([{ chain: port.chain, token: null, symbol: 'ETH', decimals: 18, balance: null }])
      },
    )
    return () => {
      live = false
    }
  }, [])

  /** The form on the token whose contract is typed under "Another token". */
  function other(e: Event) {
    e.preventDefault()
    try {
      go(port.paths.pick(port.chain, parseAddress(contract)))
    } catch (err) {
      setContractError(short(err))
    }
  }

  return (
    <Screen title={TEXTS.title} back={port.paths.home} testid="send-list">
      {rows === null ? <p class="t-muted">{TEXTS.reading}</p> : <SendRows rows={rows} quotes={quotes} href={(r) => `#${port.paths.pick(r.chain, r.token)}`} />}
      <ErrorLine error={error} />
      {port.canOther && (
        <details class="disclosure disclosure--link" data-testid="send-other">
          <summary class="disclosure__summary">
            <span class="disclosure__link">{TEXTS.otherToken}</span>
          </summary>
          <form class="disclosure__body stack stack--sm" onSubmit={other}>
            <label class="field">
              <span class="field__label">{TEXTS.tokenContract}</span>
              <input
                class="input input--mono"
                data-testid="token-input"
                autocomplete="off"
                spellcheck={false}
                value={contract}
                onInput={(e) => {
                  setContract((e.target as HTMLInputElement).value)
                  setContractError(null)
                }}
                placeholder="0x…"
              />
            </label>
            <ErrorLine error={contractError} />
            <button type="submit" class="btn btn--secondary" data-testid="token-next">
              {TEXTS.next}
            </button>
          </form>
        </details>
      )}
    </Screen>
  )
}

/** The share slider (design/components.css, 50): 0 to 100 % of the balance, a hairline with a thin
 * slanted needle and no stops' words, drawn under a native range input, unseen, that takes the
 * pointer and the keys; a drag within SNAP of a stop, 25, 50, 75 % or Max, takes it
 * (lib/send-amount.ts, STOPS). */
export function ShareSlider(props: { share: number; onShare: (s: number) => void; disabled?: boolean; describedBy?: string }) {
  const s = Math.min(100, Math.max(0, props.share))
  // whole, rounded down: an amount just under all of it isn't Max
  const whole = Math.floor(s)
  return (
    <div class="share-slider share-slider--half" style={`--share: ${s}%`} data-testid="share-slider" data-share={whole}>
      <input
        class="share-slider__input"
        type="range"
        min={0}
        max={100}
        step={1}
        value={whole}
        disabled={props.disabled}
        aria-label={TEXTS.slider}
        aria-valuetext={TEXTS.share(whole)}
        aria-describedby={props.describedBy}
        onInput={(e) => props.onShare(snapShare(Number((e.target as HTMLInputElement).value)))}
      />
      <span class="share-slider__track" aria-hidden="true">
        <span class="share-slider__fill" />
        <span class="share-slider__thumb" />
      </span>
    </div>
  )
}

/** The balance on the amount's line, "Max: 0.42" (`label`), as a button that sets the amount to
 * Max (`onMax`), as the slider's last stop does. Its words keep `id`, so the amount field and the
 * slider are described by them; its name says what it does. `exact`: the balance in full where
 * `label` shortens it ("Balance: 1,234.56 USDC"), in its title, its name and the words with `id`,
 * so a screen reader hears every digit. */
export function BalanceMax(props: { label: string; id: string; onMax: () => void; disabled?: boolean; exact?: string }) {
  const exact = props.exact ?? props.label
  return (
    <button type="button" class="send-share__max" data-testid="balance-max" aria-label={`${exact}, ${TEXTS.balanceMax}`} title={props.exact} disabled={props.disabled} onClick={props.onMax}>
      {exact === props.label ? (
        <span id={props.id}>{props.label}</span>
      ) : (
        <>
          <span aria-hidden="true">{props.label}</span>
          <span id={props.id} class="sr-only">
            {exact}
          </span>
        </>
      )}
    </button>
  )
}

/** The amount's line, G5 (design/components.css, 50; Max, 16 Dec): the slider taking the room left,
 * the amount in the other unit after it (`other`), then, 16 px on, the balance as "Max: 0.42"
 * (`balance`) and the switch to dollars (`unitSwitch`) at the line's very end, drawn close under
 * the amount's rule (.send-line--tight). Where the token has a price, the amount in the other unit
 * and the switch always stand, so nothing moves as an amount comes and goes. */
export function ShareLine(props: { slider: ComponentChildren; other: ComponentChildren; unitSwitch: ComponentChildren; balance: ComponentChildren }) {
  return (
    <div class="send-line send-line--half-max send-line--tight" data-testid="send-line">
      <div class="send-line__row">
        {props.slider}
        {props.other}
        {props.balance}
        {props.unitSwitch}
      </div>
    </div>
  )
}

/** The amount in the other unit on the amount's line (ShareLine), `text`, in a box as wide as
 * `room` too (.send-line__steady), the room's words unseen and unread (.send-line__room), so the
 * slider, which takes the room left, keeps its length as the amount changes under a drag. */
export function LineOther(props: { text: string; room: string | null }) {
  return (
    <span class="send-share__other-amount send-line__steady">
      <span data-testid="amount-other">{props.text}</span>
      {props.room && (
        <span class="send-line__room" aria-hidden="true">
          {props.room}
        </span>
      )}
    </span>
  )
}

/** The room the line keeps for the amount in the other unit (LineOther): the widest the slider
 * sets, the balance's value at Max at `price` ("≈ $1,350.04"), or in dollars (`dollars`) the
 * longest amount a share sets below Max and its unit ("0.1554 ETH"; lib/send-amount.ts,
 * widestUnits). */
export function lineRoom(balance: bigint, decimals: number, unit: string, price: number, dollars: boolean): string {
  return dollars ? `${widestUnits(balance, decimals)} ${unit}` : `≈ $${usdText(Number(usdFor(exactUnits(balance, decimals), decimals, price)))}`
}

/** The balance's words on the amount's line, in short (lib/send-amount.ts, balanceUnits,
 * balanceUsd): "Max: " and its figure alone, "Max: 0.42", the unit standing in the field over it;
 * while the field shows dollars, `usd`, the balance's value, "Max: $1.35K". `exact`: "Balance: "
 * and every digit, for its title and a screen reader. */
export function lineBalanceWords(balance: bigint, decimals: number, unit: string, usd: number | null): { label: string; exact: string } {
  const digits = usd !== null ? `$${balanceUsd(usd)}` : balanceUnits(balance, decimals)
  const exact = `${TEXTS.balance}${usd !== null ? `$${usdText(usd)}` : `${exactUnits(balance, decimals)} ${unit}`}`
  return { label: `${TEXTS.max}${digits}`, exact }
}

/** The network Send's form acts on, `chain`, named as the host names it (`name`), with its logo
 * where it has one: a line between the amount and "To", "On" and the network. */
export function SendNetwork(props: { chain: number; name: string }) {
  return (
    <p class="send-network" data-testid="send-network" data-chain={props.chain}>
      {TEXTS.on}
      <NetworkMark chain={props.chain} />
      <strong>{props.name}</strong>
    </p>
  )
}

/** The network in the review's sentence (design/components.css, 49): after the recipient, "on",
 * the network's logo and its name, so the band reads "Send 250 USDC to 0x… on Arbitrum One". */
export function ReviewNetwork(props: { chain: number; name: string }) {
  return (
    <p class="tx-summary__network" data-testid="review-network" data-chain={props.chain}>
      {TEXTS.onReview}
      <NetworkMark chain={props.chain} />
      <strong>{props.name}</strong>
    </p>
  )
}

/** The fee coin's price in dollars, where the host gives prices and the fee is in ETH. */
const feePrice = (coin: FeeCoin, chain: number, quotes: Quotes | null): number | null => (coin === 'ETH' && quotes ? usdOf(chain, oneOf(null), quotes) : null)

/** The review's fee (data-testid="relayer-cost", the fee its first data-value) on one line, "Fee ≤
 * 0.00022 ETH · $0.71", its value in dollars where the host gives prices and the fee is in ETH
 * (design/components.css, 50; C, Q215), and under it in bold, where the fee and the amount are both
 * ETH, the total that leaves at most: the amount and the fee as shown (lib/amounts.ts, feeCeiling),
 * so the figures add up. `wallet`: sent from the person's own Winterlock Wallet. `most`: the fee
 * the options are set to (FeeOptions, LowGasChoice), in place of the review's. `mark`: how often
 * "Send when gas is low" has been checked or unchecked on this review; from the first, the fee in
 * its coin and its dollars each take the amber marker (design/components.css, 50, .mark-updated),
 * drawn anew at each change by a new key. */
export function ReviewFee(props: { review: SendReview; chain: number; quotes: Quotes | null; wallet: boolean; most?: bigint; mark?: number }) {
  const { fee } = props.review
  if (!fee) return <p data-testid="relayer-cost">{TEXTS.noFee}</p>
  const marked = (figure: ComponentChildren, part: 'coin' | 'usd') =>
    props.mark ? (
      <span class="mark-updated" key={`${part}-${props.mark}`} data-testid={`fee-mark-${part}`}>
        {figure}
      </span>
    ) : (
      figure
    )
  const most = props.most ?? fee.total
  const price = feePrice(fee.coin, props.chain, props.quotes)
  const usd = price !== null ? feeUsdText(most, price) : null
  const total = fee.coin === 'ETH' && !props.review.token ? props.review.amount + feeCeiling(most, 18) : null
  return (
    <div class="review-fee" data-testid="review-fee">
      <p class="review-fee__line" data-testid="relayer-cost">
        <Term tip={TEXTS.feeTip(props.wallet)}>{TEXTS.fee}</Term> <span aria-hidden="true">≤</span>
        <span class="sr-only">{TEXTS.atMost}</span> {marked(<Amount value={most} decimals={FEE_DECIMALS[fee.coin]} unit={fee.coin} round="fee" />, 'coin')}
        {usd !== null && (
          <>
            <span aria-hidden="true"> · </span>
            <span class="fee-usd" data-testid="fee-usd" data-usd={usd}>
              {marked(`$${usd}`, 'usd')}
            </span>
          </>
        )}
      </p>
      {total !== null && (
        <p class="review-fee__total" data-testid="send-total">
          {TEXTS.total} <Amount value={total} decimals={18} unit="ETH" round="exact" />
        </p>
      )}
    </div>
  )
}

/** The hold's words on a review: "Hold to sign and send", or "Hold to sign" where it only signs
 * (`sends` false: a team Safe's transaction others must still sign); "anyway" after either where a
 * warning stands (`warned`). */
export const holdLabel = (sends: boolean | undefined, warned: boolean) => (sends === false ? (warned ? TEXTS.holdSignAnyway : TEXTS.holdSign) : warned ? TEXTS.holdAnyway : TEXTS.hold)

/** The review's summary on its dusk band: "Send 0.01 ETH to", the recipient's picture with `name`
 * over its address, never in its place, and under it where a typed name came from (`source`) and
 * the warning of a contract on another network (`elsewhere`, #201); the network; "Max, less the
 * fee." and the token's contract where they apply. `toWallet`: sent to the person's own Winterlock
 * Wallet, whose picture takes the badge. */
export function ReviewSummary(props: { review: SendReview; chain: number; network: string; name: { name: string; kind: string } | null; source?: Pick<NameShown, 'from' | 'line'> | null; toWallet: boolean; elsewhere: number[] }) {
  const { review, chain, toWallet } = props
  const rowName = props.name
  const reviewName = props.source
  const reviewElsewhere = props.elsewhere
  return (
    <div class="tx-summary tx-summary--lead review-summary stratum--bleed" data-testid="review-summary">
      <p class="tx-band__verb">Send</p>
      <div class="tx-band__poster">
        <TokenMark symbol={review.unit} logo={tokenLogo(chain, review.token ?? null)} />
        <PosterAmount value={review.amount} decimals={review.decimals} unit={review.unit} />
      </div>
      <p class="tx-band__verb">to</p>
      {/* the name over the address (rowName), never in its place, and where a typed name came
          from under the address; the form's warning of a contract on another network under
          it (#201) */}
      <AddrFull
        value={review.to}
        hash={toWallet}
        name={
          rowName && (
            <span data-testid="review-name" data-kind={rowName.kind}>
              {rowName.name}
            </span>
          )
        }
      >
        {(reviewName || reviewElsewhere.length > 0) && (
          <>
            {reviewName && (
              <p class="t-small t-muted" data-testid="review-name-source" data-from={reviewName.from}>
                {reviewName.line}
              </p>
            )}
            <ContractElsewhere chain={chain} on={reviewElsewhere} testid="review-elsewhere" />
          </>
        )}
      </AddrFull>
      <ReviewNetwork chain={chain} name={props.network} />
      {review.less && (
        <p class="t-small" data-testid="send-max-less">
          {TEXTS.maxLess}
        </p>
      )}
      {review.token && (
        <p class="t-small">
          Token contract <PicAddr value={review.token} copy />
        </p>
      )}
    </div>
  )
}

/** In the review, nothing to see: where it leaves the page as its payment is `signed`, how it gives
 * way to what follows (pay-motion.ts; the page still holds it as this cleans up). */
function ReviewLeaves(props: { signed: { current: boolean } }) {
  useLayoutEffect(
    () => () => {
      const el = document.querySelector<HTMLElement>('main.screen[data-testid="send"]')
      if (props.signed.current && el) reviewLeaves(el)
      props.signed.current = false
    },
    [],
  )
  return null
}

/** Under the review's Details: the nonce, the exact amount, who the fee pays and which key signs;
 * then what the host adds (`children`). */
export function ReviewDetails(props: { review: SendReview; children?: ComponentChildren }) {
  const { review } = props
  return (
    <TxDetails nonce={BigInt(review.nonce)} amount={{ value: review.amount, decimals: review.decimals, unit: review.unit }}>
      {review.fee && review.fee.receiver !== zeroAddress && (
        <>
          <dt>{TEXTS.feeTo}</dt>
          <dd>
            <AddrFull value={review.fee.receiver} testid="fee-receiver" />
          </dd>
        </>
      )}
      {review.key && (
        <>
          <dt>{TEXTS.key}</dt>
          <dd data-testid="signing-key">{review.key}</dd>
        </>
      )}
      {props.children}
    </TxDetails>
  )
}

/** Keeps the review's folds (Fee options, Details) on one row and opening upward over the review
 * so the hold button stays in view. Opening one closes the other; Escape or a tap outside closes
 * the open fold. */
export function ReviewFolds(props: { children: ComponentChildren }) {
  const ref = useRef<HTMLDivElement>(null)
  useEffect(() => {
    const wrap = ref.current
    if (!wrap) return
    const fit = (d: HTMLDetailsElement) => {
      const body = d.querySelector<HTMLElement>(':scope > .disclosure__body')
      if (!body) return
      if (!d.open) {
        body.style.maxHeight = ''
        return
      }
      const screen = wrap.closest('.screen')
      const bar = screen?.querySelector('.screen-bar--sticky')
      const top = bar ? bar.getBoundingClientRect().bottom : (screen?.getBoundingClientRect().top ?? 0)
      const room = Math.floor(wrap.getBoundingClientRect().top - top - 8)
      if (room > 0) body.style.maxHeight = `${room}px`
    }
    const sync = (opened?: HTMLDetailsElement) => {
      for (const d of wrap.querySelectorAll<HTMLDetailsElement>(':scope > details')) {
        if (opened && opened.open && d !== opened && d.open) d.open = false
        fit(d)
      }
    }
    const onToggle = (e: Event) => {
      const t = e.target
      if (t instanceof HTMLDetailsElement && t.parentElement === wrap) sync(t)
    }
    const onKey = (e: KeyboardEvent) => {
      if (e.key !== 'Escape') return
      const open = wrap.querySelector<HTMLDetailsElement>(':scope > details[open]')
      if (!open) return
      open.open = false
      open.querySelector<HTMLElement>(':scope > summary')?.focus()
    }
    const onOutside = (e: PointerEvent) => {
      if (!(e.target instanceof Node) || wrap.contains(e.target)) return
      for (const d of wrap.querySelectorAll<HTMLDetailsElement>(':scope > details[open]')) d.open = false
    }
    const onResize = () => sync()
    wrap.addEventListener('toggle', onToggle, true)
    addEventListener('keydown', onKey)
    addEventListener('pointerdown', onOutside)
    addEventListener('resize', onResize)
    sync()
    return () => {
      wrap.removeEventListener('toggle', onToggle, true)
      removeEventListener('keydown', onKey)
      removeEventListener('pointerdown', onOutside)
      removeEventListener('resize', onResize)
    }
  }, [])
  return (
    <div class="review-folds" ref={ref}>
      {props.children}
    </div>
  )
}

/** The review's fee options (lib/send-fees.ts; design/components.css, 50, "Fee options"), a quiet
 * fold under the fee, closed at first, its summary the choice. Open, two parts: the speeds, each a
 * radio with its rough wait, its most paid in the fee's `coin` and that in dollars where `price`
 * gives it; and the tip, "+ tip" a step up to the host's most and "Less tip" a step down, the gwei
 * it adds and the fee it makes on lines of their own. While sending when gas is low is checked
 * (LowGasChoice), no speed is chosen and the tip is off; choosing a speed sends at once again. The
 * choice goes to `onChoice`. */
export function FeeOptions(props: { fees: SendFees; coin: FeeCoin; price: number | null; choice: FeeChoice; onChoice: (c: FeeChoice) => void }) {
  const { fees, coin, choice, price } = props
  const name = useId()
  const speedId = useId()
  const lowChosen = choice.lowGas
  const most = (total: bigint) => <Amount value={total} decimals={FEE_DECIMALS[coin]} unit={coin} round="fee" />
  const fee = (total: bigint) => (
    <span class="fee-choice__fee">
      {most(total)}
      {price !== null && <small>${feeUsdText(total, price)}</small>}
    </span>
  )
  const set = (c: Partial<FeeChoice>) => props.onChoice({ ...choice, ...c })
  return (
    <details class="disclosure fee-options" data-testid="fee-options" data-choice={lowChosen ? 'lowGas' : choice.speed} data-tips={choice.tips}>
      <summary class="disclosure__summary">
        {FEE_TEXTS.title}: {choiceWords(fees, choice)}
      </summary>
      <div class="disclosure__body">
        <fieldset class="choice-group fee-options__part" aria-labelledby={speedId}>
          <legend class="field__label" id={speedId}>
            {FEE_TEXTS.speed}
          </legend>
          {SPEEDS.map((sp) => (
            <label key={sp} class="choice fee-choice">
              <input type="radio" name={name} value={sp} data-testid={`fee-speed-${sp}`} checked={!lowChosen && choice.speed === sp} onChange={() => set({ speed: sp, lowGas: false })} />
              <span class="fee-choice__body">
                <span class="fee-choice__words">
                  {FEE_TEXTS.speeds[sp]}
                  <small>{waitWords(fees.speeds[sp].wait)}</small>
                </span>
                {fee(fees.speeds[sp].total)}
              </span>
            </label>
          ))}
        </fieldset>
        <div class="fee-tip fee-options__part" data-testid="fee-tip" data-tips={choice.tips}>
          <p class="fee-tip__words">
            <span class="field__label">{FEE_TEXTS.tip}</span>
            {choice.tips && !lowChosen ? (
              <>
                <small>{FEE_TEXTS.tipOf(tipGwei(fees, choice.tips))}</small>
                <small data-testid="fee-tip-total">
                  {FEE_TEXTS.tipFee} {most(feeFor(fees, choice))}
                </small>
              </>
            ) : (
              <small>{FEE_TEXTS.tipNone}</small>
            )}
          </p>
          <button type="button" class="btn btn--quiet fee-tip__step" data-testid="fee-tip-less" aria-label={FEE_TEXTS.tipLess} title={FEE_TEXTS.tipLess} disabled={lowChosen || choice.tips <= 0} onClick={() => set({ tips: choice.tips - 1 })}>
            −
          </button>
          <button type="button" class="btn btn--quiet fee-tip__step" data-testid="fee-tip-more" disabled={lowChosen || choice.tips >= fees.tip.most} onClick={() => set({ tips: choice.tips + 1 })}>
            {FEE_TEXTS.tipMore}
          </button>
        </div>
      </div>
    </details>
  )
}

/** Sending when gas is low (lib/send-fees.ts; design/components.css, 50, "When gas is low"), a
 * design option: a check box of its own under the review's fee, "Send when gas is low" on one
 * line with no chevron, in the regular weight. Checked, the fee line and the total take its fee,
 * and under it opens its note: it waits until gas is low, for up to 7 days (the relayer's
 * maxWaitSeconds), but the signed payment has no end date: anyone can still send it until a
 * cancellation, which costs a fee, uses its nonce (Q229). Only on Ethereum, where the host gives
 * the option (SendForm). */
export function LowGasChoice(props: { on: boolean; onChange: (on: boolean) => void }) {
  const { on } = props
  return (
    <div class="fee-low-gas" data-testid="fee-low-gas-part">
      <label class="choice fee-low-gas__choice">
        <input type="checkbox" data-testid="fee-low-gas" checked={on} onChange={() => props.onChange(!on)} />
        <span>{FEE_TEXTS.lowGas}</span>
      </label>
      {on && (
        <p class="fee-low-gas__body" data-testid="fee-low-gas-body">
          {FEE_TEXTS.lowGasNote}
        </p>
      )}
    </div>
  )
}

/** Send's form on one token (`token`, null for ETH) on the port's network, and its review: the
 * amount (in dollars too, where the token has a price), the amount's line, the network, "To" with
 * the address book beside it, then Review in the foot; the review, then a hold to sign where the
 * host signs. `back`: where the screen's back control leads. */
function SendForm(props: { port: SendPort; token: Address | null; back: string } & SendOver) {
  const { port } = props
  const chain = port.chain
  const { env } = useWallet()
  // the token the form sends; "Send that token instead" switches it
  const [token, setToken] = useState<Address | null>(props.token)
  // its symbol and decimals: at once for ETH and a token the chain prices, else as the host reads it
  const [label, setLabel] = useState<{ symbol: string; decimals: number } | null>(() => knownLabel(chain, props.token))
  // what the account holds of it, null while it is read
  const [balance, setBalance] = useState<bigint | null>(null)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  const [to, setTo] = useState('')
  // a name typed into "To" and its lookup, where Send takes names (lib/ens.ts)
  const names = namesOn(chain)
  const nameChain = nameChainOf(chain)
  const [named, setNamed] = useState<NamedTo | null>(null)
  // the name over the address on the review, as it stood when Review was pressed
  const [reviewName, setReviewName] = useState<NameShown | null>(null)
  // the name the person's own records give the address "To" holds (ToRecipient)
  const [recordName, setRecordName] = useState<{ address: Address; kind: 'own' | 'book'; name: string } | null>(null)
  // the amount in the token's units, as typed or as the slider set it
  const [amount, setAmount] = useState('')
  // the amount in dollars, while the field shows dollars (`inUsd`)
  const [usd, setUsd] = useState('')
  const [inUsd, setInUsd] = useState(false)
  // Max on the slider, unchanged since: the host's review sends all of it (lib/send-max.ts)
  const [max, setMax] = useState(false)
  const [book, setBook] = useState(false)
  // the address book's button, which takes focus back when the book closes
  const bookButton = useRef<HTMLButtonElement>(null)
  const [review, setReview] = useState<SendReview | null>(null)
  // ETH refused by a token's contract: the token, for the button that sends it instead
  const [instead, setInstead] = useState<TokenAt | null>(null)
  const act = useAction()
  const amountId = useId()
  const balanceId = useId()
  const toId = useId()
  const bookId = useId()
  // sent from the person's own Winterlock Wallet: "your wallet" in the review's lines
  const fromWallet = isOwnWallet(port.own, port.safe)
  // sent to it: its picture takes the badge, as its signer signs with hash-based keys
  const toWallet = !!review && isOwnWallet(port.own, review.to)
  // the host's fee options for the review, where it gives them, and what they are set to: shown
  // in the review's fee and total; what is signed stays the review (lib/send-fees.ts)
  const [fees, setFees] = useState<SendFees | null>(null)
  const [feeChoice, setFeeChoice] = useState<FeeChoice>(NORMAL)
  // how often "Send when gas is low" was checked or unchecked on this review: the fee's figures
  // marked at each (ReviewFee)
  const [feeMark, setFeeMark] = useState(0)

  // a new review asks the host for its fee options afresh, Normal, no tip and sent at once; back on
  // the form, none
  useEffect(() => {
    setFees(null)
    setFeeChoice(NORMAL)
    setFeeMark(0)
    if (!review?.fee || !port.fees) return
    let live = true
    port.fees(review).then(
      (f) => live && setFees(f),
      () => live && setFees(null),
    )
    return () => {
      live = false
    }
  }, [review?.to, review?.token, review?.amount, review?.nonce, review?.fee?.total])

  useEffect(() => {
    let live = true
    // none on a test network
    port.quotes().then(
      (q) => live && setQuotes(q),
      () => live && setQuotes(null),
    )
    return () => {
      live = false
    }
  }, [])

  // what the account holds of the token, and its label where the app doesn't know it, again where
  // the token changes
  useEffect(() => {
    let live = true
    const known = knownLabel(chain, token)
    setBalance(null)
    setLabel(known)
    port.token(token).then(
      (got) => {
        if (!live) return
        setBalance(got.balance)
        if (got.label.decimals !== undefined) setLabel({ symbol: got.label.symbol ?? known?.symbol ?? 'tokens', decimals: got.label.decimals })
      },
      () => {
        // no balance on the line; the host's review reads the token again
      },
    )
    return () => {
      live = false
    }
  }, [token])

  // a name in "To": looked up once typing stops, the line under the field saying so meanwhile
  useEffect(() => {
    const typed = to.trim()
    if (!names || !looksLikeName(typed)) {
      setNamed(null)
      return
    }
    let live = true
    setNamed({ typed, chain: nameChain, got: null })
    const wait = setTimeout(() => {
      ensAddress(env.db, typed, chain).then(
        (got) => live && setNamed({ typed, chain: nameChain, got }),
        () => live && setNamed({ typed, chain: nameChain, got: { ok: false, name: null, why: 'no-answer', chain: 1 } }),
      )
    }, NAME_WAIT_MS)
    return () => {
      live = false
      clearTimeout(wait)
    }
  }, [to])

  // the recipient in full, once the field holds an address or a name that gave one: the field
  // itself cuts it off
  const toAddress = (() => {
    try {
      return recipientOf(to, names ? named : undefined)
    } catch {
      return null
    }
  })()
  // the name over it, where it came from one
  const toName = toAddress && named?.got?.ok ? nameShown(named.got, nameChain, recordName?.address === toAddress ? recordName : null) : undefined
  // the networks where it is a contract while it has no code on this one (#201), warned of under it
  // on the form and the review; never the person's own Winterlock Wallet, which can be created at
  // its address on any network
  const elsewhere = useContractElsewhere(chain, toAddress && !isOwnWallet(port.own, toAddress) ? toAddress : null)
  const reviewElsewhere = review && review.to === toAddress ? elsewhere : []

  // the amount's unit, beside the figure: ETH, or the token's symbol once it is read
  const unit = token === null ? 'ETH' : label ? tokenUnit(label.symbol) : ''
  const decimals = label?.decimals
  // the price of one, where the network prices the token: the field switches to dollars
  const price = quotes && coinOf(chain, token) ? usdOf(chain, oneOf(token), quotes) : null
  const dollars = inUsd && price !== null
  const share = max ? 100 : balance !== null && decimals !== undefined ? shareOf(amount, balance, decimals) : 0
  // the amount in the other unit, on the line
  const other = (() => {
    if (price === null || decimals === undefined || !amount) return null
    if (dollars) return `${amount} ${unit}`
    const v = usdFor(amount, decimals, price)
    return v === null ? null : `≈ $${usdText(Number(v))}`
  })()
  const held = balance !== null && decimals !== undefined && !!label
  // the balance's value in dollars, while the field shows dollars
  const heldUsd = held && dollars ? (usdOf(chain, { token, symbol: label!.symbol, decimals: decimals!, balance: balance! }, quotes!) ?? 0) : null
  const figure = dollars ? usd : amount
  const busy = act.busy
  const unitSwitch = price !== null && (
    <button type="button" class="menu-button unit-switch" aria-pressed={dollars} aria-label={TEXTS.inUsd} title={TEXTS.inUsd} data-testid="unit-switch" disabled={busy} onClick={switchUnits}>
      <svg class="menu-button__icon" aria-hidden="true" focusable="false">
        <use href={icon('amount-units')} />
      </svg>
    </button>
  )
  // the amount in the other unit always stands where the token has a price: "≈ $0.00", or
  // "0 ETH", while none is typed
  const lineOther = price !== null && <LineOther text={other ?? (dollars ? `0 ${unit}` : `≈ $${usdText(0)}`)} room={held ? lineRoom(balance!, decimals!, unit, price, dollars) : null} />
  const lineBalance = (() => {
    if (!held) return null
    const words = lineBalanceWords(balance!, decimals!, unit, heldUsd)
    return (
      <p class="send-share__balance" data-testid="send-balance" data-value={balance!.toString()}>
        <BalanceMax label={words.label} exact={words.exact} id={balanceId} disabled={busy || balance === 0n} onMax={() => slide(MAX)} />
      </p>
    )
  })()

  /** The amount typed in the field: in the token's units, or in dollars. */
  function typed(text: string) {
    setMax(false)
    if (!dollars) return setAmount(text)
    setUsd(text)
    setAmount(decimals !== undefined ? tokensFor(text, price!, decimals) : '')
  }

  /** A share of the balance from the slider, or Max from the balance on the line: MAX, 100, is all
   * of it (lib/send-amount.ts, shareFill). */
  function slide(s: number) {
    if (balance === null || decimals === undefined) return
    const f = shareFill(balance, s, decimals, price)
    setAmount(f.amount)
    setMax(f.max)
    if (price !== null) setUsd(f.usd)
  }

  /** The address book closed by its button, Escape or a tap outside: focus back on its button. */
  function closeBook() {
    setBook(false)
    bookButton.current?.focus()
  }

  /** The field in dollars, or back in the token's units. */
  function switchUnits() {
    if (!dollars && price !== null && decimals !== undefined) setUsd(amount ? (usdFor(amount, decimals, price) ?? '') : '')
    setInUsd(!dollars)
  }

  /** The host's review of what the form holds: the amount as typed, never parsed here. */
  async function next(e?: Event) {
    e?.preventDefault()
    if (busy) return
    setInstead(null)
    const shownName = toName ?? null
    const r = await act.run(async (step) => {
      const recipient = recipientOf(to, names ? named : undefined)
      try {
        return await port.review({ to: recipient, amount, token, max, balance }, step)
      } catch (err) {
        if (err instanceof TokenRefused) setInstead(err.token)
        throw err
      }
    })
    if (!r) return
    setReviewName(shownName)
    setReview(r)
  }

  /** The form on the token whose contract refused the ETH: the amount stays, and "To" is emptied
   * for the recipient's address. */
  function sendInstead(t: TokenAt) {
    setToken(getAddress(t.address))
    setMax(false)
    setInUsd(false)
    setTo('')
    setInstead(null)
    act.setError(null)
  }

  /** Signed and sent by the host, which leads on from there. */
  function sign() {
    const r = review
    if (!r || !port.sign || busy) return
    signed.current = true
    void act.run((step) => port.sign!(r, step, fees ? feeChoice : undefined))
  }

  /** Back to the form, every field as it stood. */
  function change() {
    signed.current = false
    act.setError(null)
    setReview(null)
  }

  // the hold was held to its end: the review then gives way to the payment's screen (ReviewLeaves)
  const signed = useRef(false)
  // the payment came back before anything of it was saved: the review again, with why
  useLayoutEffect(() => {
    if (props.unsent) act.setError(TEXTS.unsent(props.unsent.why))
  }, [props.unsent])
  if (props.over) return <>{props.over}</>
  // the endpoint is what to change then, not the payment; a build that sets it has nothing to change
  const endpoint = !!act.error && aboutEndpoint(act.error)

  // a warning stands (a look-alike, an unrecognised contract, a warning list's entry): the hold says
  // "anyway", in the danger tone
  const warned = !!review && needsHold(review.check, review.listed.length > 0)
  // the name over the address in the review's summary: a typed name's (nameShown), else the one the
  // person's own records give it, as "To" showed it on the form (ToRecipient)
  const rowName = review ? (reviewName ?? (recordName && recordName.address.toLowerCase() === review.to.toLowerCase() ? recordName : null)) : null
  // with that name over the address, the recipient checks don't say again that it is known
  const notesCheck = review?.check && rowName ? { ...review.check, known: undefined } : (review?.check ?? null)
  // sending when gas is low: Ethereum alone, where the host gives the option
  const low = !!fees?.lowGas && lowGasOn(chain) && !!review?.fee
  return (
    <Screen title={unit ? TEXTS.titleOf(unit) : TEXTS.title} back={props.back} testid="send" data={{ token: token ?? 'native' }}>
      <OwnAccountsContext.Provider value={port.own}>
        {!review ? (
          <form class="panel" onSubmit={next}>
            {/* the amount first, the token's logo beside its label, in the amount field at one size
                (lib/send-amount.ts, AMOUNT_FIELD), its unit beside it; under it the amount's line */}
            <div class="field send-amount">
              <div class="send-amount__label">
                <span class="send-amount__logo" data-testid="send-logo">
                  <TokenMark symbol={unit || '?'} logo={tokenLogo(chain, token)} />
                </span>
                <label class="field__label" for={amountId}>
                  Amount{unit && <span class="sr-only"> in {dollars ? 'dollars' : unit}</span>}
                </label>
              </div>
              <div class={AMOUNT_FIELD} data-testid="amount-field">
                {dollars && (
                  <span class="poster__sign" aria-hidden="true" data-testid="amount-sign">
                    $
                  </span>
                )}
                <input
                  id={amountId}
                  class="amount-field__input"
                  data-testid="amount-input"
                  disabled={busy}
                  inputMode="decimal"
                  autocomplete="off"
                  aria-describedby={held ? balanceId : undefined}
                  value={figure}
                  onInput={(e) => typed((e.target as HTMLInputElement).value)}
                  placeholder={dollars ? '0.00' : '0.01'}
                />
                {!dollars && unit && (
                  <span class="poster__unit" aria-hidden="true" data-testid="amount-unit">
                    {unit}
                  </span>
                )}
              </div>
              <div class="send-share send-share--lines">
                <div class="send-share__sliders">
                  <div>
                    <ShareLine slider={<ShareSlider share={share} onShare={slide} disabled={busy || balance === null} describedBy={held ? balanceId : undefined} />} other={lineOther} unitSwitch={unitSwitch} balance={lineBalance} />
                  </div>
                </div>
              </div>
            </div>
            <SendNetwork chain={chain} name={port.network} />
            {/* "To", and the address book's button beside it: the book opens upward over the
                field's row; the address the field holds under it, with the name the person's
                records give it or the hint to add it to the address book (ToRecipient) */}
            <div class="field send-to" data-book-root>
              <label class="field__label" for={toId}>
                To
              </label>
              <div class="to-field">
                <input id={toId} class="input" data-testid="to-input" disabled={busy} autocomplete="off" spellcheck={false} value={to} onInput={(e) => setTo((e.target as HTMLInputElement).value)} placeholder={names ? NAME_TEXTS.placeholder : '0x…'} />
                <BookButton open={book} controls={bookId} disabled={busy} buttonRef={bookButton} onToggle={() => setBook(!book)} />
                {book && (
                  <RecipientBook
                    id={bookId}
                    chain={chain}
                    from={port.safe}
                    onClose={closeBook}
                    onPick={(a) => {
                      setTo(a)
                      setBook(false)
                    }}
                  />
                )}
              </div>
              {named && <NameState named={named} />}
            </div>
            {toAddress && <ToRecipient address={toAddress} chain={chain} from={port.safe} testid="to-address" disabled={busy} ens={toName} elsewhere={elsewhere} onKnown={setRecordName} />}
            {busy && <Progress step={act.step} started={act.started} />}
            <ErrorLine error={act.error} />
            {instead && <TokenInstead token={instead} onSwitch={() => sendInstead(instead)} />}
            {/* the one action, pinned where the review's hold then stands */}
            <ScreenFoot testid="send-form-foot">
              <button class="btn btn--primary" type="submit" data-testid="review" disabled={busy}>
                {TEXTS.review}
              </button>
            </ScreenFoot>
          </form>
        ) : (
          <Panel title={TEXTS.check} testid="send-review" class="send-review">
            <ReviewLeaves signed={signed} />
            <ReviewSummary review={review} chain={chain} network={port.network} name={rowName} source={reviewName} toWallet={toWallet} elsewhere={reviewElsewhere} />
            {/* a listing's warning first, then the recipient checks */}
            {review.listed.length > 0 && <ListWarning hits={review.listed} onAllowed={(h) => setReview({ ...review, listed: review.listed.filter((x) => x !== h) })} />}
            <RecipientNotes check={notesCheck} away={review.checkAway ?? null} what={review.token ? 'tokens' : 'ETH'} wallet={fromWallet} listed={review.listed.length > 0} name={reviewName?.ens} />
            <div class="tx-receipt">
              <ReviewFee review={review} chain={chain} quotes={quotes} wallet={fromWallet} most={fees ? feeFor(fees, feeChoice) : undefined} mark={feeMark} />
              {low && (
                <LowGasChoice
                  on={feeChoice.lowGas}
                  onChange={(on) => {
                    setFeeChoice({ ...feeChoice, lowGas: on })
                    setFeeMark((n) => n + 1)
                  }}
                />
              )}
              <ReviewFolds>
                {fees && review.fee && <FeeOptions fees={fees} coin={review.fee.coin} price={feePrice(review.fee.coin, chain, quotes)} choice={feeChoice} onChoice={setFeeChoice} />}
                <ReviewDetails review={review} />
              </ReviewFolds>
            </div>
            <ScreenFoot testid="send-foot">
              {/* in the foot, so it is seen beside its buttons on a short panel too */}
              <ErrorLine error={act.error} />
              {busy ? (
                <Progress step={act.step} started={act.started} />
              ) : (
                <>
                  {/* after a failed signature, Change leads back to a fresh review */}
                  {!act.error && <HoldButton signs label={!port.sign ? TEXTS.signElsewhere : holdLabel(review.sends, warned)} tone={warned ? 'danger' : undefined} disabled={!port.sign} testid="hold-send" look={SEND_HOLD} onDone={sign} />}
                  {endpoint && (
                    <button type="button" class="btn btn--primary" data-testid="send-again" onClick={() => next()}>
                      {TEXTS.again}
                    </button>
                  )}
                  {endpoint && !flatTestnets() ? (
                    <a class="btn btn--secondary" href="#/settings/networks" data-testid="change-rpc">
                      {TEXTS.changeRpc}
                    </a>
                  ) : (
                    <button type="button" class="btn btn--secondary" data-testid="edit-payment" onClick={change}>
                      {TEXTS.change}
                    </button>
                  )}
                </>
              )}
            </ScreenFoot>
          </Panel>
        )}
      </OwnAccountsContext.Provider>
    </Screen>
  )
}

/** Where a transaction the relayer took stands, in one line, from its view (null: it gave none yet).
 * Not for a refusal, which each screen shows as a problem. `wallet`: the member's own Safe. */
export function relayedLine(relay: RelayedView | null, wallet?: boolean): string {
  return relay?.status === 'included'
    ? relay.callSuccess === false
      ? `The relayer sent it, but ${wallet ? 'your wallet’s' : 'the Safe’s'} call failed: the nonce is used.`
      : 'The relayer sent it: executed.'
    : relay?.status === 'waiting'
      ? `Handed to the relayer: ${relay.reason ?? 'it sends it soon'}.`
      : 'Handed to the relayer: it sent it and waits for a block.'
}

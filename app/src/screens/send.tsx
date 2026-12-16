// New transfer (design/components.css, 50): the list of what to send, the form on one token, the
// recipient checks, the review and the signature. Home's Send opens the list (/send); a token's page
// opens the form on its token (/send/token/{token}); a pending transaction's Replace opens the form
// filled in from it (/send/{nonce}/{hash}), or the list at its nonce. The list holds what the
// account holds on every network it is on, as Home lists it, each row a token on a network; the form
// acts on the network of the row picked, and only the form does: its route names that network, and
// the Home's where it is another (lib/send-routes.ts; #195). The form and its review name the
// network, with its logo. SentResult, where a 1-of-1 Safe's transaction stands once handed to the
// relayer, is used by other screens too.

import type { ComponentChildren } from 'preact'
import { useEffect, useId, useMemo, useRef, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { short } from '../lib/chain'
import { useApp } from '../app'
import { type AdminSafeView, type Quoted, type Sent, createSolo, adminProposeTx, adminSafeView, adminSendTx, handInDirect, mostPaid, quoteTransfer, transferCall } from '../lib/admin-flows'
import { type ChainOffer, type RelayedView, chainOffer } from '../lib/relayer'
import { ctxFor, safeCallFails } from '../lib/chain'
import { networksOf, readCtx, shownName } from '../lib/account-networks'
import { joinedSafes } from '../lib/admin-join'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import type { Hex } from '../lib/db'
import { type Env, type Transfer, parseAddress, refusePaymentToOwner, tokenInfo } from '../lib/flows'
import { parseUnits, safeTx } from '../lib/safe'
import { AddrBlocks, AddrPic, HASH_WORDS, NetworkMark, ShortAddr, ErrorLine, Explorer, Panel, Progress, Screen, ScreenFoot, Term, go, icon, summaryClass, useAction } from '../ui'
import { BalanceChanges, signLabel } from './balance-changes'
import { type EstimateState, type TokenInfo, withoutEstimate } from '../lib/balance-changes'
import { type Held, type Sorted, noteTokens, sortedHoldings } from '../lib/held-tokens'
import { isIn } from '../lib/hidden-tokens'
import { FeeUsd, PosterAmount, RowAmount, TokenMark, TokenRow, TxDetails, tokenPage } from './safe-shared'
import { KeysNotice, NonceChoice } from './replace-cancel'
import { type QuotedAt, proposeAt, quoteTransferAt, sendAt } from '../lib/replace'
import { BookButton, BookFold, BookPicks, ContractElsewhere, HoldGate, NAME_TEXTS, type NameShown, NameState, type NamedTo, RecipientBook, RecipientNotes, ToRecipient, TokenInstead, nameFailure, nameShown, useContractElsewhere } from './recipients'
import { ensAddress, nameChainOf, namesOn } from '../lib/ens'
import { type RecipientCheck, checkRecipient, needsHold, recordRecipient, refuseTokenToItself } from '../lib/recipients'
import { TEXTS as CHAIN_TEXTS, chainErrorReason } from '../lib/chain-errors'
import { type TokenAt, TokenRefused, refuseEthNotTaken } from '../lib/recipient-wallets'
import { ListWarning } from './warning-lists'
import type { ReplacementOverride } from '../lib/reserve'
import { LastKeyGate } from './last-key'
import { type Hit, listHits } from '../lib/warning-lists'
import { listingHash, payees, queue, safeTxHash } from '../lib/flows'
import { queuesFor, transaction } from '../lib/queues'
import { decode, exactUnits, fromService } from '../lib/safe'
import { rowUnits } from '../lib/amounts'
import { type Quotes, coinOf, oneOf, quotesFor, usdOf, usdText } from '../lib/prices'
import { tokenLogo } from '../lib/token-logos'
import { AMOUNT_FIELD, MAX, STOPS, balanceUnits, balanceUsd, shareFill, shareOf, snapShare, tokensFor, usdFor, widestUnits } from '../lib/send-amount'
import { type FeeCoin, quoteAll } from '../lib/send-max'
import { FIRST_LOOKS, type SendLooks, type SliderLook, isLine, isTight, lineOf, sendLooks } from '../lib/send-looks'
import { sendList, sendPick, txPage } from '../lib/send-routes'
import { knownLabel, readToken, routeNetwork, routeToken } from './token'

/** The sentences #70 and #76 added or changed here, in one place (wl-market reads them). `wallet`:
 * the member's own Safe, "your wallet". */
const TEXTS = {
  /** data-testid="relayer-cost" with data-debt="setup" and "create": the part of the fee that pays
   * back a setup, in words; its amount is under Details (data-testid="tx-setup-gas") */
  setupIncluded: (wallet: boolean) => `including the first set-up of your Winterlock signer on ${wallet ? 'your wallet' : 'this Safe'}`,
  createIncluded: 'including the creation of your wallet and the first set-up of your Winterlock signer on it',
  /** data-testid="tx-setup-gas", under Details: the label before the setup's gas */
  setupGas: (create: boolean) => (create ? 'Creating your wallet and setting up your Winterlock signer' : 'First set-up of your Winterlock signer'),
  /** data-testid="create-first" */
  notYet: (chain: string) => `Your wallet isn’t on ${chain} yet. First the relayer creates it and sets up your Winterlock signer on it, at its own cost. Then it quotes this transfer`,
  /** the title while the transfer goes at an open nonce, in place of what is pending there */
  replaceTitle: (nonce: number) => `Replace at nonce ${nonce}`,
  /** the list's title, and the form's with the token it sends */
  title: 'Send',
  titleOf: (unit: string) => `Send ${unit}`,
  /** data-testid="send-prefilled": the form filled in from the transaction it replaces */
  prefilled: 'Filled in from the transaction it replaces: change what you need.',
  /** data-testid="review-competes": before signing a transfer at an open nonce */
  competes: (pending: number, nonce: number) =>
    `It competes with ${pending === 1 ? 'the transaction' : `the ${pending} transactions`} pending at nonce ${nonce}: whichever is executed first uses the nonce up, and the ${pending === 1 ? 'other' : 'others'} can’t execute any more.`,
  reading: 'Reading…',
  /** the list's last fold: a token by its contract */
  otherToken: 'Another token',
  tokenContract: 'Token contract',
  next: 'Next',
  /** the share slider and the $ switch (design/components.css, 50) */
  slider: 'Share of the balance',
  share: (s: number) => (s >= 100 ? 'Max, all of it' : `${s} %`),
  stop: (s: number) => (s >= 100 ? 'Max' : `${s}%`),
  inUsd: 'Amount in dollars',
  balance: 'Balance: ',
  /** G4's balance, the button that sets Max (lib/send-looks.ts, 'half-max'): "Max: 0.42" */
  max: 'Max: ',
  /** the balance's line is a button that sets the amount to Max: its name after its words */
  balanceMax: 'set the amount to Max',
  /** data-testid="send-max-less": on the review, the amount at Max less the relayer's fee (lib/send-max.ts) */
  maxLess: 'Max, less the fee.',
  /** the network the form acts on, between the amount and "To", and in the review's sentence after
   * the recipient (#195; design/components.css, 49 and 50) */
  on: 'On',
  onReview: 'on',
}

/** The looks' names where the play page shows them together (lib/send-looks.ts). */
const LOOK_NAMES: Record<SliderLook, string> = {
  track: 'A · Track',
  bands: 'B · Bands',
  chars: 'C · Characters',
  hairline: 'D · Hairline',
  segments: 'E · Segments',
  underline: 'F · Underline',
  half: 'G · Half',
  'half-over': 'G1 · Balance over',
  'half-under': 'G2 · Balance under',
  'half-line': 'G3 · One line',
  'half-max': 'G4 · Max on the line',
  'track-line': 'B · Switch first, balance at the end',
  'half-max-tight': 'G5 · G4 close to the amount',
  'track-line-tight': 'B · Close to the amount',
}

/** The slider a look draws: G's on G's lines, A's track on B's (lib/send-looks.ts, LINE_LOOKS,
 * lineOf). */
const drawnLook = (l: SliderLook): SliderLook => (lineOf(l) === 'track-line' ? 'track' : isLine(l) ? 'half' : l)

// Use the very same decimals to interpret the input and to show what will be signed (#137).
// The review and the receipt never consult the form's changing token label.
type SendReview = Transfer & { decimals: number; unit: string }

function tokenUnit(symbol?: string) {
  const name = symbol?.trim()
  return name && name.toUpperCase() !== 'ETH' && !/\p{C}/u.test(name) ? name : 'tokens'
}

export function reviewTransfer(to: Address, amount: string, token: Address | null, info: TokenInfo | null): SendReview {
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

/** Send's routes (app.tsx; lib/send-routes.ts), from what follows /safe/{chain}/{safe}/send:
 * nothing, Send's list; {nonce}, the list at that open nonce; {nonce}/{SafeTx hash}, the form filled
 * in from the transfer it replaces (#70); token/{token}, the form on a token from its page;
 * pick/{token} and {nonce}/pick/{token}, the form on a token picked in the list. A token is its
 * contract, or "native" for the network's ETH. A form's route acts on its own network, `chain`, and
 * a replacement's on the network of the transaction it replaces; after either, home/{chain ID} names
 * the network the account's Home acts on, where it is another (`home`), so the list, the way back
 * and the way home stay there. */
export function sendRoute(rest: string[]): { nonce?: number; replaces?: Hex; token?: Address | null; from?: 'list' | 'token'; home?: number } {
  const nonce = /^\d+$/.test(rest[0] ?? '') ? Number(rest[0]) : undefined
  const at = nonce === undefined ? rest : rest.slice(1)
  const replaces = nonce !== undefined && /^0x[0-9a-fA-F]{64}$/.test(at[0] ?? '') ? (at[0] as Hex) : undefined
  const token = !replaces && (at[0] === 'token' || at[0] === 'pick') && at[1] ? routeToken(at[1]) : undefined
  // what follows a form's token, or a replacement's nonce and the transfer it fills in from
  const after = token !== undefined ? at.slice(2) : nonce !== undefined ? at.slice(replaces ? 1 : 0) : []
  const home = after[0] === 'home' ? routeNetwork(after[1]) : undefined
  return { nonce, replaces, token, from: token === undefined ? undefined : at[0] === 'token' ? 'token' : 'list', ...(home !== undefined ? { home } : {}) }
}

/** The transfer a replacement fills the form in from (#70). */
interface Fill {
  token: Address | null
  to: Address
  /** exact, not rounded for reading (#76) */
  amount: string
}

/** The transfer of ETH or of a token pending at `hash`, where its fields hash to it; null for any
 * other transaction. */
async function readFill(env: Env, chain: number, safe: Address, hash: Hex): Promise<Fill | null> {
  const got = (await transaction(await queuesFor(env.db, chain), hash, listingHash(env.core, chain, safe))).value
  if (got.dataDropped) return null
  const t = fromService(got)
  if ((await safeTxHash(env.core, chain, safe, t)).toLowerCase() !== hash.toLowerCase()) return null
  const d = decode(t, safe).decoded
  if (d.kind === 'eth') return { token: null, to: d.to, amount: exactUnits(d.value, 18) }
  if (d.kind !== 'erc20') return null
  const i = await tokenInfo(await ctxFor(env.db, chain), d.token, { db: env.db })
  return { token: d.token, to: d.to, amount: exactUnits(d.amount, i.decimals) }
}

/** Where Send's form leads back to (`from`: where its token was chosen, a token's page or the list)
 * and the account's Home (`home`), on the network that Home acts on (`homeChain`), whatever the
 * network the form acts on (`chain`): a token's page on the token's network, from that Home, or the
 * list on that Home; a replacement's list at its nonce on the form's network, that Home after it. A
 * replacement's form, filled in, leads back to the Home. */
export function sendBack(p: { chain: number; safe: Address; homeChain: number; token: Address | null; from?: 'list' | 'token'; nonce?: number; filled?: boolean }): { back: string; home: string } {
  const home = `/safe/${p.homeChain}/${p.safe}`
  const back = p.filled ? home : p.from === 'token' ? tokenPage(p.homeChain, p.safe, p.token, p.chain) : p.from === 'list' ? sendList(p.nonce !== undefined ? p.chain : p.homeChain, p.safe, p.nonce, p.homeChain) : home
  return { back, home }
}

/** A new transfer on `chain`; at `nonce`, an open one, it replaces what is pending there, and
 * `replaces`, the SafeTx hash of a transfer there, fills the form in (#70). `token`: the asset
 * chosen, null for ETH; none, Send's list first. `from`: where it was chosen, a token's page or the
 * list, where the screen's back control leads; `home`: the network the account's Home acts on, where
 * it is another than the form's (lib/send-routes.ts). */
export function Send(props: { chain: number; safe: Address; nonce?: number; replaces?: Hex; token?: Address | null; from?: 'list' | 'token'; home?: number }) {
  const app = useApp()
  // the transfer it replaces: undefined while it is read, null where there is none to fill in from
  const [fill, setFill] = useState<Fill | null | undefined>(props.replaces ? undefined : null)
  useEffect(() => {
    if (props.replaces) readFill(app.env, props.chain, props.safe, props.replaces).then(setFill, () => setFill(null))
  }, [])
  const homeChain = props.home ?? props.chain
  if (fill === undefined)
    return (
      <Screen title={props.nonce !== undefined ? TEXTS.replaceTitle(props.nonce) : TEXTS.title} back={`/safe/${homeChain}/${props.safe}`} testid="send">
        <p class="t-muted">{TEXTS.reading}</p>
      </Screen>
    )
  const token = fill ? fill.token : props.token
  if (token === undefined) return <SendList chain={props.chain} safe={props.safe} nonce={props.nonce} home={props.home} />
  const { back, home } = sendBack({ chain: props.chain, safe: props.safe, homeChain, token, from: props.from, nonce: props.nonce, filled: !!fill })
  return <SendForm chain={props.chain} safe={props.safe} nonce={props.nonce} token={token} fill={fill} back={back} home={home} homeChain={homeChain} />
}

/** A row of Send's list: the network's ETH (`token` null) or a token, on `chain`, and what the
 * Safe holds of it there (null where it couldn't be read). */
export type ListRow = { chain: number; token: Address | null; symbol: string; decimals: number; balance: bigint | null }

/** The rows of Send's list on one network, `chain`, from its read (lib/held-tokens.ts,
 * sortedHoldings; `usdc`, the relayer's USDC there): its ETH, on another network than the Home's
 * (`home`) only where it holds some; the relayer's USDC where it holds some and it isn't hidden;
 * then the other tokens it holds, none hidden and none that looks like spam. As Home lists them
 * (safe-shared.tsx, TokenList). */
export function listRows(chain: number, home: number, h: Pick<Sorted, 'eth' | 'usdc' | 'main' | 'choice'>, usdc: Address | null): ListRow[] {
  const eth: ListRow[] = chain === home || (h.eth ?? 0n) > 0n ? [{ chain, token: null, symbol: 'ETH', decimals: 18, balance: h.eth ?? null }] : []
  const u: ListRow[] = usdc && h.usdc && !isIn(h.choice.hidden, usdc) ? [{ chain, token: usdc, symbol: 'USDC', decimals: 6, balance: h.usdc }] : []
  return [...eth, ...u, ...h.main.map((x: Held) => ({ chain, token: x.token, symbol: x.symbol, decimals: x.decimals, balance: x.balance }))]
}

/** Where a row of Send's list leads: the form on its token, on its network (sendPick), and back to
 * this list on the Home's network (`home`) where that is another; at `nonce`, a replacement's, the
 * list holds the network of the transaction it replaces alone, the Home's named after its form. */
export const listHref = (r: ListRow, home: number, safe: Address, nonce?: number) => `#${sendPick(r.chain, safe, r.token, nonce, home)}`

/** A row's value in dollars on Send's list, as Home's row shows it (safe-shared.tsx, TokenList):
 * its balance at the price `quotes` give its token on its network; null where they give none, there
 * are no quotes, or its balance couldn't be read. */
export const rowUsd = (r: ListRow, quotes: Quotes | null): number | null => (quotes && r.balance !== null ? usdOf(r.chain, { token: r.token, symbol: r.symbol, decimals: r.decimals, balance: r.balance }, quotes) : null)

/** Send's list's rows (SendList): each a token row, one link to the form on its token on its
 * network (listHref), its amount, and under it its value in dollars where it has a price (rowUsd),
 * from the prices Home reads (`quotes`). */
export function SendRows(props: { rows: ListRow[]; quotes: Quotes | null; home: number; safe: Address; nonce?: number }) {
  return (
    <ul class="list token-list" aria-label="Tokens" data-testid="send-tokens">
      {props.rows.map((r) => (
        <TokenRow key={`${r.chain}:${r.token ?? 'native'}`} chain={r.chain} symbol={r.symbol} logo={tokenLogo(r.chain, r.token)} href={listHref(r, props.home, props.safe, props.nonce)} testid="send-token" token={r.token ?? undefined} usd={rowUsd(r, props.quotes)}>
          {r.balance !== null && <RowAmount value={r.balance} decimals={r.decimals} unit={r.symbol} />}
        </TokenRow>
      ))}
    </ul>
  )
}

/** Send's list (design/components.css, 50): what Home lists (#195), each a row with its mark, its
 * network's logo on it, its symbol, its network's name, its amount and its value in dollars where it
 * has a price, from the prices Home reads and keeps for minutes (lib/prices.ts, quotesFor), one link
 * to the form on it on its network: the network Home acts on first (`chain`), then each other
 * network the account is on (lib/account-networks.ts, networksOf), its rows as listRows gives them; a network that doesn't
 * answer is left out, the Home's keeping its ETH. Then "Another token", the form on a token by its
 * contract, on the Home's network. At `nonce`: a replacement's, its network alone, `chain`, the form
 * at that nonce; `home`: the network the account's Home acts on, where it is another, where its way
 * back leads and its rows' forms name after them. */
function SendList(props: { chain: number; safe: Address; nonce?: number; home?: number }) {
  const app = useApp()
  const homeChain = props.home ?? props.chain
  const [rows, setRows] = useState<ListRow[] | null>(null)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  const [error, setError] = useState<string | null>(null)
  const [contract, setContract] = useState('')
  const [contractError, setContractError] = useState<string | null>(null)
  useEffect(() => {
    let live = true
    // the prices Home read, kept for minutes: none on a test network
    quotesFor(app.env.db, props.chain).then(
      (q) => live && setQuotes(q),
      () => {},
    )
    ;(async () => {
      const owner = app.adminDevice ? getAddress(app.adminDevice.owner) : null
      const listed = (await joinedSafes(app.env.db).catch(() => [])).filter((e) => e.safe.toLowerCase() === props.safe.toLowerCase()).map((e) => e.chain)
      const on = props.nonce !== undefined ? [props.chain] : await networksOf(app.env.db, props.safe, owner, [props.chain, ...listed])
      const nets = [props.chain, ...on.filter((c) => c !== props.chain)]
      // one read a network, as Home's (safe-home.tsx): the Home's network's failure is the list's
      const read = await Promise.all(
        nets.map(async (chain) => {
          try {
            const ctx = await readCtx(app.env.db, chain)
            const o = await chainOffer(app.env.db, chain).catch(() => null)
            return listRows(chain, props.chain, await sortedHoldings(app.env.db, ctx, props.safe, [], o?.usdc ?? null), o?.usdc ?? null)
          } catch (e) {
            if (chain === props.chain) throw e
            return []
          }
        }),
      )
      if (live) setRows(read.flat())
    })().catch((e) => {
      if (!live) return
      setError(short(e))
      setRows([{ chain: props.chain, token: null, symbol: 'ETH', decimals: 18, balance: null }])
    })
    return () => {
      live = false
    }
  }, [])

  /** The form on the token whose contract is typed under "Another token". */
  function other(e: Event) {
    e.preventDefault()
    try {
      go(sendPick(props.chain, props.safe, parseAddress(contract), props.nonce, homeChain))
    } catch (err) {
      setContractError(short(err))
    }
  }

  return (
    <Screen title={props.nonce !== undefined ? TEXTS.replaceTitle(props.nonce) : TEXTS.title} back={`/safe/${homeChain}/${props.safe}`} testid="send-list">
      {rows === null ? (
        <p class="t-muted">{TEXTS.reading}</p>
      ) : (
        <SendRows rows={rows} quotes={quotes} home={homeChain} safe={props.safe} nonce={props.nonce} />
      )}
      <ErrorLine error={error} />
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
    </Screen>
  )
}

/** The share slider (design/components.css, 50) in `look`: 0 to 100 % of the balance, its stops 25,
 * 50 and 75 % and Max (lib/send-amount.ts, STOPS: a drag within SNAP of one takes it), drawn under a
 * native range input, unseen, that takes the pointer and the keys. A to C draw the share boldly; D
 * to F (Max, 15 Dec: "way more subtle") in hairlines: D a hairline with a thin slanted needle, E four
 * hairline quarters, F a hairline under the stops' words. G (Max, 15 Dec: "an option without the
 * percentage selections") is D's hairline and needle with no stops' words, on the left half of
 * its row (SendForm). */
export function ShareSlider(props: { look: SliderLook; share: number; onShare: (s: number) => void; disabled?: boolean; describedBy?: string }) {
  const s = Math.min(100, Math.max(0, props.share))
  // whole, rounded down: an amount just under all of it isn't Max
  const whole = Math.floor(s)
  const on = (from: number) => (s >= from - 1e-9 ? '' : undefined)
  return (
    <div class={`share-slider share-slider--${props.look}`} style={`--share: ${s}%`} data-testid="share-slider" data-look={props.look} data-share={whole}>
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
        {props.look === 'track' && (
          <>
            <span class="share-slider__fill" />
            {STOPS.slice(0, -1).map((x) => (
              <span key={x} class="share-slider__tick" style={`--at: ${x}%`} data-on={on(x)} />
            ))}
            <span class="share-slider__thumb" />
          </>
        )}
        {props.look === 'bands' &&
          [...Array(8).keys()].map((i) => <span key={i} class="share-slider__band" data-on={on((i + 1) * 12.5)} />)}
        {props.look === 'chars' &&
          [...Array(20).keys()].map((i) => (
            <span key={i} class="share-slider__char" data-on={on((i + 1) * 5)}>
              {on((i + 1) * 5) === undefined ? '·' : '#'}
            </span>
          ))}
        {(props.look === 'hairline' || props.look === 'underline' || props.look === 'half') && <span class="share-slider__fill" />}
        {(props.look === 'hairline' || props.look === 'half') && <span class="share-slider__thumb" />}
        {props.look === 'segments' && [0, 25, 50, 75].map((x) => <span key={x} class="share-slider__segment" style={`--from: ${x}%`} />)}
      </span>
      {props.look !== 'half' && (
        <span class="share-slider__stops" aria-hidden="true">
          {STOPS.map((x) => (
            <span key={x} class="share-slider__stop" style={`--at: ${x}%`} data-on={whole === x ? '' : undefined}>
              {TEXTS.stop(x)}
            </span>
          ))}
        </span>
      )}
    </div>
  )
}

/** The balance under the share slider (design/components.css, 50), "Balance: 320 USDC" (`label`), as
 * a button that sets the amount to Max (`onMax`), as the slider's last stop does. Its words keep
 * `id`, so the amount field and the slider are described by them; its name says what it does.
 * `exact`: the balance in full where `label` shortens it (on the slider's lines, "Balance: 1.234K
 * USDC"), in its title, its name and the words with `id`, so a screen reader hears every digit. */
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

/** One of slider G's lines (lib/send-looks.ts, LINE_LOOKS; design/components.css, 50; Max, 15 Dec,
 * Q119, Q120 and Q129). G1 to G3: the slider shorter and at the line's start, the amount in the
 * other unit (`other`) right after it, close to the amount it converts, and the switch
 * (`unitSwitch`) at the line's end; the balance (`balance`) over the line (G1, 'half-over'), under
 * it (G2, 'half-under'), or on it after the switch (G3, 'half-line'). G4 ('half-max'), from G3: the
 * slider taking the room left, the amount in the other unit after it, then, 16 px on, the balance
 * as "Max: 0.42" and the switch at the line's very end. B ('track-line'): a line of the
 * switch first, the amount in the other unit after it and the balance at its end, over A's track,
 * a bit shorter (`slider`). G5 ('half-max-tight') is G4 and B close ('track-line-tight') is B,
 * each drawn close under the amount's rule (.send-line--tight; Q133). Where the token has a price,
 * the amount in the other unit and the switch always stand, so nothing moves as an amount comes
 * and goes. */
export function ShareLine(props: { look: SliderLook; slider: ComponentChildren; other: ComponentChildren; unitSwitch: ComponentChildren; balance: ComponentChildren }) {
  const { slider, other, unitSwitch, balance } = props
  const look = lineOf(props.look)
  return (
    <div class={`send-line send-line--${look}${isTight(props.look) ? ' send-line--tight' : ''}`} data-testid="send-line" data-look={props.look}>
      {look === 'half-over' && balance}
      {look === 'track-line' ? (
        <div class="send-line__row">
          {unitSwitch}
          {other}
          {balance}
        </div>
      ) : (
        <div class="send-line__row">
          {slider}
          {other}
          {look === 'half-max' && balance}
          {unitSwitch}
          {look === 'half-line' && balance}
        </div>
      )}
      {look === 'half-under' && balance}
      {look === 'track-line' && slider}
    </div>
  )
}

/** The amount in the other unit on slider G's line `look` (ShareLine), `text`: on G4's
 * ('half-max', and G5's) in a box as wide as `room` too (.send-line__steady), the room's words
 * unseen and unread (.send-line__room), so the slider, which takes the room left, keeps its length
 * as the amount changes under a drag. */
export function LineOther(props: { look: SliderLook; text: string; room: string | null }) {
  if (lineOf(props.look) !== 'half-max')
    return (
      <span class="send-share__other-amount" data-testid="amount-other">
        {props.text}
      </span>
    )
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

/** The room G4's line keeps for the amount in the other unit (LineOther): the widest the slider
 * sets, the balance's value at Max at `price` ("≈ $1,350.04"), or in dollars (`dollars`) the
 * longest amount a share sets below Max and its unit ("0.1554 ETH"; lib/send-amount.ts,
 * widestUnits). */
export function lineRoom(balance: bigint, decimals: number, unit: string, price: number, dollars: boolean): string {
  return dollars ? `${widestUnits(balance, decimals)} ${unit}` : `≈ $${usdText(Number(usdFor(exactUnits(balance, decimals), decimals, price)))}`
}

/** The balance's words on slider G's line `look` (ShareLine), in short (lib/send-amount.ts,
 * balanceUnits, balanceUsd): on G3's its figure and unit alone, "0.42 ETH", so the line keeps to
 * 288 px; on G4's (and G5's) "Max: " and its figure alone, "Max: 0.42", the unit standing in the
 * field over it; on the others "Balance: 0.42 ETH". While the field shows dollars, `usd`, the
 * balance's value: "$1.35K" for the figure. `exact`: "Balance: " and every digit, for its title
 * and a screen reader. */
export function lineBalanceWords(line: SliderLook, balance: bigint, decimals: number, unit: string, usd: number | null): { label: string; exact: string } {
  const look = lineOf(line)
  const digits = usd !== null ? `$${balanceUsd(usd)}` : balanceUnits(balance, decimals)
  const short = usd !== null ? digits : `${digits} ${unit}`
  const exact = `${TEXTS.balance}${usd !== null ? `$${usdText(usd)}` : `${exactUnits(balance, decimals)} ${unit}`}`
  return { label: look === 'half-line' ? short : look === 'half-max' ? `${TEXTS.max}${digits}` : `${TEXTS.balance}${short}`, exact }
}

/** The network Send's form acts on, named with its logo (#195; design/components.css, 50): a line
 * between the amount and "To", "On" and the network, so the form reads as the review does. */
export function SendNetwork(props: { chain: number }) {
  return (
    <p class="send-network" data-testid="send-network" data-chain={props.chain}>
      {TEXTS.on}
      <NetworkMark chain={props.chain} />
      <strong>{shownName(props.chain)}</strong>
    </p>
  )
}

/** The network in the review's sentence (design/components.css, 49): after the recipient, "on",
 * the network's logo and its name, so the band reads "Send 250 USDC to 0x… on Arbitrum One". */
export function ReviewNetwork(props: { chain: number }) {
  return (
    <p class="tx-summary__network" data-testid="review-network" data-chain={props.chain}>
      {TEXTS.onReview}
      <NetworkMark chain={props.chain} />
      <strong>{shownName(props.chain)}</strong>
    </p>
  )
}

/** Send's form on one token (`token`, null for ETH) on `chain`, the token's network, which it acts
 * on and names, and its review: the amount (in dollars too, where the token has a price), the share
 * slider and the balance under it, the network, "To" with the address book beside it, then Review
 * in the foot. `fill`: the transfer it replaces, filled in (#70); `back`: where the screen's back
 * control leads; `home`: the account's Home, where the way back after a transfer leads, on the
 * network it acts on (`homeChain`), which the transaction's screen after it names too (txPage). */
function SendForm(props: { chain: number; safe: Address; nonce?: number; token: Address | null; fill: Fill | null; back: string; home: string; homeChain: number }) {
  const app = useApp()
  const admin = app.adminDevice!
  // a quote at a nonce the member chose (lib/replace.ts) carries this browser's keys left there
  const [quoted, setQuoted] = useState<(Quoted & Partial<QuotedAt>) | null>(null)
  const [chosen, setChosen] = useState<number | null>(props.nonce ?? null)
  // the token the form sends; "Send that token instead" switches it
  const [token, setToken] = useState<Address | null>(props.token)
  const [offer, setOffer] = useState<ChainOffer | null>(null)
  // its symbol and decimals: at once for ETH and a token the chain prices, else as read
  const [label, setLabel] = useState<{ symbol: string; decimals: number } | null>(() => knownLabel(props.chain, props.token))
  // what the Safe holds of it, null while it is read
  const [balance, setBalance] = useState<bigint | null>(null)
  const [quotes, setQuotes] = useState<Quotes | null>(null)
  const [looks, setLooks] = useState<SendLooks>(FIRST_LOOKS)
  // where the estimate of its balance changes stands: the button says when there is none
  const [estimated, setEstimated] = useState<EstimateState>('running')
  const [to, setTo] = useState(props.fill?.to ?? '')
  // a name typed into "To" and its lookup, where Send takes names (lib/ens.ts)
  const names = namesOn(props.chain)
  const nameChain = nameChainOf(props.chain)
  const [named, setNamed] = useState<NamedTo | null>(null)
  // the name over the address on the review, as it stood when Review was pressed
  const [reviewName, setReviewName] = useState<NameShown | null>(null)
  // the name the person's own records give the address "To" holds (ToRecipient)
  const [recordName, setRecordName] = useState<{ address: Address; kind: 'own' | 'book'; name: string } | null>(null)
  // the amount in the token's units, as typed or as the slider set it
  const [amount, setAmount] = useState(props.fill?.amount ?? '')
  // the amount in dollars, while the field shows dollars (`inUsd`)
  const [usd, setUsd] = useState('')
  const [inUsd, setInUsd] = useState(false)
  // Max on the slider, unchanged since: the review sends all of it (lib/send-max.ts)
  const [max, setMax] = useState(false)
  const [book, setBook] = useState(false)
  // the address book's button, which takes focus back when the book closes
  const bookButton = useRef<HTMLButtonElement>(null)
  const [review, setReview] = useState<SendReview | null>(null)
  // the review's amount is the one at Max less the relayer's fee
  const [less, setLess] = useState(false)
  const [reviewing, setReviewing] = useState(false)
  // what the recipient checks found (lib/recipients.ts)
  const [checks, setChecks] = useState<RecipientCheck | null>(null)
  const [checksAway, setChecksAway] = useState<string | null>(null)
  // the recipient's and the token's listings on warning lists (lib/warning-lists.ts)
  const [listed, setListed] = useState<Hit[]>([])
  const [fails, setFails] = useState<string | null>(null)
  // ETH refused by a token's contract: the token, for the button that sends it instead
  const [instead, setInstead] = useState<TokenAt | null>(null)
  // the nonce of each pending transaction an owner signed that pays the same recipient (#70)
  const [pendingTo, setPendingTo] = useState<number[]>([])
  // why the call fails, as the screen says it: never the node's words (lib/chain-errors.ts)
  const failsWhy = useMemo(() => (fails ? chainErrorReason(fails) : null), [fails])
  const [done, setDone] = useState<{ text: string; hash: string } | null>(null)
  // the Safe as this browser sees it, whether this screen created it, and a 1-of-1 Safe's
  // transaction sent through the relayer
  const [av, setAv] = useState<AdminSafeView | null>(null)
  const [created, setCreated] = useState(false)
  const [sent, setSent] = useState<Sent | null>(null)
  const act = useAction()
  const amountId = useId()
  const balanceId = useId()
  const toId = useId()
  const bookId = useId()
  const solo = av?.state.threshold === 1
  const wallet = isSoloSafe(props.safe, getAddress(admin.owner))
  /** the transfer goes to the member's own Winterlock Wallet: its picture takes the badge, as its
   * signer signs with hash-based keys (design/components.css, 40) */
  const toWallet = !!review && isSoloSafe(review.to, getAddress(admin.owner))

  useEffect(() => {
    // the relayer's terms: none where they can't be read, as on Home
    chainOffer(app.env.db, props.chain).then(setOffer, () => setOffer(null))
    sendLooks(app.env.db).then(setLooks, () => {})
    // the prices Home read, kept for minutes: none on a test network
    quotesFor(app.env.db, props.chain).then(setQuotes, () => setQuotes(null))
  }, [])

  // what the Safe holds of the token, and its label where the app doesn't know it, in one read
  // (screens/token.tsx, readToken), again where the token changes
  useEffect(() => {
    let live = true
    const known = knownLabel(props.chain, token)
    setBalance(null)
    setLabel(known)
    ;(async () => {
      const got = await readToken(app.env.db, await readCtx(app.env.db, props.chain), props.safe, token, known)
      if (!live) return
      setBalance(got.balance)
      if (got.label.decimals !== undefined) setLabel({ symbol: got.label.symbol ?? 'tokens', decimals: got.label.decimals })
    })().catch(() => {
      // no balance line; Review reads the label again
    })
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
      ensAddress(app.env.db, typed, props.chain).then(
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
  const elsewhere = useContractElsewhere(props.chain, toAddress && !isSoloSafe(toAddress, getAddress(admin.owner)) ? toAddress : null)
  const reviewElsewhere = review && review.to === toAddress ? elsewhere : []

  // the amount's unit, beside the figure: ETH, or the token's symbol once it is read
  const unit = token === null ? 'ETH' : label ? tokenUnit(label.symbol) : ''
  const decimals = label?.decimals
  // the price of one, where the chain prices the token: the field switches to dollars
  const price = quotes && coinOf(props.chain, token) ? usdOf(props.chain, oneOf(token), quotes) : null
  const dollars = inUsd && price !== null
  const share = max ? 100 : balance !== null && decimals !== undefined ? shareOf(amount, balance, decimals) : 0
  // the amount in the other unit, small under the field
  const other = (() => {
    if (price === null || decimals === undefined || !amount) return null
    if (dollars) return `${amount} ${unit}`
    const v = usdFor(amount, decimals, price)
    return v === null ? null : `≈ $${usdText(Number(v))}`
  })()
  // the balance's value in dollars, while the field shows dollars
  const heldUsd = balance !== null && decimals !== undefined && label && dollars ? (usdOf(props.chain, { token, symbol: label.symbol, decimals, balance }, quotes!) ?? 0) : null
  const held = balance !== null && decimals !== undefined && label ? (heldUsd !== null ? `$${usdText(heldUsd)}` : `${rowUnits(balance, decimals)} ${unit}`) : null
  const figure = dollars ? usd : amount
  // G, the slider on the left half with the other unit and the switch on the right (send-looks.ts)
  const half = looks.sliders.includes('half')
  // G's lines and B, each with its own amount in the other unit, switch and balance (ShareLine)
  const lines = looks.sliders.some(isLine)
  const unitSwitch = () =>
    price !== null && (
      <button type="button" class="menu-button unit-switch" aria-pressed={dollars} aria-label={TEXTS.inUsd} title={TEXTS.inUsd} data-testid="unit-switch" disabled={reviewing} onClick={switchUnits}>
        <svg class="menu-button__icon" aria-hidden="true" focusable="false">
          <use href={icon('amount-units')} />
        </svg>
      </button>
    )
  // on a line, the amount in the other unit always stands where the token has a price: "≈ $0.00",
  // or "0 ETH", while none is typed
  const lineOther = (l: SliderLook) =>
    price !== null && <LineOther look={l} text={other ?? (dollars ? `0 ${unit}` : `≈ $${usdText(0)}`)} room={balance !== null && decimals !== undefined ? lineRoom(balance, decimals, unit, price, dollars) : null} />
  /** The balance on line `l`, the `i`-th compared (lineBalanceWords). */
  const lineBalance = (l: SliderLook, i: number) => {
    if (!held || balance === null || decimals === undefined) return null
    const words = lineBalanceWords(l, balance, decimals, unit, heldUsd)
    return (
      <p class="send-share__balance" data-testid="send-balance" data-value={balance.toString()}>
        <BalanceMax label={words.label} exact={words.exact} id={i === 0 ? balanceId : `${balanceId}-${i}`} disabled={reviewing || balance === 0n} onMax={() => slide(MAX)} />
      </p>
    )
  }
  // the address book's box and layer, opened by the button beside "To" and upward from its row
  const upBook = looks.book === 'box' || looks.book === 'layer'

  /** The amount typed in the field: in the token's units, or in dollars. */
  function typed(text: string) {
    setMax(false)
    if (!dollars) return setAmount(text)
    setUsd(text)
    setAmount(decimals !== undefined ? tokensFor(text, price!, decimals) : '')
  }

  /** A share of the balance from the slider, or Max from the balance's line: MAX, 100, is all of it
   * (lib/send-amount.ts, shareFill). */
  function slide(s: number) {
    if (balance === null || decimals === undefined) return
    const f = shareFill(balance, s, decimals, price)
    setAmount(f.amount)
    setMax(f.max)
    if (price !== null) setUsd(f.usd)
  }

  /** The address book closed by its close button, Escape or a tap outside: focus back on its button. */
  function closeBook() {
    setBook(false)
    bookButton.current?.focus()
  }

  /** The field in dollars, or back in the token's units. */
  function switchUnits() {
    if (!dollars && price !== null && decimals !== undefined) setUsd(amount ? (usdFor(amount, decimals, price) ?? '') : '')
    setInUsd(!dollars)
  }

  /** The relayer's quote for `r`, at the nonce chosen, in `currency` where one is asked. */
  const ask = (r: SendReview, currency?: FeeCoin) => (chosen === null ? quoteTransfer(app.env, props.chain, props.safe, r, currency) : quoteTransferAt(app.env, admin, props.chain, props.safe, r, chosen, currency)) as Promise<Quoted & Partial<QuotedAt>>

  /** The quote for `r`; with Max, all of the balance, the relayer's fee out of it where the coin
   * sent pays it (lib/send-max.ts). */
  function quoteReview(r: SendReview) {
    if (!max || balance === null || r.amount !== balance) return ask(r).then((quoted) => ({ transfer: r, quoted, less: false }))
    const coin: FeeCoin | null = !r.token ? 'ETH' : offer?.usdc && r.token.toLowerCase() === offer.usdc.toLowerCase() ? 'USDC' : null
    return quoteAll(r, balance, coin, ask)
  }

  async function next(e: Event) {
    e.preventDefault()
    if (reviewing) return
    setReviewing(true)
    act.setError(null)
    setInstead(null)
    setLess(false)
    try {
      const recipient = recipientOf(to, names ? named : undefined)
      const shownName = toName ?? null
      const ctx = await ctxFor(app.env.db, props.chain)
      const details = token && !label ? await tokenInfo(ctx, token, { db: app.env.db }).catch(() => null) : label
      let r = reviewTransfer(recipient, amount, token, details)
      refuseTokenToItself(r.to, r.token)
      const checking = checkRecipient(app.env, ctx, { chain: props.chain, safe: props.safe, owner: getAddress(admin.owner), to: r.to, token: r.token, tokens: offer?.usdc ? [offer.usdc] : [] })
      checking.catch(() => {})
      // the Safe's call itself: refused if it pays an owner contract, a warning if it fails now
      const call = transferCall(r)
      await refusePaymentToOwner(app.env, ctx, props.safe, safeTx({ ...call, nonce: 0n }), getAddress(admin.owner))
      const failed = await safeCallFails(ctx, props.safe, call)
      setFails(failed)
      // ETH that a recipient with code doesn't take: refused, with that call's answer
      if (!r.token) await refuseEthNotTaken(ctx, props.safe, r.amount, failed, checking)
      // the relayer's refund, fixed before anyone signs; a Safe still to be created is quoted once
      // the relayer has created it
      const v = await adminSafeView(app.env, admin, props.chain, props.safe)
      setAv(v)
      // pending transactions with an owner's valid signature that pay this recipient too: said
      // next to a first transfer's notice (#70)
      const signedTo = v.toCreate
        ? []
        : await queue(app.env, admin, props.chain, props.safe, v.state.nonce).then(
            (q) => q.items.filter((it) => it.hashOk && it.confirmations > 0 && payees(it.decoding.decoded).some((p) => p.to.toLowerCase() === r.to.toLowerCase())).map((it) => Number(it.tx.nonce)),
            () => [] as number[],
          )
      setPendingTo(signedTo.sort((a, b) => a - b))
      if (v.toCreate) setQuoted(null)
      else {
        const got = await quoteReview(r)
        r = got.transfer
        setQuoted(got.quoted)
        setLess(got.less)
      }
      const checked = await checking.then(
        (c) => ({ c, away: null }),
        (e: unknown) => ({ c: null, away: short(e) }),
      )
      setChecks(checked.c)
      setChecksAway(checked.away)
      setListed(await listHits(app.env.db, { addresses: [r.to, ...(r.token ? [r.token] : [])] }))
      setReviewName(shownName)
      setReview(r)
    } catch (err) {
      act.setError(short(err))
      if (err instanceof TokenRefused) setInstead(err.token)
    } finally {
      setReviewing(false)
    }
  }

  /** The form on the token whose contract refused the ETH, kept as one this wallet dealt with
   * (lib/held-tokens.ts) unless it is the relayer's USDC, its balance read for the form's line
   * (#98); the amount stays, and "To" is emptied for the recipient's address. */
  function sendInstead(t: TokenAt) {
    if (!(offer?.usdc && t.address.toLowerCase() === offer.usdc.toLowerCase())) noteTokens(app.env.db, props.chain, props.safe, [t.address]).catch(() => {})
    setToken(getAddress(t.address))
    setMax(false)
    setInUsd(false)
    setTo('')
    setInstead(null)
    act.setError(null)
  }

  /** The member's own Safe, not deployed yet: the relayer creates it with the setup, then quotes. */
  async function createThenQuote() {
    const q = await act.run(async (step, signal) => {
      await createSolo(app.env, admin, props.chain, props.safe, step, signal)
      step('Asking the relayer for its quote')
      return quoteReview(review!)
    })
    if (q) {
      setCreated(true)
      setAv(await adminSafeView(app.env, admin, props.chain, props.safe))
      setReview(q.transfer)
      setQuoted(q.quoted)
      setLess(q.less)
    }
  }

  async function signAndSend(approval?: ReplacementOverride) {
    const q = quoted!
    const r = await act.run((step, signal) => (q.left !== undefined ? sendAt(app.env, admin, props.chain, props.safe, q as QuotedAt, step, signal, approval) : adminSendTx(app.env, admin, props.chain, props.safe, q.tx, step, signal)))
    if (r) setSent(r)
    if (r) recordRecipient(app.env.db, props.chain, props.safe, review!.to).catch(() => {})
    if (r && review!.token) noteTokens(app.env.db, props.chain, props.safe, [review!.token]).catch(() => {})
  }

  async function handInAgain() {
    const v = await act.run((step, signal) => handInDirect(app.env, sent!.hash, step, signal))
    if (v) setSent({ ...sent!, relay: v, handInError: undefined })
  }

  async function sign(approval?: ReplacementOverride) {
    const q = quoted!
    const r = await act.run((step) => (q.left !== undefined ? proposeAt(app.env, admin, props.chain, props.safe, q as QuotedAt, step, approval) : adminProposeTx(app.env, admin, props.chain, props.safe, q.tx, step)))
    if (r && review!.token) noteTokens(app.env.db, props.chain, props.safe, [review!.token]).catch(() => {})
    if (r) recordRecipient(app.env.db, props.chain, props.safe, review!.to).catch(() => {})
    if (r) setDone({ text: `Proposed at nonce ${r.nonce} and signed with your ${r.slot === 0 ? 'first' : 'second'} one-time key for it. ${r.note ?? 'The other signers confirm it in Safe’s app or this app.'}${r.refund ? ` ${r.refund}` : ''}`, hash: r.hash })
  }

  // signed and handed in, or proposed: what happened leads the screen
  const result = !!sent || !!done
  return (
    <Screen title={chosen !== null ? TEXTS.replaceTitle(chosen) : unit ? TEXTS.titleOf(unit) : TEXTS.title} back={props.back} testid="send" data={{ token: token ?? 'native', sliders: looks.sliders.join(' '), book: looks.book, close: looks.close }}>
      {!review ? (
        <form class="panel" onSubmit={next}>
          {/* the amount first, the token's logo beside its label (D, decided), in the amount field at
              one size (lib/send-amount.ts, AMOUNT_FIELD), its unit beside it; under it the other
              unit, the share slider and the balance, which sets Max, with the switch to dollars; in
              G the other unit and the switch stand on the slider's right; on G's lines and B each
              line holds its own (ShareLine) */}
          <div class="field send-amount">
            <div class="send-amount__label">
              <span class="send-amount__logo" data-testid="send-logo">
                <TokenMark symbol={unit || '?'} logo={tokenLogo(props.chain, token)} />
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
                disabled={reviewing}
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
            {other && !half && !lines && (
              <p class="field__hint" data-testid="amount-other">
                {other}
              </p>
            )}
            <div class={lines ? 'send-share send-share--lines' : 'send-share'}>
              <div class="send-share__sliders">
                {looks.sliders.map((l, i) => {
                  const slider = <ShareSlider look={drawnLook(l)} share={share} onShare={slide} disabled={reviewing || balance === null} describedBy={held ? balanceId : undefined} />
                  return (
                    <div key={l}>
                      {looks.sliders.length > 1 && <p class="send-share__name">{LOOK_NAMES[l]}</p>}
                      {isLine(l) ? (
                        <ShareLine look={l} slider={slider} other={lineOther(l)} unitSwitch={unitSwitch()} balance={lineBalance(l, i)} />
                      ) : l === 'half' ? (
                        <div class="send-share__half">
                          {slider}
                          {(other || price !== null) && (
                            <div class="send-share__other">
                              {other && (
                                <span class="send-share__other-amount" data-testid="amount-other">
                                  {other}
                                </span>
                              )}
                              {unitSwitch()}
                            </div>
                          )}
                        </div>
                      ) : (
                        slider
                      )}
                    </div>
                  )
                })}
              </div>
              {!half && !lines && unitSwitch()}
              {held && !lines && (
                <p class="send-share__balance" data-testid="send-balance" data-value={balance!.toString()}>
                  <BalanceMax label={`${TEXTS.balance}${held}`} id={balanceId} disabled={reviewing || balance === 0n} onMax={() => slide(MAX)} />
                </p>
              )}
            </div>
          </div>
          {/* the network the form acts on, the token row's (#195) */}
          <SendNetwork chain={props.chain} />
          {/* "To", and the address book beside it in one of its looks (lib/send-looks.ts): the box
              and the layer open upward from the field's row; the address it holds under it, with
              the name the person's records give it or the hint to add it to the address book
              (screens/recipients.tsx, ToRecipient) */}
          <div class="field send-to" data-book-root>
            <label class="field__label" for={toId}>
              To
            </label>
            <div class="to-field">
              <input id={toId} class="input" data-testid="to-input" disabled={reviewing} autocomplete="off" spellcheck={false} value={to} onInput={(e) => setTo((e.target as HTMLInputElement).value)} placeholder={names ? NAME_TEXTS.placeholder : '0x…'} />
              {upBook && <BookButton open={book} controls={bookId} disabled={reviewing} cross={looks.close === 'toggle'} buttonRef={bookButton} onToggle={() => setBook(!book)} />}
              {book && upBook && (
                <RecipientBook
                  id={bookId}
                  chain={props.chain}
                  from={props.safe}
                  look={looks.book}
                  close={looks.close}
                  onClose={closeBook}
                  onPick={(a) => {
                    setTo(a)
                    setBook(false)
                  }}
                />
              )}
            </div>
            {looks.book === 'fold' && <BookFold open={book} controls={bookId} disabled={reviewing} onToggle={() => setBook(!book)} />}
            {book && looks.book === 'fold' && (
              <RecipientBook
                id={bookId}
                chain={props.chain}
                from={props.safe}
                look="fold"
                onPick={(a) => {
                  setTo(a)
                  setBook(false)
                }}
              />
            )}
            {looks.book === 'pictures' && !toAddress && !named && <BookPicks chain={props.chain} from={props.safe} disabled={reviewing} onPick={setTo} />}
            {named && <NameState named={named} />}
          </div>
          {toAddress && <ToRecipient address={toAddress} chain={props.chain} from={props.safe} testid="to-address" hash={isSoloSafe(toAddress, getAddress(admin.owner))} disabled={reviewing} ens={toName} elsewhere={elsewhere} onKnown={setRecordName} />}
          <NonceChoice chain={props.chain} safe={props.safe} value={chosen} onChange={setChosen} />
          {props.fill && (
            <p class="t-small t-muted" data-testid="send-prefilled">
              {TEXTS.prefilled}
            </p>
          )}
          <ErrorLine error={act.error} />
          {instead && <TokenInstead token={instead} onSwitch={() => sendInstead(instead)} />}
          {/* the one action, pinned where the review's sign button then stands */}
          <ScreenFoot testid="send-form-foot">
            <button class="btn btn--primary" type="submit" data-testid="review" disabled={reviewing}>
              Review
            </button>
          </ScreenFoot>
        </form>
      ) : (
        <Panel title={result ? undefined : 'Check before you sign'} testid={result ? 'send-result' : 'send-review'}>
          {/* once signed, the result leads: the checks before signing no longer apply */}
          {sent ? (
            <SentResult sent={sent} explorer={chainById(props.chain).explorer} busy={act.busy} onAgain={handInAgain} back={() => go(props.home)} wallet={wallet} />
          ) : done ? (
            <>
              <p class="okline" data-testid="done" data-hash={done.hash}>
                {done.text}
              </p>
              <button class="btn btn--primary" type="button" onClick={() => go(txPage(props.chain, props.safe, done.hash, props.homeChain))}>
                See it
              </button>
              <button type="button" class="btn btn--secondary" onClick={() => go(props.home)}>
                {wallet ? 'Back to your wallet' : 'Back to the Safe'}
              </button>
            </>
          ) : null}
          {result && (
            <p class="t-small t-muted" data-testid="signed-label">
              What you signed:
            </p>
          )}
          <div class={summaryClass(true)} data-testid="review-summary">
            <p class="tx-summary__poster">
              Send <PosterAmount value={review.amount} decimals={review.decimals} unit={review.unit} /> to
            </p>
            {/* the name over the address a typed name gave (nameShown), never in its place, and
                where it came from under the address, from its first character, as on the form;
                the form's warning of a contract on another network under it (#201) */}
            <div class="addr-pic-row">
              <AddrPic address={review.to} size={32} hash={toWallet} />
              {reviewName || reviewElsewhere.length ? (
                <div class="to-recipient__main">
                  {reviewName && (
                    <p class="to-recipient__name" data-testid="review-name" data-kind={reviewName.kind}>
                      {reviewName.name}
                    </p>
                  )}
                  <AddrBlocks value={review.to} />
                  {reviewName && (
                    <p class="t-small t-muted" data-testid="review-name-source" data-from={reviewName.from}>
                      {reviewName.line}
                    </p>
                  )}
                  <ContractElsewhere chain={props.chain} on={reviewElsewhere} testid="review-elsewhere" />
                </div>
              ) : (
                <AddrBlocks value={review.to} />
              )}
              {toWallet && <span class="sr-only">{HASH_WORDS}</span>}
            </div>
            <ReviewNetwork chain={props.chain} />
            {less && (
              <p class="t-small" data-testid="send-max-less">
                {TEXTS.maxLess}
              </p>
            )}
            {review.token && (
              <p class="t-small">Token contract <ShortAddr value={review.token} /></p>
            )}
          </div>
          {/* a listing's warning first, then the recipient checks */}
          {!result && <ListWarning hits={listed} onAllowed={(h) => setListed((l) => l.filter((x) => x !== h))} />}
          {!result && <RecipientNotes check={checks} away={checksAway} what={review.token ? 'tokens' : 'ETH'} ethTaken={!fails} wallet={wallet} listed={listed.length > 0} pending={pendingTo} name={reviewName?.ens} />}
          {quoted && (
            <p data-testid="relayer-cost" data-nonce={String(quoted.tx.nonce)} data-debt={!quoted.debt ? 'none' : wallet && created ? 'create' : 'setup'}>
              <Term tip={`${wallet ? 'It' : 'The Safe'} pays the relayer at most ${quoted.most} for sending it${quoted.debt ? `, ${wallet && created ? TEXTS.createIncluded : TEXTS.setupIncluded(wallet)}` : ''}.`}>Fee</Term>: at most{' '}
              <strong {...quoted.mostAttrs}>{quoted.most}</strong>
              {quoted.debt ? (wallet && created ? ', with your wallet’s creation' : ', with the first set-up') : ''}
              {quoted.quote.currency === 'ETH' && <FeeUsd chain={props.chain} wei={mostPaid(quoted.tx)} />}
            </p>
          )}
          {/* the nonce and the setup's gas under Details, as on the other quotes (#79, #93) */}
          {quoted && (
            <TxDetails nonce={quoted.tx.nonce} amount={{ value: review.amount, decimals: review.decimals, unit: review.unit }}>
              {quoted.debt && (
                <>
                  <dt>{TEXTS.setupGas(wallet && created)}</dt>
                  <dd data-testid="tx-setup-gas">{quoted.debt}</dd>
                </>
              )}
            </TxDetails>
          )}
          {!result && quoted && <BalanceChanges chain={props.chain} safe={props.safe} tx={quoted.tx} relayer wallet={wallet} onState={setEstimated} />}
          {!result && av?.toCreate && !quoted && (
            <p data-testid="create-first">
              <Term tip={`${TEXTS.notYet(chainById(props.chain).name)}${offer?.freeSetups ? '' : ', which pays that back'}, and you sign.`}>Your wallet isn’t on {chainById(props.chain).name} yet</Term>: the relayer creates it first.
            </p>
          )}
          {!result && fails && (
            <p class="error" data-testid="call-fails" data-reason={failsWhy ?? ''}>
              Sent now, {wallet ? 'your wallet’s' : 'the Safe’s'} call would fail ({failsWhy ? CHAIN_TEXTS[failsWhy] : ''}).{' '}
              <Term tip="Signed as it is, the transaction can’t execute until that changes, and it uses one of the nonce’s two one-time keys.">Signed anyway?</Term>
            </p>
          )}
          {/* what decides, next to the button: the transactions it competes with, and the keys left */}
          {!result && !!quoted?.pending && (
            <p class="t-small" data-testid="review-competes" data-pending={quoted.pending}>
              <Term tip={TEXTS.competes(quoted.pending, Number(quoted.tx.nonce))}>Competes at nonce {Number(quoted.tx.nonce)}</Term>
            </p>
          )}
          {!result && quoted?.left !== undefined && <KeysNotice nonce={Number(quoted.tx.nonce)} left={quoted.left} />}
          {/* with the offline phone: how it is signed, before the pinned button */}
          {!result && admin.txDevice === 'phone' && (
            <p class="t-muted t-small" data-testid="review-how">
              {av?.phonePrepared && !quoted
                ? 'Your phone approved the payment keys. After you review the fee, use the phone to sign this transfer.'
                : 'Scan the request with the offline phone. This browser verifies the phone’s signature before submitting the transaction.'}
            </p>
          )}
          <ErrorLine error={act.error} />
          {result ? null : act.busy ? (
            <ScreenFoot testid="send-foot">
              <Progress step={act.step} started={act.started} />
            </ScreenFoot>
          ) : av?.toCreate && !quoted ? (
            <ScreenFoot testid="send-foot">
              <button class="btn btn--primary" type="button" data-testid="create-safe" onClick={createThenQuote}>
                Create it, then quote
              </button>
              <button type="button" class="btn btn--secondary" onClick={() => setReview(null)}>
                Change
              </button>
            </ScreenFoot>
          ) : (
            <ScreenFoot testid="send-foot">
              <LastKeyGate chain={props.chain} safe={props.safe} nonce={quoted ? Number(quoted.tx.nonce) : null} hash={quoted?.quote.safeTxHash} backup={quoted?.backup} noted={quoted?.left !== undefined} label={`${solo ? 'Hold to sign and send' : 'Hold to sign and propose'}${needsHold(checks, listed.length > 0) ? ' anyway' : ''}`} onDone={() => (solo ? signAndSend : sign)(quoted?.backup ? { ...quoted.backup, hash: quoted.quote.safeTxHash } : undefined)}>
              <HoldGate need={needsHold(checks, listed.length > 0)} label={solo ? 'Hold to sign and send anyway' : 'Hold to sign and propose anyway'} onDone={solo ? signAndSend : sign} testid="hold-send">
                {solo ? (
                  <button class="btn btn--primary" type="button" data-testid="sign-send" data-estimate={withoutEstimate(estimated) ? 'none' : undefined} onClick={() => signAndSend()}>
                    {signLabel('Sign and send', estimated)}
                  </button>
                ) : (
                  <button class="btn btn--primary" type="button" data-testid="sign-propose" data-estimate={withoutEstimate(estimated) ? 'none' : undefined} onClick={() => sign()}>
                    {signLabel('Sign and propose', estimated)}
                  </button>
                )}
              </HoldGate>
              </LastKeyGate>
              <button type="button" class="btn btn--secondary" onClick={() => setReview(null)}>
                Change
              </button>
            </ScreenFoot>
          )}
        </Panel>
      )}
    </Screen>
  )
}


/** A 1-of-1 Safe's transaction, signed here and handed to the relayer: where it stands. `wallet`:
 * the member's own Safe, which the way back calls "your wallet". */
export function SentResult(props: { sent: Sent; explorer: string; busy: boolean; onAgain: () => void; back: () => void; wallet?: boolean }) {
  const { relay, handInError, hash, nonce } = props.sent
  const problem = handInError ? `The relayer didn’t take it: ${handInError}` : relay?.status === 'refused' ? `The relayer refused it: ${relay.reason ?? 'no reason given'}.` : null
  if (problem)
    return (
      <>
        <p class="error" data-testid="hand-in-problem">
          {problem} It is signed with your one-time key for nonce {nonce}, and this browser keeps it: hand it in again, it isn’t signed again.
        </p>
        <div class="actions row">
          <button class="btn btn--primary" type="button" data-testid="hand-in-again" disabled={props.busy} onClick={props.onAgain}>
            Hand it in again
          </button>
          <button type="button" class="btn btn--secondary" onClick={props.back}>
            {props.wallet ? 'Back to your wallet' : 'Back to the Safe'}
          </button>
        </div>
      </>
    )
  const text = relayedLine(relay, props.wallet)
  return (
    <>
      <p class="okline" data-testid="done" data-hash={hash} data-tx={relay?.txHash ?? ''}>
        {text} {relay?.txHash && <Explorer base={props.explorer} tx={relay.txHash} />}
      </p>
      <button class="btn btn--primary" type="button" onClick={props.back}>
        {props.wallet ? 'Back to your wallet' : 'Back to the Safe'}
      </button>
    </>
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

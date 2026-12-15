// New transfer: the form, the recipient checks, the review and the signature. SentResult, where a
// 1-of-1 Safe's transaction stands once handed to the relayer, is used by other screens too.

import { useEffect, useId, useMemo, useRef, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { short } from '../lib/chain'
import { useApp } from '../app'
import { type AdminSafeView, type Quoted, type Sent, createSolo, adminProposeTx, adminSafeView, adminSendTx, handInDirect, mostPaid, quoteTransfer, transferCall } from '../lib/admin-flows'
import { type ChainOffer, type RelayedView, chainOffer } from '../lib/relayer'
import { ctxFor, safeCallFails } from '../lib/chain'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import type { Hex } from '../lib/db'
import { type Transfer, parseAddress, refusePaymentToOwner, tokenInfo } from '../lib/flows'
import { parseUnits, safeTx } from '../lib/safe'
import { AddrBlocks, AddrPic, HASH_WORDS, ShortAddr, ErrorLine, Explorer, Panel, Progress, Screen, ScreenFoot, Term, go, posterFigureClass, summaryClass, useAction } from '../ui'
import { BalanceChanges, signLabel } from './balance-changes'
import { type EstimateState, type TokenInfo, withoutEstimate } from '../lib/balance-changes'
import { type Held, knownHoldings, noteTokens, sortedHoldings } from '../lib/held-tokens'
import { FeeUsd, Holdings, PosterAmount, TxDetails } from './safe-shared'
import { KeysNotice, NonceChoice } from './replace-cancel'
import { type QuotedAt, proposeAt, quoteTransferAt, sendAt } from '../lib/replace'
import { AddressBookOptions, HoldGate, RecipientAddress, RecipientNotes, TokenInstead } from './recipients'
import { type RecipientCheck, checkRecipient, needsHold, recordRecipient, refuseTokenToItself } from '../lib/recipients'
import { TEXTS as CHAIN_TEXTS, chainErrorReason } from '../lib/chain-errors'
import { type TokenAt, TokenRefused, refuseEthNotTaken } from '../lib/recipient-wallets'
import { ListWarning } from './warning-lists'
import type { ReplacementOverride } from '../lib/reserve'
import { LastKeyGate } from './last-key'
import { type Hit, listHits } from '../lib/warning-lists'
import { defaultAsset } from '../lib/wallet-view'
import { listingHash, payees, queue, safeTxHash } from '../lib/flows'
import { queuesFor, transaction } from '../lib/queues'
import { decode, exactUnits, fromService } from '../lib/safe'

/** The asset select's value for a token the Safe is known to hold: this, then its address. */
const HELD = 'held:'

/** The sentences #70 and #76 added or changed here, in one place (wl-market reads them). `wallet`:
 * the member's own Safe, "your wallet". */
const TEXTS = {
  /** data-testid="send-holds", before the amounts (ETH, USDC, then data-testid="held-token") */
  holds: (wallet: boolean) => (wallet ? 'Your wallet holds ' : 'The Safe holds '),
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
  /** data-testid="send-prefilled": the form filled in from the transaction it replaces */
  prefilled: 'Filled in from the transaction it replaces: change what you need.',
  /** data-testid="review-competes": before signing a transfer at an open nonce */
  competes: (pending: number, nonce: number) =>
    `It competes with ${pending === 1 ? 'the transaction' : `the ${pending} transactions`} pending at nonce ${nonce}: whichever is executed first uses the nonce up, and the ${pending === 1 ? 'other' : 'others'} can’t execute any more.`,
}

// Use the very same decimals to interpret the input and to show what will be signed (#137).
// The review and the receipt never consult the form's changing token label.
type SendReview = Transfer & { decimals: number; unit: string }

type TokenHint = { chain: number; text: string; info: TokenInfo }

// Ignore a previous selection immediately, even before the next effect runs.
export function hintFor(label: TokenHint | null, chain: number, text: string) {
  return label?.chain === chain && label.text === text ? label.info : null
}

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

/** A new transfer; at `nonce`, an open one, it replaces what is pending there, and `replaces`, the
 * SafeTx hash of a transfer there, fills the form in (#70). `token`: the asset a token's page
 * chose (screens/token.tsx), null for ETH: the form starts on it. */
export function Send(props: { chain: number; safe: Address; nonce?: number; replaces?: Hex; token?: Address | null }) {
  const app = useApp()
  const admin = app.adminDevice!
  // a quote at a nonce the member chose (lib/replace.ts) carries this browser's keys left there
  const [quoted, setQuoted] = useState<(Quoted & Partial<QuotedAt>) | null>(null)
  const [chosen, setChosen] = useState<number | null>(props.nonce ?? null)
  const [asset, setAsset] = useState<'eth' | 'usdc' | 'token'>(props.token ? 'token' : 'eth')
  // the member's own choice of asset, which the default (lib/wallet-view.ts) doesn't overwrite; a
  // token's page chose one already
  const chosenAsset = useRef(props.token !== undefined)
  const [token, setToken] = useState<string>(props.token ?? '')
  const [offer, setOffer] = useState<ChainOffer | null>(null)
  const [usdcBalance, setUsdcBalance] = useState<bigint | null>(null)
  // the other tokens the Safe is known to hold (lib/held-tokens.ts)
  const [held, setHeld] = useState<Held[]>([])
  // where the estimate of its balance changes stands: the button says when there is none
  const [estimated, setEstimated] = useState<EstimateState>('running')
  // the token to send: the relayer's USDC on this chain, or one the member names
  const tokenText = asset === 'usdc' ? (offer?.usdc ?? '') : asset === 'token' ? token : ''
  const [label, setLabel] = useState<TokenHint | null>(null)
  const info = hintFor(label, props.chain, tokenText)
  const [to, setTo] = useState('')
  const [amount, setAmount] = useState('')
  const [review, setReview] = useState<SendReview | null>(null)
  const [reviewing, setReviewing] = useState(false)
  // what the recipient checks found (lib/recipients.ts)
  const [checks, setChecks] = useState<RecipientCheck | null>(null)
  const [checksAway, setChecksAway] = useState<string | null>(null)
  // the recipient's and the token's listings on warning lists (lib/warning-lists.ts)
  const [listed, setListed] = useState<Hit[]>([])
  const [fails, setFails] = useState<string | null>(null)
  // ETH refused by a token's contract: the token, for the button that sends it instead
  const [instead, setInstead] = useState<TokenAt | null>(null)
  // why the call fails, as the screen says it: never the node's words (lib/chain-errors.ts)
  const failsWhy = useMemo(() => (fails ? chainErrorReason(fails) : null), [fails])
  const [balance, setBalance] = useState<bigint | null>(null)
  const [done, setDone] = useState<{ text: string; hash: string } | null>(null)
  // the Safe as this browser sees it, whether this screen created it, and a 1-of-1 Safe's
  // transaction sent through the relayer
  const [av, setAv] = useState<AdminSafeView | null>(null)
  const [created, setCreated] = useState(false)
  const [sent, setSent] = useState<Sent | null>(null)
  // the form filled in from the transaction it replaces (#70)
  const [prefilled, setPrefilled] = useState(false)
  // the nonce of each pending transaction an owner signed that pays the same recipient (#70)
  const [pendingTo, setPendingTo] = useState<number[]>([])
  const act = useAction()
  // the amount field and what the Safe holds under it, which describes it
  const amountId = useId()
  const holdsId = useId()
  const solo = av?.state.threshold === 1
  const wallet = isSoloSafe(props.safe, getAddress(admin.owner))
  /** the transfer goes to the member's own Winterlock Wallet: its picture takes the badge, as its
   * signer signs with hash-based keys (design/components.css, 40) */
  const toWallet = !!review && isSoloSafe(review.to, getAddress(admin.owner))

  useEffect(() => {
    ;(async () => {
      let eth: bigint | null = null
      let usdc: bigint | null = null
      try {
        const ctx = await ctxFor(app.env.db, props.chain)
        // the relayer's terms: none where they can't be read, as on Home
        const o = await chainOffer(app.env.db, props.chain).catch(() => null)
        setOffer(o)
        // the relayer's USDC, chosen on its page, is the form's own USDC
        if (props.token && o?.usdc && props.token.toLowerCase() === o.usdc.toLowerCase()) setAsset('usdc')
        // the ETH, the relayer's USDC and Home's list of tokens, as Home reads them
        // (lib/held-tokens.ts, sortedHoldings): the ETH, the USDC and the tokens the app knows in
        // one call, each other token in a call of its own
        const h = await sortedHoldings(app.env.db, ctx, props.safe, [], o?.usdc ?? null)
        eth = h.eth ?? null
        usdc = h.usdc ?? null
        setBalance(eth)
        setUsdcBalance(usdc)
        setHeld(h.main)
      } catch {
        /* not shown */
      }
      // the form starts on an asset the Safe holds, unless the member chose one meanwhile
      if (!chosenAsset.current) setAsset(defaultAsset(eth, usdc))
    })()
  }, [])

  // a replacement: the form starts from the transfer it replaces, if that is one of ETH or of a
  // token and its fields hash to its hash; what the member typed or chose meanwhile stays
  useEffect(() => {
    if (!props.replaces) return
    const hash = props.replaces
    ;(async () => {
      try {
        const got = (await transaction(await queuesFor(app.env.db, props.chain), hash, listingHash(app.env.core, props.chain, props.safe))).value
        if (got.dataDropped) return
        const t = fromService(got)
        if ((await safeTxHash(app.env.core, props.chain, props.safe, t)).toLowerCase() !== hash.toLowerCase()) return
        const d = decode(t, props.safe).decoded
        // the exact amount, not one rounded for reading (#76)
        let fill: { asset: 'eth' | 'usdc' | 'token'; token?: Address; to: Address; amount: string }
        if (d.kind === 'eth') fill = { asset: 'eth', to: d.to, amount: exactUnits(d.value, 18) }
        else if (d.kind === 'erc20') {
          const i = await tokenInfo(await ctxFor(app.env.db, props.chain), d.token, { db: app.env.db })
          const o = await chainOffer(app.env.db, props.chain).catch(() => null)
          fill = { asset: o?.usdc && o.usdc.toLowerCase() === d.token.toLowerCase() ? 'usdc' : 'token', token: d.token, to: d.to, amount: exactUnits(d.amount, i.decimals) }
        } else return
        if (!chosenAsset.current) {
          chosenAsset.current = true
          setAsset(fill.asset)
          if (fill.asset === 'token') setToken(fill.token!)
        }
        setTo((x) => x || fill.to)
        setAmount((x) => x || fill.amount)
        setPrefilled(true)
      } catch {
        /* the form stays as it is */
      }
    })()
  }, [])

  useEffect(() => {
    setLabel(null)
    if (!tokenText) return
    let t: Address
    try {
      t = parseAddress(tokenText)
    } catch {
      return
    }
    let live = true
    const chain = props.chain
    ;(async () => {
      try {
        // its symbol and decimals as Home keeps them: none read once kept (lib/held-tokens.ts)
        const info = await tokenInfo(await ctxFor(app.env.db, chain), t, { db: app.env.db })
        if (live) setLabel({ chain, text: tokenText, info })
      } catch {
        // Review retries the read.
      }
    })()
    return () => {
      live = false
    }
  }, [props.chain, tokenText])

  // the known token the form is on, if the token field holds one (the select shows it by name)
  const heldPick = asset === 'token' ? held.find((h) => h.token.toLowerCase() === token.trim().toLowerCase()) : undefined

  // the recipient in full, once the field holds an address: the field itself cuts it off
  const toAddress = (() => {
    try {
      return parseAddress(to)
    } catch {
      return null
    }
  })()

  async function next(e: Event) {
    e.preventDefault()
    if (reviewing) return
    setReviewing(true)
    act.setError(null)
    setInstead(null)
    try {
      const recipient = parseAddress(to)
      const contract = asset === 'eth' ? null : parseAddress(tokenText)
      const ctx = await ctxFor(app.env.db, props.chain)
      const details = contract && !info ? await tokenInfo(ctx, contract, { db: app.env.db }).catch(() => null) : info
      const r = reviewTransfer(recipient, amount, contract, details)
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
      setQuoted(!v.toCreate ? await (chosen === null ? quoteTransfer(app.env, props.chain, props.safe, r) : quoteTransferAt(app.env, admin, props.chain, props.safe, r, chosen)) : null)
      const got = await checking.then(
        (c) => ({ c, away: null }),
        (e: unknown) => ({ c: null, away: short(e) }),
      )
      setChecks(got.c)
      setChecksAway(got.away)
      setListed(await listHits(app.env.db, { addresses: [r.to, ...(r.token ? [r.token] : [])] }))
      setReview(r)
    } catch (err) {
      act.setError(short(err))
      if (err instanceof TokenRefused) setInstead(err.token)
    } finally {
      setReviewing(false)
    }
  }

  /** The form on the token whose contract refused the ETH: the relayer's USDC, or the token by its
   * address, kept as one this wallet dealt with (lib/held-tokens.ts) and its balance read again
   * for the form's line (#98); the amount stays, and "To" is emptied for the recipient's address. */
  function sendInstead(t: TokenAt) {
    chosenAsset.current = true
    if (offer?.usdc && t.address.toLowerCase() === offer.usdc.toLowerCase()) setAsset('usdc')
    else {
      setAsset('token')
      setToken(t.address)
      noteTokens(app.env.db, props.chain, props.safe, [t.address])
        .then(() => ctxFor(app.env.db, props.chain))
        .then((ctx) => knownHoldings(app.env.db, ctx, props.safe, [], offer?.usdc ?? null))
        .then(setHeld, () => {})
    }
    setTo('')
    setInstead(null)
    act.setError(null)
  }

  /** The member's own Safe, not deployed yet: the relayer creates it with the setup, then quotes. */
  async function createThenQuote() {
    const q = await act.run(async (step, signal) => {
      await createSolo(app.env, admin, props.chain, props.safe, step, signal)
      step('Asking the relayer for its quote')
      return quoteTransfer(app.env, props.chain, props.safe, review!)
    })
    if (q) {
      setCreated(true)
      setAv(await adminSafeView(app.env, admin, props.chain, props.safe))
      setQuoted(q)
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

  // the amount's unit, beside the figure: ETH, or the token's symbol once it is read
  const unit = asset === 'eth' ? 'ETH' : info ? tokenUnit(info.symbol) : ''
  // signed and handed in, or proposed: what happened leads the screen
  const result = !!sent || !!done
  return (
    <Screen title={chosen !== null ? TEXTS.replaceTitle(chosen) : 'New transfer'} back={`/safe/${props.chain}/${props.safe}`} testid="send">
      {!review ? (
        <form class="panel" onSubmit={next}>
          {/* the amount first, in the amount field at the poster figure's size (posterFigureClass),
              its unit beside it, what the Safe holds under it */}
          <div class="field">
            <label class="field__label" for={amountId}>
              Amount{unit && <span class="sr-only"> in {unit}</span>}
            </label>
            <div class={`amount-field ${posterFigureClass(amount)}`}>
              <input
                id={amountId}
                class="amount-field__input"
                data-testid="amount-input"
                disabled={reviewing}
                inputMode="decimal"
                autocomplete="off"
                aria-describedby={balance !== null ? holdsId : undefined}
                value={amount}
                onInput={(e) => setAmount((e.target as HTMLInputElement).value)}
                placeholder="0.01"
              />
              {unit && (
                <span class="poster__unit" aria-hidden="true" data-testid="amount-unit">
                  {unit}
                </span>
              )}
            </div>
            {balance !== null && (
              <p class="field__hint" id={holdsId} data-testid="send-holds">
                {TEXTS.holds(wallet)}
                <Holdings eth={balance} usdc={usdcBalance} held={held} />.
              </p>
            )}
          </div>
          <label>
            What
            <select class="input"
              data-testid="asset"
              disabled={reviewing}
              value={heldPick ? `${HELD}${heldPick.token}` : asset}
              onChange={(e) => {
                chosenAsset.current = true
                const v = (e.target as HTMLSelectElement).value
                // a token the Safe is known to hold: the token field holds its address
                if (v.startsWith(HELD)) {
                  setAsset('token')
                  setToken(v.slice(HELD.length))
                  return
                }
                if (v === 'token') setToken('')
                setAsset(v as 'eth' | 'usdc' | 'token')
              }}
            >
              <option value="eth">ETH</option>
              {offer?.usdc && <option value="usdc">USDC</option>}
              {held.map((h) => (
                <option key={h.token} value={`${HELD}${h.token}`} data-testid="asset-held">
                  {h.symbol}
                </option>
              ))}
              <option value="token">An ERC-20 token</option>
            </select>
          </label>
          {asset === 'token' && (
            <label>
              Token contract
              <input class="input" data-testid="token-input" disabled={reviewing} autocomplete="off" spellcheck={false} value={token} onInput={(e) => setToken((e.target as HTMLInputElement).value)} placeholder="0x…" />
              {info && (
                <span class="t-muted t-small">
                  {unit}, {info.decimals} decimals
                </span>
              )}
            </label>
          )}
          <label>
            To
            <input class="input" data-testid="to-input" disabled={reviewing} list="address-book" autocomplete="off" spellcheck={false} value={to} onInput={(e) => setTo((e.target as HTMLInputElement).value)} placeholder="0x…" />
          </label>
          {toAddress && <RecipientAddress address={toAddress} testid="to-address" hash={isSoloSafe(toAddress, getAddress(admin.owner))} />}
          <AddressBookOptions id="address-book" />
          <NonceChoice chain={props.chain} safe={props.safe} value={chosen} onChange={setChosen} />
          {prefilled && (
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
            <SentResult sent={sent} explorer={chainById(props.chain).explorer} busy={act.busy} onAgain={handInAgain} back={() => go(`/safe/${props.chain}/${props.safe}`)} wallet={wallet} />
          ) : done ? (
            <>
              <p class="okline" data-testid="done" data-hash={done.hash}>
                {done.text}
              </p>
              <button class="btn btn--primary" type="button" onClick={() => go(`/safe/${props.chain}/${props.safe}/tx/${done.hash}`)}>
                See it
              </button>
              <button type="button" class="btn btn--secondary" onClick={() => go(`/safe/${props.chain}/${props.safe}`)}>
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
            <div class="addr-pic-row">
              <AddrPic address={review.to} size={32} hash={toWallet} />
              <AddrBlocks value={review.to} />
              {toWallet && <span class="sr-only">{HASH_WORDS}</span>}
            </div>
            {review.token && (
              <p class="t-small">Token contract <ShortAddr value={review.token} /></p>
            )}
          </div>
          {/* a listing's warning first, then the recipient checks */}
          {!result && <ListWarning hits={listed} onAllowed={(h) => setListed((l) => l.filter((x) => x !== h))} />}
          {!result && <RecipientNotes check={checks} away={checksAway} what={review.token ? 'tokens' : 'ETH'} ethTaken={!fails} wallet={wallet} listed={listed.length > 0} pending={pendingTo} />}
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

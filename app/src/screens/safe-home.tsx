import { type SafeView, safeView } from '../lib/safe-view'
// A Safe's home: its balances and what needs the member, its address, threshold and modules on its
// Details screen, the rows of each in the bar's menu. A transaction of the queue is on its own
// screen (transaction.tsx), and so are a new transfer (send.tsx) and the Safe's owners and threshold
// (owners.tsx).

import { Fragment } from 'preact'
import { useEffect, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { chooseSafe } from '../lib/current'
import { short } from '../lib/chain'
import { useApp } from '../app'
import { paysRelayer } from '../lib/safe-quote'
import { ctxFor } from '../lib/chain'
import { type Held, heldTokens, knownHoldings, noteTokens } from '../lib/held-tokens'
import { type Asset, type Quotes, balanceChangeOf, pricedTokens, quotesFor, ridgeOf, ridgeShape, totalOf, usdText } from '../lib/prices'
import { Change, TokenList } from './safe-shared'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import { type QueueItem, queue } from '../lib/flows'
import { type Away, isQueueCancel } from '../lib/queues'
import { ERC20_ABI, tokensOf } from '../lib/safe'
import { Addr, AddrPic, BAR_TEXTS, Chevron, Glyph, HashCue, type MenuAction, Panel, PicAddr, RoundAction, Screen, Term, go, homeSection, posterFigureClass } from '../ui'
import { Horizon, PosterFigure } from './wallet-balance'
import { SafeSettingsView, useSafeSettings } from './guards'
import { plainWallet, safeName, showWaiting } from '../lib/wallet-view'
import { type ListedCounts, countingAt, splitCancelApprovals, hideable, listedCounts, listedHash, splitHidden } from '../lib/queue-view'
import { hiddenHashes, hideEntry, unhideEntry } from '../lib/queue-hidden'
import { Describe, FieldsDiffer, NotAtService, QueuesAway, useChainOffer, useSafeService, useTokens } from './safe-shared'
import { cachedTerms, relayerUrl } from '../lib/relayer'
import { L2Long, NoSafeApp } from './l2'

/** The sentences this file adds or changes (#69, #70, #75, #88), in one place for the wording read. */
const TEXTS = {
  /** the address label above the Safe's address */
  addressLabel: (name: string, chain: string, wallet: boolean) => `${wallet ? `Your ${name}` : name} on ${chain}`,
  /** the line under the balance on a test network (data-testid="no-price") */
  testnet: 'Test tokens have no price.',
  /** the line under the balance in dollars: the balance's change, then how long it is over */
  changeAfter: ' · 24h',
  /** its tip; `ridge`: the ridge under it draws the balance's 30 days */
  changeTip: (ridge: boolean) =>
    `The change of your tokens’ value in dollars over 24 hours, at today’s amounts.${ridge ? ' The ridge under the balance draws their value over the last 30 days: today’s tokens at each day’s price, not what this wallet held then.' : ''}`,
  /** the tip of the balance in dollars where it leaves tokens out (data-left) */
  leftOut: (symbols: string[]) =>
    `The total of your tokens with a price. It leaves out ${symbols.length === 1 ? symbols[0] : `${symbols.slice(0, -1).join(', ')} and ${symbols.at(-1)}`}: ${symbols.length === 1 ? 'it has' : 'they have'} no price here.`,
  /** data-testid="not-owner": how a signer of the Safe adds the member's Winterlock signer */
  addHow: (safeApp: boolean) =>
    `One of its current signers adds your Winterlock signer’s address: in their Winterlock extension, under the Safe’s Signers and threshold${safeApp ? ', or in Safe’s app under Settings, Setup, choosing the threshold the team agrees on' : ''}. The signers sign and execute that change as usual.`,
  /** #70: a queue entry with enough signatures (data-testid="queue-ready", its data-state) */
  readyTag: 'ready',
  ready: {
    send: 'Fully signed: open it to send it through the relayer.',
    later: (nonce: number) => `Fully signed: it can be sent once the nonces before ${nonce} are used.`,
    'no-relayer': 'Fully signed, but it pays the relayer nothing: open it to see how it can be executed.',
  },
  /** #75: before the entries at a nonce where more than one counts (data-testid="queue-competing") */
  competing: (n: number, nonce: number) => `${n} transactions wait at nonce ${nonce}: only one of them can be executed, and then the others can’t be.`,
  /** a queue entry whose fields don't hash to the hash it is listed under */
  hashDiffers: 'A broken or forged entry: you can ignore it.',
  hashDiffersDetail: 'Its fields don’t match the SafeTx hash it is listed under, so what it does isn’t shown, and this browser won’t sign it.',
  /** on such an entry, where a transaction that counts is pending at its nonce */
  validPending: (n: number) => (n === 1 ? 'A valid transaction is pending at this nonce too.' : `${n} valid transactions are pending at this nonce too.`),
  /** the listed signatures that don't count, by kind */
  invalid: (n: number) => (n === 1 ? 'The queue lists a signature for it that isn’t valid.' : `The queue lists ${n} signatures for it that aren’t valid.`),
  duplicate: (n: number) => (n === 1 ? 'It lists a valid signature twice: it counts once.' : `It lists ${n} extra copies of valid signatures: a signature counts once.`),
  /** #88: under an entry the app judged broken or forged (data-testid="queue-hide"), its title, and
   * under one hidden and shown again (data-testid="queue-unhide") */
  hide: 'Hide',
  hideTitle: 'Hides it in this browser only. It shows again if it gets a valid signature.',
  unhide: 'Unhide',
  /** #88: after the queue, while entries are hidden (data-testid="queue-show-hidden", data-n) */
  showHidden: (n: number) => `Show ${n} hidden`,
  hideAgain: (n: number) => (n === 1 ? 'Hide it again' : `Hide the ${n} again`),
}

/** A Safe's screen, at the top of the app: the home shows the chosen Safe here, and opening a Safe
 * chooses it (lib/current.ts). `view`: what waits for signatures, or its Details, on a screen of
 * its own. */
export function SafeScreen(props: { chain: number; safe: Address; view?: 'home' | 'waiting' | 'details' }) {
  const app = useApp()
  const account = app.safeAccount!
  useEffect(() => {
    chooseSafe(app.env.db, props.chain, props.safe).catch(() => {})
  }, [])
  const [aview, setAview] = useState<SafeView | null>(null)
  const [items, setItems] = useState<QueueItem[] | null>(null)
  // #88: the entries this browser hides (lib/queue-hidden.ts), and whether they are shown for now
  const [hidden, setHidden] = useState<Set<string> | null>(null)
  const [showHidden, setShowHidden] = useState(false)
  const [away, setAway] = useState<Away[]>([])
  const [loadError, setLoadError] = useState<string | null>(null)
  const [k, setK] = useState(0)
  useEffect(() => {
    hiddenHashes(app.env.db, props.chain, props.safe)
      .then(setHidden)
      .catch(() => setHidden(new Set()))
  }, [k])
  /** #88: hides an entry the app judged broken or forged, in this browser only, or shows it again */
  async function hide(it: QueueItem, on: boolean) {
    try {
      if (on) await hideEntry(app.env.db, props.chain, props.safe, it)
      else await unhideEntry(app.env.db, props.chain, props.safe, listedHash(it))
      setHidden(await hiddenHashes(app.env.db, props.chain, props.safe))
    } catch (e) {
      setLoadError(short(e))
    }
  }
  const { tokens, want } = useTokens(props.chain)
  const c = chainById(props.chain)
  // the relayer's offer on this chain (its USDC, free setups, a first balance), and the Safe's USDC
  const offer = useChainOffer(props.chain)
  // whether Safe's app serves this chain: the lines about what it doesn't show are left out where not
  const service = useSafeService(props.chain)
  // the relayer's fee account: whether a fully signed entry can go through the relayer (#70)
  const [feeAccount, setFeeAccount] = useState<Address | null>(null)
  useEffect(() => {
    let live = true
    relayerUrl(app.env.db)
      .then(cachedTerms)
      .then(
        (t) => live && setFeeAccount(getAddress(t.feeAccount)),
        () => {},
      )
    return () => {
      live = false
    }
  }, [])
  const [usdc, setUsdc] = useState<bigint | null>(null)
  // the other tokens it is known to hold (lib/held-tokens.ts), read again with the rest
  const [held, setHeld] = useState<Held[]>([])
  // whether they have been read once: the balance in dollars waits for them, so it doesn't change as they come in
  const [heldRead, setHeldRead] = useState(false)
  // the prices (lib/prices.ts): undefined while they are read, null where there are none
  const [quotes, setQuotes] = useState<Quotes | null | undefined>(pricedTokens(props.chain).length ? undefined : null)
  // its modules, guard and fallback handler, read again with the rest
  const settings = useSafeSettings(props.chain, props.safe, k)

  useEffect(() => {
    if (!offer?.usdc) return
    let live = true
    ;(async () => {
      try {
        const ctx = await ctxFor(app.env.db, props.chain)
        const b = await ctx.client.readContract({ address: offer.usdc!, abi: ERC20_ABI, functionName: 'balanceOf', args: [props.safe] })
        if (live) setUsdc(b)
      } catch {
        /* not shown */
      }
    })()
    return () => {
      live = false
    }
  }, [offer, k])

  useEffect(() => {
    if (offer === undefined) return
    let live = true
    ;(async () => {
      try {
        const ctx = await ctxFor(app.env.db, props.chain)
        const h = await knownHoldings(app.env.db, ctx, props.safe, [offer?.usdc])
        // and the tokens the chain prices (lib/prices.ts), where it holds some
        const more = await heldTokens(ctx, props.safe, pricedTokens(props.chain).flatMap((t) => (t.token ? [t.token] : [])), [offer?.usdc, ...h.map((x) => x.token)])
        if (live) setHeld([...h, ...more])
      } catch {
        /* not shown */
      }
      if (live) setHeldRead(true)
    })()
    return () => {
      live = false
    }
  }, [offer, k])

  useEffect(() => {
    let live = true
    quotesFor(app.env.db, props.chain).then(
      (q) => live && setQuotes(q),
      () => live && setQuotes(null),
    )
    return () => {
      live = false
    }
  }, [k])

  useEffect(() => {
    let live = true
    setLoadError(null)
    ;(async () => {
      try {
        const av = await safeView(app.env, account, props.chain, props.safe)
        if (!live) return
        setAview(av)
        // a Safe still to be created has nothing at Safe's service
        if (av.toCreate) {
          setItems([])
          return
        }
        const q = await queue(app.env, account, props.chain, props.safe, av.state.nonce)
        if (!live) return
        setItems(q.items)
        setAway(q.away)
        for (const it of q.items) for (const tk of tokensOf(it.decoding.decoded)) want(tk)
        // the tokens its queue deals with (lib/held-tokens.ts)
        noteTokens(app.env.db, props.chain, props.safe, q.items.flatMap((it) => tokensOf(it.decoding.decoded))).catch(() => {})
      } catch (e) {
        if (live) setLoadError(short(e))
      }
    })()
    return () => {
      live = false
    }
  }, [k])

  // a Safe still to be created: read again every 15 seconds, so that funds sent to it show
  useEffect(() => {
    if (!aview?.toCreate) return
    const t = setTimeout(() => setK((n) => n + 1), 15_000)
    return () => clearTimeout(t)
  }, [aview])

  const state = aview?.state
  const isOwner = aview?.isOwner
  // the member's own 1-of-1 Safe (lib/solo.ts) is their Winterlock Wallet
  const wallet = isSoloSafe(props.safe, getAddress(account.owner))
  // its short layout (lib/wallet-view.ts): an L2's long text goes under Details. While the Safe is
  // being read, a wallet counts as one of one.
  const plain = plainWallet(wallet, state ? state.threshold : 1)
  // the free creation is the first step there: a transfer waits for it
  const here = `/safe/${props.chain}/${props.safe}`
  const stateLine = state && !aview?.toCreate && (
    <p class="t-small" data-testid="safe-state">
      {state.threshold} of {state.owners.length} signers, next nonce <code>{state.nonce}</code>, Safe v{state.version}
    </p>
  )
  const relayerAway = away.some((a) => a.source === 'relayer')
  // Activity, as a round action (no row under the tokens): once the Safe is created, on a chain
  // where Safe's Transaction Service keeps its history
  const hasActivity = !aview?.toCreate && !!c.service
  // what it holds, valued where there are prices: the balance in dollars, its change, its 30 days
  const assets: Asset[] = aview
    ? [
        { token: null, symbol: 'ETH', decimals: 18, balance: aview.balance },
        ...(usdc && offer?.usdc ? [{ token: offer.usdc, symbol: 'USDC', decimals: 6, balance: usdc }] : []),
        ...held,
      ]
    : []
  const total = quotes ? totalOf(props.chain, assets, quotes) : null
  const change = quotes && total && total.usd > 0 ? balanceChangeOf(props.chain, assets, quotes) : null
  const ridge = quotes ? ridgeShape(ridgeOf(props.chain, assets, quotes)) : null
  // a test network: its tokens have no price
  const noPrice = !c.mainnet && !pricedTokens(props.chain).length
  // #88: the entries this browser hides, while the app still judges them broken or forged; the list
  // waits for the kept hashes, so that a hidden entry doesn't flash up
  const split = items && hidden ? splitHidden(items, hidden) : null
  const listed = items && split ? (showHidden ? items : split.shown) : null
  const pending = split?.shown.length ?? 0

  // its Details, on their own screen from the bar's menu, and in Home's page unseen
  const detailsId = plain ? 'wallet-details' : 'safe-details'
  const details = (
    <>
      <Addr label={TEXTS.addressLabel(safeName(wallet, props.safe), c.name, wallet)} value={props.safe} testid="safe-address" full />
      {stateLine}
      {aview && !aview.toCreate && <SafeSettingsView chain={props.chain} safe={props.safe} read={settings} part="default" />}
      {plain && <L2Long chain={c} whose="wallet" />}
    </>
  )
  if (props.view === 'details')
    return (
      <Screen title={BAR_TEXTS.details} back={here} testid={detailsId}>
        {loadError && <p class="error">{loadError}</p>}
        <section class="panel">{details}</section>
      </Screen>
    )

  // the account's section of the bar's menu on its home (ui.tsx, homeSection): the rows that stood
  // under the tokens, with their test ids, and Connected sites, the fold that ended Home (app.tsx)
  const section = homeSection({ wallet, member: !!isOwner && !!state, safeApp: !aview?.toCreate && !!c.safeApp })
  const sectionActions: Record<(typeof section.actions)[number], MenuAction> = {
    owners: { label: BAR_TEXTS.owners, href: `#${here}/owners`, testid: 'go-owners' },
    details: { label: BAR_TEXTS.details, href: `#${here}/details`, testid: 'menu-details' },
    sites: { label: BAR_TEXTS.sites, href: `#${here}/sites`, testid: 'menu-sites' },
    'safe-app': { label: BAR_TEXTS.safeApp, href: `${c.safeApp}/home?safe=${c.shortName}:${props.safe}`, external: true, testid: 'wallet-is-safe' },
    signer: { label: BAR_TEXTS.signer, href: '#/owner', testid: 'go-owner' },
  }
  const menu = { label: section.label, actions: section.actions.map((k) => sectionActions[k]) }

  // what waits for signatures, on its own screen
  if (props.view === 'waiting')
    return (
      <Screen title="Waiting for signatures" back={here} testid="waiting">
        {loadError && <p class="error">{loadError}</p>}
        <section class="panel" data-testid="queue">
          {items === null && !loadError && <p class="t-muted">Reading the queues…</p>}
          <QueuesAway away={away} shared={(state?.threshold ?? 1) > 1} />
          {items?.length === 0 && <p class="t-muted">Nothing pending.</p>}
          {!aview?.toCreate && !c.safeApp && !wallet && <NoSafeApp chain={c} />}
          <ul class="list">
            {listed?.map((it, i) => (
              <Fragment key={it.hash}>
                {/* the entries at one nonce compete: said once, before the first of them (#75) */}
                {state && items && (i === 0 || listed[i - 1].tx.nonce !== it.tx.nonce) && <Competing split={splitCancelApprovals(props.safe, items, it.tx.nonce)} n={countingAt(state.nonce, items, Number(it.tx.nonce)).length} nonce={Number(it.tx.nonce)} />}
                <li class="entry">
                  <a class="list-row list-row--link" href={`#${here}/tx/${it.hashOk ? it.hash : it.service.safeTxHash}`} data-testid="queue-item" data-hash={it.hash}>
                    <span class="list-row__main">
                      <span class="list-row__eyebrow">
                        Nonce <span class="mono">{it.tx.nonce.toString()}</span>
                      </span>
                      {it.hashOk ? (
                        <Describe d={it.decoding.decoded} tokens={tokens} safe={props.safe} />
                      ) : (
                        <HashDiffers valid={state && items ? countingAt(state.nonce, items, Number(it.tx.nonce)).length : 0} />
                      )}
                      {it.hashOk && isQueueCancel(props.safe, it.tx) && (
                        <span class="list-row__meta mono" style={{ overflowWrap: 'anywhere' }}>{it.hash}</span>
                      )}
                      {it.hashOk && <FieldsDiffer other={it.service.otherFields} />}
                      <span class="list-row__meta" data-testid="queue-count" data-valid={it.confirmations}>
                        {state && <SignatureBands n={it.confirmations} of={state.threshold} />}
                        {it.confirmations} of {state?.threshold ?? '?'} signatures{it.mine ? ', including yours' : ''}
                      </span>
                      {/* who proposed it, short so the line doesn't wrap; the whole address in its
                          title and under the transaction's Details */}
                      {it.service.proposer && (
                        <span class="list-row__meta" data-testid="queue-proposer" data-address={it.service.proposer}>
                          By{' '}
                          {it.service.proposer.toLowerCase() === account.owner.toLowerCase() ? (
                            // the member's own Winterlock signer: its picture, and the # after it
                            <>
                              <AddrPic address={account.owner} size={16} />
                              you
                              <HashCue />
                            </>
                          ) : (
                            <PicAddr value={it.service.proposer} />
                          )}
                        </span>
                      )}
                      {it.hashOk && state && feeAccount && it.confirmations >= state.threshold && <Ready item={it} nonce={state.nonce} feeAccount={feeAccount} />}
                      {it.hashOk && <NotCounted n={it.notCounted} counts={listedCounts(it.signatures)} />}
                      {(state?.threshold ?? 1) > 1 && !!c.service && <NotAtService held={it.held} signatures={it.signatures} service={service} />}
                    </span>
                  </a>
                  {/* #88: only on an entry the app judged broken or forged (lib/queue-view.ts's hideable) */}
                  {split?.hidden.includes(it) ? (
                    <button type="button" class="btn btn--quiet" data-testid="queue-unhide" onClick={() => hide(it, false)}>
                      {TEXTS.unhide}
                    </button>
                  ) : (
                    hideable(it) && (
                      <button type="button" class="btn btn--quiet" data-testid="queue-hide" title={TEXTS.hideTitle} onClick={() => hide(it, true)}>
                        {TEXTS.hide}
                      </button>
                    )
                  )}
                </li>
              </Fragment>
            ))}
          </ul>
          {!!split?.hidden.length && (
            <button type="button" class="btn btn--quiet" data-testid="queue-show-hidden" data-n={split.hidden.length} data-shown={String(showHidden)} onClick={() => setShowHidden(!showHidden)}>
              {showHidden ? TEXTS.hideAgain(split.hidden.length) : TEXTS.showHidden(split.hidden.length)}
            </button>
          )}
          <div class="actions row">
            <button type="button" class="btn btn--primary" data-testid="new-transfer" disabled onClick={() => go(`${here}/send`)}>
              New transfer
            </button>
            <button type="button" class="btn btn--secondary" data-testid="refresh" onClick={() => setK(k + 1)}>
              Refresh
            </button>
          </div>
        </section>
      </Screen>
    )

  // the home, as a wallet's: the balance as the poster over the horizon, its round actions, the
  // tokens, then only what waits and what needs doing; its rows in the bar's menu, its address,
  // threshold and modules on its Details screen
  return (
    <Screen title={safeName(wallet, props.safe)} testid="safe" switcher menu={menu}>
      <section class="poster" aria-label="Balance">
        {aview && quotes !== undefined && (!quotes || heldRead) ? (
          total ? (
            <DollarFigure usd={total.usd} left={total.left} />
          ) : (
            <PosterFigure wei={aview.balance} />
          )
        ) : (
          !loadError && <p class="poster__loading">Reading…</p>
        )}
        {noPrice ? (
          <p class="poster__sub" data-testid="no-price">
            {TEXTS.testnet}
          </p>
        ) : (
          change !== null && (
            <p class="poster__sub">
              <Term tip={TEXTS.changeTip(!!ridge)}>
                <Change pct={change} testid="balance-change" after={TEXTS.changeAfter} />
              </Term>
            </p>
          )
        )}
      </section>
      <Horizon points={ridge} />
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary disabled onClick={() => go(`${here}/send`)} testid="new-transfer" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="go-receive" />
        {hasActivity && <RoundAction icon="activity" label="Activity" href={`#${here}/activity`} testid="activity-action" />}
      </div>
      {loadError && <p class="error">{loadError}</p>}
      {aview && <TokenList chain={props.chain} eth={aview.balance} usdc={usdc} usdcToken={offer?.usdc ?? null} held={held} read={heldRead} quotes={quotes} />}
      {showWaiting(pending, relayerAway) && (
        <ul class="list">
          <li>
            <a class="list-row list-row--link" href={`#${here}/waiting`} data-testid="go-waiting" data-count={pending}>
              <span class="list-row__main">
                <span class="list-row__title">
                  {pending > 0 ? (
                    <span class="state-mark state-mark--pending state-mark--chip">
                      <Glyph id="state-part" />
                      {pending} waiting
                    </span>
                  ) : (
                    'Waiting for signatures'
                  )}
                </span>
                {relayerAway && <span class="list-row__meta">The relayer’s queue doesn’t answer.</span>}
              </span>
              <span class="list-row__side">
                Review
                <Chevron />
              </span>
            </a>
          </li>
        </ul>
      )}
      {aview && !aview.toCreate && <SafeSettingsView chain={props.chain} safe={props.safe} read={settings} undo={false} part="rest" />}
      {!plain && <L2Long chain={c} whose={wallet ? 'wallet' : 'safe'} />}
      {aview?.toCreate && <p>This sample Safe has not been deployed.</p>}
      {state && !isOwner && (
        <Panel title="Ask your team to add you" tone="warn" testid="not-owner">
          <p>
            Your Winterlock signer isn’t <Term tip={TEXTS.addHow(!!c.safeApp)}>a signer of this Safe</Term> yet. Send its address to one of its signers.
          </p>
          <Addr value={account.owner} full />
          {c.safeApp && (
            <a class="more-link" href={`${c.safeApp}/settings/setup?safe=${c.shortName}:${props.safe}`} target="_blank" rel="noreferrer noopener">
              Its Settings, Setup in Safe’s app
            </a>
          )}
          <button type="button" class="btn btn--secondary" data-testid="check-again" onClick={() => setK(k + 1)}>
            Check again
          </button>
        </Panel>
      )}
      {!aview?.toCreate && !c.safeApp && !wallet && <NoSafeApp chain={c} />}
      {/* Details' lines in the page, unseen, as the closed fold kept them: the browser checks read
          the account's address, state  from its home (#149) */}
      <div hidden data-testid={detailsId}>
        {details}
      </div>
    </Screen>
  )
}

/** The balance in dollars on the poster (lib/prices.ts): the total of the tokens with a price, its
 * sign before it at half its size, the cents muted where the dollars carry the amount; where it
 * leaves tokens out, they are named in its tip. */
function DollarFigure(props: { usd: number; left: string[] }) {
  const text = usdText(props.usd)
  const [whole, cents] = text.split('.')
  const figure = (
    <>
      <span class="poster__sign">$</span>
      {whole !== '0' ? (
        <>
          {whole}
          <span class="poster__decimals">.{cents}</span>
        </>
      ) : (
        text
      )}
    </>
  )
  return (
    <p class={posterFigureClass(text)} data-testid="balance-figure" data-usd={props.usd.toFixed(2)} data-left={props.left.join(' ') || undefined}>
      {props.left.length ? <Term tip={TEXTS.leftOut(props.left)}>{figure}</Term> : figure}
    </p>
  )
}

/** The line before the queue's entries at a nonce where more than one counts (#75). */
/** The signatures an entry has, as the signer bands (V-39): a band for each signature the threshold
 * needs, amber once given. The words after them say the count. */
function SignatureBands(props: { n: number; of: number }) {
  return (
    <>
      <span class="bands bands--small" aria-hidden="true">
        {Array.from({ length: props.of }, (_, i) => (
          <span key={i} class="band" data-state={i < props.n ? 'signed' : undefined} />
        ))}
      </span>{' '}
    </>
  )
}

function Competing(props: { n: number; nonce: number; split: boolean }) {
  if (props.n < 2) return null
  return (
    <li class="list-row" data-testid="queue-competing" data-nonce={props.nonce} data-n={props.n}>
      <span class="t-small t-muted">{TEXTS.competing(props.n, props.nonce)}
        {props.split && ' Cancels have different fee details. Each needs enough signatures on its own hash.'}
      </span>
    </li>
  )
}

/** A fully signed queue entry, marked (#70): sent through the relayer from its screen, after an
 * earlier nonce, or not at all, as it pays the relayer nothing. */
function Ready(props: { item: QueueItem; nonce: number; feeAccount: Address }) {
  const n = Number(props.item.tx.nonce)
  const state = !paysRelayer(props.item.tx, props.feeAccount) ? 'no-relayer' : n === props.nonce ? 'send' : 'later'
  return (
    <span class="t-small" data-testid="queue-ready" data-state={state}>
      {state !== 'no-relayer' && (
        <>
          <span class="state-mark state-mark--chip state-mark--protected">{TEXTS.readyTag}</span>{' '}
        </>
      )}
      {state === 'later' ? TEXTS.ready.later(n) : TEXTS.ready[state]}
    </span>
  )
}

/** A queue entry whose fields don't hash to the hash it is listed under, in plain words (#69), with
 * the hash detail smaller; `valid`: the transactions that count at its nonce (lib/queue-view.ts),
 * which a cancel there would replace too. */
function HashDiffers(props: { valid: number }) {
  return (
    <>
      <span class="error" data-testid="queue-hash-differs">
        {TEXTS.hashDiffers}
      </span>
      <span class="t-small t-muted">{TEXTS.hashDiffersDetail}</span>
      {props.valid > 0 && (
        <span class="t-small" data-testid="queue-valid-pending" data-n={props.valid}>
          {TEXTS.validPending(props.valid)}
        </span>
      )}
    </>
  )
}

/** The confirmations a queue lists that the checks here don't count (lib/confirmations.ts), by
 * kind (lib/queue-view.ts): those that aren't valid, and copies of a valid one. */
function NotCounted(props: { n: number; counts: ListedCounts }) {
  if (!props.n) return null
  const k = props.counts
  return (
    <span class="t-small t-muted" data-testid="not-counted" data-n={props.n} data-invalid={k.invalid} data-forged={k.forged} data-duplicate={k.duplicate}>
      {[k.invalid > 0 && TEXTS.invalid(k.invalid), k.duplicate > 0 && TEXTS.duplicate(k.duplicate)].filter(Boolean).join(' ')}
    </span>
  )
}

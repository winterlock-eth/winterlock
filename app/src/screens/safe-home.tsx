// A Safe's home: its balances and what needs the member, its address, threshold and modules on its
// Details screen, the rows of each in the bar's menu. A transaction of the queue is on its own
// screen (transaction.tsx), and so are a new transfer (send.tsx) and the Safe's owners and threshold
// (owners.tsx).

import { type ComponentChildren, Fragment } from 'preact'
import { useEffect, useId, useState } from 'preact/hooks'
import { type Address, getAddress } from 'viem'
import { CurrentNonce } from './replace-cancel'
import { DeviceBudget, PaymentKeys, useDeviceBudget } from './key-renewal'
import { chooseSafe } from '../lib/current'
import { short } from '../lib/chain'
import { useApp } from '../app'
import { type AdminSafeView, createSolo, adminSafeView, paysRelayer } from '../lib/admin-flows'
import { type Sorted, noteTokens, sortedHoldings } from '../lib/held-tokens'
import { NO_CHOICE, countedAssets } from '../lib/hidden-tokens'
import { type SafeOn, buildNetworks, byStanding, keepSafeNetworks, readCtx, safeOn, safeReads, shownName, signersDiffer } from '../lib/account-networks'
import { chainOffer } from '../lib/relayer'
import { type Quotes, type Range, RANGES, changeText, nextRange, pricedTokens, putRange, quotesFor, rangeChangeOf, rangeRidgeOf, rangeSetting, ridgeShape, totalOf, usdText } from '../lib/prices'
import { Change, HeldApart, type Holdings, TokenList, holdsApart } from './safe-shared'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import { type QueueItem, queue } from '../lib/flows'
import { type Away, isQueueCancel } from '../lib/queues'
import { allowedTokensOf, fmtBalance, tokensOf } from '../lib/safe'
import { Addr, AddrPic, BAR_TEXTS, Chevron, ErrorLine, Glyph, HASH_WORDS, type MenuAction, NetworkMark, Panel, PicAddr, Progress, RoundAction, Screen, Term, go, homeSection, useAction } from '../ui'
import { amountAttrs } from '../lib/amounts'
import { amountFigure, usdFigure } from '../lib/poster-figure'
import { SafeSettingsView, useSafeSettings } from './guards'
import { PENDING_LOOKS, type PendingLook, keysLow, pendingLook, plainWallet, safeName, showWaiting } from '../lib/wallet-view'
import { type ListedCounts, countingAt, splitCancelApprovals, hideable, listedCounts, listedHash, splitHidden } from '../lib/queue-view'
import { hiddenHashes, hideEntry, unhideEntry } from '../lib/queue-hidden'
import { Describe, FieldsDiffer, NotAtService, QueuesAway, useChainOffer, useSafeService, useTokens } from './safe-shared'
import { cachedTerms, relayerUrl } from '../lib/relayer'
import { SEND_OFF, noteSend, whyNoSend } from '../lib/send-state'
import { L2Long, L2Short, NoSafeApp } from './l2'
import { useKeyHolder } from './replace-cancel'
import { WaitMark, useSafeNames, useWaitsForYou } from './switcher'
import { waitsOnOthers } from '../lib/account-menu'
import { WAIT_PLACES, type WaitPlace, activityShown, pendingGroups, pendingWords, waitPlace, waitShown } from '../lib/activity'

/** Each range's words, on the range's button and after the change (#178). */
const RANGE_WORDS: Record<Range, string> = { '24h': '24h', '1w': '1W', '1m': '1M' }
/** The span each range covers, in words, as the range's name and its live region say it. */
const RANGE_SPAN: Record<Range, string> = { '24h': '24 hours', '1w': '7 days', '1m': '30 days' }

/** The sentences this file adds or changes (#69, #70, #75, #88), in one place for the wording read. */
const TEXTS = {
  /** the address label above the Safe's address */
  addressLabel: (name: string, chain: string, wallet: boolean) => `${wallet ? `Your ${name}` : name} on ${chain}`,
  /** the line under the balance on a test network (data-testid="no-price") */
  testnet: 'Test tokens have no price.',
  /** the line under the balance in dollars: the balance's change, then the range it is over (#178),
   * until the range can be chosen there. No tip on it or on the figure (Max, 14 Dec). */
  changeAfter: (r: Range) => ` · ${RANGE_WORDS[r]}`,
  /** the range on the change's line (design/components.css, 46): what a screen reader hears after
   * the button's words, the span it shows and what a click does ("1M, change over 30 days; show 24
   * hours") */
  rangeCycle: (r: Range) => `, change over ${RANGE_SPAN[r]}; show ${RANGE_SPAN[nextRange(r)]}`,
  /** the range's live region once it has stepped on: the range and its change, where there is one */
  rangeNow: (r: Range, change: number | null) => `Change over ${RANGE_SPAN[r]}${change !== null ? `: ${changeText(change).text}` : ''}`,
  /** the panel of the member's own Safe before it is created (data-testid="to-create"), its title,
   * its one line, and the tip of the line: what it receives now, then how it is created */
  toCreate: 'Ready to receive',
  createdWith: 'Your wallet is created with your first transfer out.',
  receivesNow: (chain: string) => `Its address is fixed already, so it can receive ETH and tokens on ${chain} now. Your Winterlock signer is its only signer.`,
  createFree: (chain: string, grant: string | null) =>
    `On ${chain} the relayer creates your wallet, your Winterlock signer on it and its signing keys, in one transaction at its own cost, which your wallet never pays back.${grant ? ` It also gives your wallet ${grant} test USDC to start, once for each signer, while its supply lasts: enough for a few transactions and their fees.` : ''}`,
  createsOnFirst:
    'The relayer creates your wallet, sets up your Winterlock signer on it and enrols the signing keys, in one transaction at its own cost. That first transfer pays it back. It needs at least 0.001 ETH for that.',
  /** data-testid="phone-prepared": the phone approved the wallet's first keys when it was paired */
  phonePrepared: 'Your phone approved the payment keys for this wallet. Use it again to sign your transfer.',
  /** data-testid="not-owner": how a signer of the Safe adds the member's Winterlock signer */
  addHow: (safeApp: boolean) =>
    `One of its current signers adds your Winterlock signer’s address: in their Winterlock extension, under the Safe’s Signers and threshold${safeApp ? ', or in Safe’s app under Settings, Setup, choosing the threshold the team agrees on' : ''}. The signers sign and execute that change as usual.`,
  /** the tip of "key tree" where the keys' holder has none for the Safe; `who`: "this browser", or
   * "your phone" where the offline phone holds the keys (#109) */
  keyTreeTip: (who: string) => `The one-time keys ${who} signs with here, one pair for each nonce. Joining the Safe makes it.`,
  /** the key tree's line, under Details: the nonces it has left, from the Safe's nonce on (#70) */
  keyTree: (left: number, capacity: number, from: number, to: number, wallet: boolean, who: string) =>
    `Key tree: ${left} of ${capacity} nonces left for ${who} on ${wallet ? 'your wallet' : 'this Safe'}${left > 0 ? ` (nonces ${from} to ${to})` : ''}.`,
  /** the link to the join screen for the member's own Safe */
  setUp: (who: string) => `Set up ${who} for your wallet`,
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
  /** Home's block of what waits for signatures (design/components.css, 51; data-testid=
   * "pending-block"): its heading, the count and the link to the list */
  pendingHead: 'Pending transactions',
  /** the count together; said apart, lib/activity.ts's pendingWords ("2 to sign · 1 waiting") */
  waiting: (n: number) => `${n} waiting`,
  review: 'Review',
  /** a team Safe whose signers or threshold differ between the networks it is on (#195, Max's Q63;
   * data-testid="signers-differ"): the warning's title, its line, and each network's */
  differTitle: 'Signers differ between networks',
  differ: 'This Safe has its own signers and threshold on each network. A change made on one network isn’t made on the others.',
  differOn: (threshold: number, signers: number) => `${threshold} of ${signers} signers`,
}

/** A Safe's screen, at the top of the app: the home shows the chosen Safe here, and opening a Safe
 * chooses it (lib/current.ts). `view`: what waits for signatures, or its Details, on a screen of
 * its own. */
export function SafeScreen(props: { chain: number; safe: Address; view?: 'home' | 'waiting' | 'details' }) {
  const app = useApp()
  const admin = app.adminDevice!
  // who holds the one-time keys, in the key tree's lines: this browser, or the offline phone (#109)
  const { holder } = useKeyHolder()
  const who = holder.toLowerCase()
  useEffect(() => {
    chooseSafe(app.env.db, props.chain, props.safe).catch(() => {})
  }, [])
  // the name the member gave it in the switcher, in its title and address label (#145)
  const name = useSafeNames()(props.chain, props.safe)
  const [aview, setAview] = useState<AdminSafeView | null>(null)
  const [items, setItems] = useState<QueueItem[] | null>(null)
  // #88: the entries this browser hides (lib/queue-hidden.ts), and whether they are shown for now
  const [hidden, setHidden] = useState<Set<string> | null>(null)
  const [showHidden, setShowHidden] = useState(false)
  const [away, setAway] = useState<Away[]>([])
  const [loadError, setLoadError] = useState<string | null>(null)
  const [k, setK] = useState(0)
  const budget = useDeviceBudget(k)
  // what waits for the signer in each account, as the background last counted it (lib/waiting-
  // badge.ts, waitingForYou): no request to a queue, read again with the rest
  const waits = useWaitsForYou(k)
  const pendingId = useId()
  // where what waits shows, as this browser's setting chooses (lib/activity.ts, waitPlace; Q126)
  const [place, setPlace] = useState<WaitPlace>(WAIT_PLACES[0])
  // and how its count is said there, one line or a chip for each (lib/wallet-view.ts; Q135)
  const [look, setLook] = useState<PendingLook>(PENDING_LOOKS[0])
  useEffect(() => {
    waitPlace(app.env.db).then(setPlace)
    pendingLook(app.env.db).then(setLook)
  }, [])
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
  // the other tokens it is known to hold (lib/held-tokens.ts), read again with the rest: those in
  // its list, those hidden and those that look like spam (lib/hidden-tokens.ts, #171)
  const [held, setHeld] = useState<Sorted>({ main: [], hidden: [], other: [], choice: NO_CHOICE })
  // what it holds on the other networks it is on (lib/account-networks.ts, #195), read with this
  // network's: the wallet on each the build uses, a team Safe on each where it stands
  const [others, setOthers] = useState<Holdings[]>([])
  // what a team Safe's address holds on the others, where no Safe stands (#200), from the same read:
  // listed apart, never counted
  const [apart, setApart] = useState<Holdings[]>([])
  // a team Safe on the other networks read (`read`): where it stands, with its signers (`on`); null
  // until read, and for the wallet
  const [stands, setStands] = useState<{ read: number[]; on: SafeOn[] } | null>(null)
  // whether they have been read once: the balance in dollars waits for them, so it doesn't change as they come in
  const [heldRead, setHeldRead] = useState(false)
  // the prices (lib/prices.ts): undefined while they are read, null where there are none
  const [quotes, setQuotes] = useState<Quotes | null | undefined>(pricedTokens(props.chain).length ? undefined : null)
  // the range the change and the ridge are over (#178), kept per browser: undefined while it is read
  const [range, setRange] = useState<Range | undefined>(undefined)
  const create = useAction()
  // its modules, guard and fallback handler, read again with the rest
  const settings = useSafeSettings(props.chain, props.safe, k)

  useEffect(() => {
    if (offer === undefined) return
    let live = true
    const wallet = isSoloSafe(props.safe, getAddress(admin.owner))
    ;(async () => {
      // one read on each network (#195): the known tokens include those the chain prices
      // (lib/held-tokens.ts, knownTokensIn); the relayer's USDC there is read in the same call, and
      // shown on its own; on another network, a team Safe's threshold and signers in the same read
      // (lib/account-networks.ts, safeReads), and its balances there wherever it stands or not: where
      // none stands they are listed apart (byStanding, #200). A network that doesn't answer isn't shown.
      const nets = [props.chain, ...buildNetworks().filter((c) => c !== props.chain)]
      const read = await Promise.all(
        nets.map(async (chain) => {
          try {
            const ctx = await readCtx(app.env.db, chain)
            const usdcToken = chain === props.chain ? (offer?.usdc ?? null) : await chainOffer(app.env.db, chain).then((o) => o.usdc, () => null)
            const also = !wallet && chain !== props.chain ? safeReads(ctx, props.safe) : []
            const h = await sortedHoldings(app.env.db, ctx, props.safe, [], usdcToken, also)
            return { chain, h, usdcToken, on: also.length ? safeOn(chain, h.also ?? []) : null }
          } catch {
            return null
          }
        }),
      )
      if (!live) return
      const here = read[0]
      if (here) {
        setHeld(here.h)
        if (here.h.usdc !== undefined) setUsdc(here.h.usdc)
      }
      const holdings = (r: NonNullable<(typeof read)[number]>): Holdings => ({ chain: r.chain, eth: r.h.eth ?? 0n, usdc: r.h.usdc ?? null, usdcToken: r.usdcToken, held: r.h.main, other: r.h.other, hidden: r.h.hidden, hide: r.h.choice.hidden })
      const there = byStanding(read.slice(1), wallet, (r) => holdsApart(holdings(r)))
      setOthers(there.on.map(holdings))
      setApart(there.apart.map(holdings))
      if (!wallet) setStands({ read: read.slice(1).flatMap((r) => (r ? [r.chain] : [])), on: read.flatMap((r) => (r?.on ? [r.on] : [])) })
      setHeldRead(true)
    })()
    return () => {
      live = false
    }
  }, [offer, k])

  useEffect(() => {
    let live = true
    rangeSetting(app.env.db).then(
      (r) => live && setRange(r),
      () => live && setRange(RANGES[0]),
    )
    return () => {
      live = false
    }
  }, [])

  /** Shows the change and the ridge over `r`, and keeps it for this browser. */
  function chooseRange(r: Range) {
    setRange(r)
    putRange(app.env.db, r).catch(() => {})
  }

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

  /** The member's own Safe, created now at the relayer's cost: where setups are free, it needs nothing first. */
  async function createNow() {
    const ok = await create.run(async (step, signal) => {
      await createSolo(app.env, admin, props.chain, props.safe, step, signal)
      return true
    })
    if (ok) setK((n) => n + 1)
  }

  useEffect(() => {
    let live = true
    setLoadError(null)
    ;(async () => {
      try {
        const av = await adminSafeView(app.env, admin, props.chain, props.safe)
        // kept for a token's page, whose Send is off the same way (#192): also where Home has moved
        // on before the read came back, as a token's page opened meanwhile takes it
        noteSend(admin, props.chain, props.safe, av)
        if (!live) return
        setAview(av)
        // a Safe still to be created has nothing at Safe's service
        if (av.toCreate) {
          setItems([])
          return
        }
        const q = await queue(app.env, admin, props.chain, props.safe, av.state.nonce)
        if (!live) return
        setItems(q.items)
        setAway(q.away)
        const ds = q.items.map((it) => it.decoding.decoded)
        want(ds.flatMap(tokensOf), ds.flatMap(allowedTokensOf))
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
  // a team Safe on each network it stands on, this one's from its state (lib/account-networks.ts):
  // kept for the switcher's row; where its signers differ, the warning under the tokens (Q63)
  const on: SafeOn[] = state && stands ? [{ chain: props.chain, threshold: state.threshold, owners: state.owners }, ...stands.on] : []
  const differ = on.length > 1 && signersDiffer(on)
  useEffect(() => {
    if (!stands || !state) return
    keepSafeNetworks(app.env.db, props.safe, [props.chain, ...stands.read], on).catch(() => {})
  }, [stands, state])
  const canSign = !!aview && whyNoSend(aview) === null
  // the member's own 1-of-1 Safe (lib/solo.ts) is their Winterlock Wallet
  const wallet = isSoloSafe(props.safe, getAddress(admin.owner))
  // its short layout (lib/wallet-view.ts): an L2's long text goes under Details. While the Safe is
  // being read, a wallet counts as one of one.
  const plain = plainWallet(wallet, state ? state.threshold : 1)
  // the free creation is the first step there: a transfer waits for it
  const createFirst = !!aview?.toCreate && !aview.problem && !!offer?.freeSetups
  const here = `/safe/${props.chain}/${props.safe}`
  const stateLine = state && !aview?.toCreate && (
    <p class="t-small" data-testid="safe-state">
      {state.threshold} of {state.owners.length} signers, next nonce <code>{state.nonce}</code>, Safe v{state.version}
    </p>
  )
  const relayerAway = away.some((a) => a.source === 'relayer')
  // Activity, as a round action (no row under the tokens): where Safe's Transaction Service keeps
  // something of the account's on any network it is on (lib/activity.ts, activityShown), this one
  // once the Safe is created, a team Safe's others, where it stands, the wallet's where it holds
  // something
  const hasActivity = activityShown(props.chain, !aview?.toCreate, others, wallet)
  // what it holds on every network it is on (#195), valued where there are prices: the balance in
  // dollars, its change, its 30 days; the tokens hidden and those that look like spam left out (#171)
  const assets = aview
    ? [
        ...countedAssets(aview.balance, usdc, offer?.usdc ?? null, held.main, held.choice),
        ...others.flatMap((n) => countedAssets(n.eth, n.usdc, n.usdcToken, n.held, { hidden: [...(n.hide ?? [])], shown: [] }).map((a) => ({ ...a, chain: n.chain }))),
      ]
    : []
  // without prices (a test network), the poster's ETH: on every network it is on
  const ethAll = aview ? others.reduce((sum, n) => sum + n.eth, aview.balance) : 0n
  const total = quotes ? totalOf(props.chain, assets, quotes) : null
  const change = quotes && range && total && total.usd > 0 ? rangeChangeOf(props.chain, assets, quotes, range) : null
  const ridge = quotes && range ? ridgeShape(rangeRidgeOf(props.chain, assets, quotes, range)) : null
  // the range on the change's line, with the balance in dollars: once the prices and the tokens held
  // are read, where they are worth something
  const ranged = !!aview && !!quotes && heldRead && !!range && !!total && total.usd > 0
  // a test network: its tokens have no price
  const noPrice = !c.mainnet && !pricedTokens(props.chain).length
  // #88: the entries this browser hides, while the app still judges them broken or forged; the list
  // waits for the kept hashes, so that a hidden entry doesn't flash up
  const split = items && hidden ? splitHidden(items, hidden) : null
  const listed = items && split ? (showHidden ? items : split.shown) : null
  const pending = split?.shown.length ?? 0
  // what waits here, for this browser's signer and on the others or to be sent, as Activity's To
  // sign and Waiting list it (lib/activity.ts, pendingGroups)
  const grouped = state ? pendingGroups(split?.shown ?? [], state.threshold, !!isOwner) : null
  const counts = { toSign: grouped?.toSign.length ?? 0, waiting: grouped?.waiting.length ?? pending }
  // what waits for this browser's signer: the count badge on Activity, on every network the account
  // is on (#195): this one's from Home's own read of its queue, the others' as the background last
  // counted them from theirs (waitsOnOthers)
  const toSign = counts.toSign + waitsOnOthers(waits, props.chain, props.safe)
  const show = waitShown(place)
  // the key tree shows on the home only while it runs low, or there is none
  const treeLow = !!aview && !aview.toCreate && !!aview.isOwner && !aview.problem && (!aview.tree || keysLow(aview.left, aview.capacity))
  // the key tree's line (#69, #70)
  const treeText = aview && aview.isOwner && !aview.problem && aview.tree ? TEXTS.keyTree(aview.left, aview.capacity, Math.max(aview.tree.start, aview.state.nonce), aview.tree.start + aview.capacity - 1, wallet, who) : null

  // its Details, on their own screen from the bar's menu, and in Home's page unseen
  const detailsId = plain ? 'wallet-details' : 'safe-details'
  const details = (
    <>
      <Addr label={TEXTS.addressLabel(safeName(wallet, props.safe, name), shownName(props.chain), wallet)} value={props.safe} testid="safe-address" full />
      {stateLine}
      {aview && !aview.toCreate && <SafeSettingsView chain={props.chain} safe={props.safe} read={settings} part="default" />}
      {plain && <L2Long chain={c} whose="wallet" />}
      {treeText && !treeLow && (
        <p class="t-small" data-testid="tree-state" data-left={aview?.left}>
          {treeText}
        </p>
      )}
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
                          {it.service.proposer.toLowerCase() === admin.owner.toLowerCase() ? (
                            // the member's own Winterlock signer: its picture at 24 px with the badge
                            // (design/components.css, 40)
                            <span class="addr-pic-inline">
                              <AddrPic address={admin.owner} hash />
                              you
                              <span class="sr-only">, {HASH_WORDS}</span>
                            </span>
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
            <button type="button" class="btn btn--primary" data-testid="new-transfer" disabled={!canSign} onClick={() => go(`${here}/send`)}>
              New transfer
            </button>
            <button type="button" class="btn btn--secondary" data-testid="refresh" onClick={() => setK(k + 1)}>
              Refresh
            </button>
          </div>
        </section>
      </Screen>
    )

  // what waits for signatures (design/components.css, 51), on top, after the round actions: a heading
  // over the count (PendingCount), then Review and its chevron
  const waitingBlock = showWaiting(pending, relayerAway) && (
    <section class="pending-block" aria-labelledby={pendingId} data-testid="pending-block">
      <h2 class="pending-block__head" id={pendingId}>
        {TEXTS.pendingHead}
      </h2>
      <ul class="list">
        <li>
          <a class="list-row list-row--link" href={`#${here}/waiting`} data-testid="go-waiting" data-count={pending}>
            <span class="list-row__main">
              <span class="pending-block__line">
                {pending > 0 && <PendingCount split={show.split} chips={look === 'chips'} {...counts} />}
                <span class="pending-block__review">
                  {TEXTS.review}
                  <Chevron />
                </span>
              </span>
              {relayerAway && <span class="list-row__meta">The relayer’s queue doesn’t answer.</span>}
            </span>
          </a>
        </li>
      </ul>
    </section>
  )
  // the home, as a wallet's: the balance as the poster over the horizon, its round actions, what
  // waits, the tokens, then only what needs doing; its rows in the bar's menu, its
  // address, threshold and modules on its Details screen
  return (
    <Screen title={safeName(wallet, props.safe, name)} testid="safe" switcher menu={menu}>
      <section class="poster" aria-label="Balance">
        {aview && quotes !== undefined && (!quotes || heldRead) ? (
          total ? (
            <DollarFigure usd={total.usd} left={total.left} />
          ) : (
            <PosterFigure value={ethAll} decimals={18} unit="ETH" testid="balance-figure" />
          )
        ) : (
          !loadError && <p class="poster__loading">Reading…</p>
        )}
        {noPrice ? (
          <p class="poster__sub" data-testid="no-price">
            {TEXTS.testnet}
          </p>
        ) : (
          range &&
          (change !== null || ranged) && <ChangeLine change={change} range={range} choose={ranged ? chooseRange : undefined} />
        )}
      </section>
      <Horizon points={ridge} range={range} />
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary={!createFirst} disabled={!canSign} onClick={() => go(`${here}/send`)} testid="new-transfer" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="go-receive" />
        {hasActivity && <RoundAction icon="activity" label="Activity" href={`#${here}/activity`} testid="activity-action" mark={show.badge && toSign > 0 && <WaitMark n={toSign} />} />}
      </div>
      {waitingBlock}
      {loadError && <p class="error">{loadError}</p>}
      {aview && <TokenList chain={props.chain} safe={props.safe} eth={aview.balance} usdc={usdc} usdcToken={offer?.usdc ?? null} held={held.main} other={held.other} hidden={held.hidden} hide={held.choice.hidden} read={heldRead} quotes={quotes} others={others} />}
      {aview && <HeldApart apart={apart} quotes={quotes} />}
      {differ && <SignersDiffer on={on} />}
      {aview && !aview.toCreate && <SafeSettingsView chain={props.chain} safe={props.safe} read={settings} undo={!!aview.tree && !aview.problem} part="rest" />}
      {!plain && <L2Long chain={c} whose={wallet ? 'wallet' : 'safe'} />}
      {aview?.toCreate && (
        <Panel title={TEXTS.toCreate} tone={aview.problem ? 'danger' : 'plain'} testid="to-create">
          {aview.phonePrepared && !aview.problem && (
            <p class="okline" data-testid="phone-prepared">
              {TEXTS.phonePrepared}
            </p>
          )}
          {aview.problem ? (
            <p class="error" data-testid="chain-problem">
              {aview.problem}
            </p>
          ) : offer?.freeSetups ? (
            <>
              <p data-testid="create-free">
                <Term tip={`${TEXTS.receivesNow(c.name)} ${TEXTS.createFree(c.name, offer.grantUsdc ? fmtBalance(offer.grantUsdc, 6) : null)}`}>{TEXTS.createdWith}</Term>
              </p>
              <ErrorLine error={create.error} />
              {create.busy ? (
                <Progress step={create.step} started={create.started} />
              ) : (
                <button class="btn btn--primary" type="button" data-testid="create-now" onClick={createNow}>
                  Create it now
                </button>
              )}
            </>
          ) : (
            <p>
              <Term tip={`${TEXTS.receivesNow(c.name)} ${TEXTS.createsOnFirst}`}>{TEXTS.createdWith}</Term>
            </p>
          )}
          <L2Short chain={c} whose="wallet" />
        </Panel>
      )}
      {state && !isOwner && (
        <Panel title={SEND_OFF.notSigner} tone="warn" testid="not-owner">
          <p>
            Your Winterlock signer isn’t <Term tip={TEXTS.addHow(!!c.safeApp)}>a signer of this Safe</Term> yet. Send its address to one of its signers.
          </p>
          <Addr value={admin.owner} full own />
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
      {aview && !aview.toCreate && aview.isOwner && aview.problem && (
        <Panel title={SEND_OFF.unavailable} tone="danger" testid="tree-panel">
          <p data-testid="chain-problem">{aview.problem}</p>
          {aview.catchUpOnly && (
            <p>
              <a href="#/owner" data-testid="go-catch-up">
                Review pending admin operations
              </a>{' '}
              and choose “Send them now” on {c.name}.
            </p>
          )}
          {aview.behind && !aview.catchUpOnly && (
            <p>
              <a href={`#/join/${props.safe}/${props.chain}`} data-testid="go-join-safe">
                {wallet ? TEXTS.setUp(who) : 'Join the Safe'}
              </a>. The relayer includes the pending admin operations in the setup.
            </p>
          )}
        </Panel>
      )}
      <DeviceBudget budget={budget} slot={admin.slot} />
      {aview?.tree && aview.left > 0 && <CurrentNonce tree={aview.tree} nonce={aview.state.nonce} refresh={k} />}
      {treeLow && (
        <Panel title={!aview.tree ? SEND_OFF.noKeys : aview.left ? 'Payment keys running low' : SEND_OFF.exhausted} tone="warn" testid="tree-panel">
          {aview.tree ? (
            <>
              <p data-testid="tree-state" data-left={aview.left}>
                <Term tip={treeText}>{aview.left} of {aview.capacity} nonces left</Term> for {who} on {wallet ? 'your wallet' : 'this Safe'}.
              </p>
              <PaymentKeys budget={budget} key={aview.tree.id} tree={aview.tree} left={aview.left} refresh={() => setK((n) => n + 1)} />
            </>
          ) : (
            <>
              <p data-testid="tree-state" data-left="0">
                {holder} has no <Term tip={TEXTS.keyTreeTip(who)}>key tree</Term> for {wallet ? 'your wallet' : 'this Safe'} yet.
              </p>
              <a href={`#/join/${props.safe}/${props.chain}`} data-testid="go-join-safe">
                {wallet ? TEXTS.setUp(who) : 'Join the Safe'}
              </a>
            </>
          )}
        </Panel>
      )}
      {!aview?.toCreate && !c.safeApp && !wallet && <NoSafeApp chain={c} />}
      {/* Details' lines in the page, unseen, as the closed fold kept them: the browser checks read
          the account's address, state and key tree from its home (#149) */}
      <div hidden data-testid={detailsId}>
        {details}
      </div>
    </Screen>
  )
}

/** A poster figure's text, its decimals muted where the whole part carries the amount: a plain
 * number of 1 or more. Under 1 the decimals are the amount, so they keep the figure's ink, as
 * "< 0.00001" and compact notation ("1.23B") do. */
function mutedDecimals(text: string) {
  const [whole, decimals] = text.split('.')
  if (!/^[\d,]+\.\d+$/.test(text) || whole === '0') return text
  return (
    <>
      {whole}
      <span class="poster__decimals">.{decimals}</span>
    </>
  )
}

/** A poster figure's contents: as shown, and where that isn't the exact amount, `exact` for a
 * screen reader in its place. */
function said(figure: ComponentChildren, rounded: boolean, exact: string) {
  if (!rounded) return figure
  return (
    <>
      <span aria-hidden="true">{figure}</span>
      <span class="sr-only">{exact}</span>
    </>
  )
}

/** An amount on the poster (lib/poster-figure.ts, amountFigure): rounded down, at most six decimals,
 * then the unit, on one line in the 320 px side panel: at 72, 48 or 24 px, the largest it fits, and
 * past that in compact notation from a billion ("1.23B SHIB"), a symbol too long cut. Below
 * 0.00001 it shows "< 0.00001" (#199). Exact in its title, and where the figure isn't exact, a
 * screen reader reads the exact amount in its place. Home's balance in ETH, and the amount held on
 * a token's page. */
export function PosterFigure(props: { value: bigint; decimals: number; unit: string; testid: string }) {
  const attrs = amountAttrs(props.value, props.decimals, props.unit)
  const fit = amountFigure(props.value, props.decimals, props.unit)
  const figure = (
    <>
      {mutedDecimals(fit.text)} <span class="poster__unit">{fit.unit}</span>
    </>
  )
  return (
    <p class={fit.cls} data-testid={props.testid} {...attrs}>
      {said(figure, fit.rounded, attrs.title)}
    </p>
  )
}

/** The balance in dollars on the poster (lib/poster-figure.ts, usdFigure): the total of the tokens
 * with a price, its sign before it at half its size, the cents muted where the dollars carry the
 * amount; from $1,000,000 up no cents, and on one line as an amount held is ("$1.23B" past the
 * smallest size's room). Where the figure isn't exact, the exact one in its title and for a screen
 * reader. No tip (Max, 14 Dec): the tokens it leaves out are in data-left, and each says it has no
 * price on its page. */
export function DollarFigure(props: { usd: number; left: string[] }) {
  const exact = usdText(props.usd)
  const fit = usdFigure(props.usd, exact)
  const figure = (
    <>
      <span class="poster__sign">$</span>
      {mutedDecimals(fit.text)}
    </>
  )
  return (
    <p class={fit.cls} data-testid="balance-figure" data-usd={props.usd.toFixed(2)} data-left={props.left.join(' ') || undefined} title={fit.rounded ? `$${exact}` : undefined}>
      {said(figure, fit.rounded, `$${exact}`)}
    </p>
  )
}

/** The horizon under the poster (design/components.css, 30): the alpenglow cut by the ridge, the
 * balance over the range (lib/prices.ts, ridgeShape: x in % of the line's box, y in % of the
 * band), the sky clipped to it and the ridge drawn as a line ending in a dot; flat, where the
 * gradient reaches dusk, with no line and no dot, where there are no `points`. The line draws in
 * again when the `range` changes. `token`: a token's price on its page, on the token's band in the
 * alpenglow's duotone (47). `label`: a drawn ridge's words, an image's name for a screen reader and
 * its tip, where the band's scale needs saying (47: "Range $0.9997 to $1.0001"). */
export function Horizon(props: { points: { x: number; y: number }[] | null; range?: Range; token?: boolean; label?: string }) {
  const pts = props.points
  const r = props.range
  const cls = props.token ? 'horizon horizon--token stratum--bleed' : 'horizon stratum--bleed'
  if (!pts)
    return (
      <div class={cls} data-testid="horizon" data-ridge="flat" data-range={r}>
        <div class="horizon__sky" aria-hidden="true" />
      </div>
    )
  const end = pts[pts.length - 1]
  const at = (x: number) => (x === 0 ? '0' : `calc((100% - var(--space-6)) * ${Number((x / 100).toFixed(4))})`)
  const sky = ['0 0', '100% 0', `100% ${end.y}%`, `calc(100% - var(--space-6)) ${end.y}%`, ...pts.slice(0, -1).reverse().map((p) => `${at(p.x)} ${p.y}%`)].join(', ')
  return (
    <div class={cls} data-testid="horizon" data-ridge="drawn" data-points={pts.length} data-range={r} role={props.label ? 'img' : undefined} aria-label={props.label} title={props.label}>
      <div class="horizon__sky" aria-hidden="true" style={{ clipPath: `polygon(${sky})` }} />
      <div class="horizon__line" aria-hidden="true" key={r}>
        <svg viewBox="0 0 100 100" preserveAspectRatio="none" focusable="false">
          <polyline class="horizon__ridge" points={pts.map((p) => `${p.x},${p.y}`).join(' ')} />
        </svg>
        <svg class="horizon__end" viewBox="0 0 12 12" style={{ top: `${end.y}%` }} focusable="false">
          <circle class="horizon__ring" cx="6" cy="6" r="6" />
          <circle class="horizon__dot" cx="6" cy="6" r="4" />
        </svg>
      </div>
    </div>
  )
}

/** The line under the balance in dollars (design/components.css, 30 and 46): the balance's change
 * over `range`, no tip, and with `choose` the range to choose there, in the change's words,
 * underlined, a button that steps to the next (RangeCycle); without `choose`, the range's words
 * after the change. `change` null: the range alone. */
export function ChangeLine(props: { change: number | null; range: Range; choose?: (r: Range) => void }) {
  const { change, range, choose } = props
  const figure = change !== null && <Change pct={change} testid="balance-change" after={choose ? undefined : TEXTS.changeAfter(range)} />
  if (!choose)
    return (
      <p class="poster__sub" data-range={range}>
        {figure}
      </p>
    )
  return (
    <div class="poster__sub" data-range={range}>
      {figure}
      {figure && <span aria-hidden="true"> · </span>}
      <RangeCycle value={range} change={change} choose={choose} />
    </div>
  )
}

/** The range in the change's words that steps on (design/components.css, 46): its words
 * underlined, a button whose name says the span it shows and what a click does; each click, Enter
 * or Space chooses the next range (lib/prices.ts, nextRange), and once it has, a polite live
 * region says the range and its `change`. Home's change line and a token's price line (47). */
export function RangeCycle(props: { value: Range; change: number | null; choose: (r: Range) => void }) {
  const [stepped, setStepped] = useState(false)
  return (
    <>
      <button
        type="button"
        class="range-cycle"
        data-testid="range-cycle"
        data-range={props.value}
        onClick={() => {
          setStepped(true)
          props.choose(nextRange(props.value))
        }}
      >
        {RANGE_WORDS[props.value]}
        <span class="sr-only">{TEXTS.rangeCycle(props.value)}</span>
      </button>
      <span class="sr-only" aria-live="polite" data-testid="range-now">
        {stepped ? TEXTS.rangeNow(props.value, props.change) : ''}
      </span>
    </>
  )
}

/** A team Safe whose signers or threshold differ between the networks it stands on (`on`; #195,
 * Max's Q63): each network's Safe is a contract of its own, and a change made on one isn't made on
 * the others. Each network's logo and name, and its threshold and signers; their detail on that
 * network's own screens (Signers and threshold). */
function SignersDiffer(props: { on: SafeOn[] }) {
  return (
    <Panel title={TEXTS.differTitle} tone="warn" testid="signers-differ">
      <p>{TEXTS.differ}</p>
      <dl class="kv">
        {props.on.map((s) => (
          <div class="kv__row" key={s.chain} data-chain={s.chain} data-testid="signers-on">
            <dt>
              <span class="net-line">
                <NetworkMark chain={s.chain} />
                {shownName(s.chain)}
              </span>
            </dt>
            <dd>{TEXTS.differOn(s.threshold, s.owners.length)}</dd>
          </div>
        ))}
      </dl>
    </Panel>
  )
}

/** The count on Home's block of what waits (design/components.css, 51): every entry together in the
 * pending chip, "3 waiting"; or, said apart (`split`, lib/activity.ts, waitShown; Q126), what waits
 * for this browser's signer and what waits on the others or to be sent, "2 to sign · 1 waiting", in
 * amber where something waits for the signer (.pending-block__sign), else in the pending chip; or,
 * with `chips` (Q135), a chip for each where there is some, "2 to sign" in amber and "1 waiting" in
 * the pending chip, a space between them for a screen reader. */
export function PendingCount(props: { split: boolean; chips?: boolean; toSign: number; waiting: number }) {
  const data = { 'data-testid': 'pending-count', 'data-to-sign': props.toSign, 'data-waiting': props.waiting }
  if (props.split && props.chips)
    return (
      <span class="pending-block__counts" {...data}>
        {props.toSign > 0 && <CountChip amber words={pendingWords({ toSign: props.toSign, waiting: 0 })} />}
        {props.toSign > 0 && props.waiting > 0 && ' '}
        {props.waiting > 0 && <CountChip words={pendingWords({ toSign: 0, waiting: props.waiting })} />}
      </span>
    )
  return <CountChip amber={props.split && props.toSign > 0} words={props.split ? pendingWords(props) : TEXTS.waiting(props.toSign + props.waiting)} data={data} />
}

/** A count in a chip: amber where something waits for the signer, else the pending chip. */
function CountChip(props: { amber?: boolean; words: string; data?: Record<string, string | number> }) {
  return (
    <span class={props.amber ? 'state-mark state-mark--chip pending-block__sign' : 'state-mark state-mark--pending state-mark--chip'} {...props.data}>
      <Glyph id="state-part" />
      {props.words}
    </span>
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

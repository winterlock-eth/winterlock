import { type SafeView, safeView } from '../lib/safe-view'
// A Safe's home: its balances and what needs the member, its address, threshold and modules on its
// Details screen, the rows of each in the bar's menu. A transaction of the queue is on its own
// screen (transaction.tsx), and so are a new transfer (send.tsx) and the Safe's owners and threshold
// (owners.tsx).

import { type ComponentChildren, Fragment, createContext } from 'preact'
import { useContext, useEffect, useId, useRef, useState } from 'preact/hooks'
import { type Address, getAddress, isAddressEqual } from 'viem'
import { chooseSafe } from '../lib/current'
import { cameFrom } from '../lib/came-from'
import { short } from '../lib/chain'
import { exposureStatus } from '../lib/exposure'
import { useApp } from '../app'
import { TRIES } from '../tries'
import { paysRelayer } from '../lib/safe-quote'
import { type Sorted, noteTokens, sortedHoldings } from '../lib/held-tokens'
import { NO_CHOICE, countedAssets } from '../lib/hidden-tokens'
import { type SafeOn, buildNetworks, byStanding, keepSafeNetworks, keptSafeNetworks, namesOf, readCtx, safeOn, safeReads, shownName, signersDiffer } from '../lib/account-networks'
import { chainOffer } from '../lib/relayer'
import { type Quotes, type Range, RANGES, changeText, nextRange, pricedTokens, putRange, quotesFor, rangeChangeOf, rangeRidgeOf, rangeSetting, ridgeShape, totalOf, usdText } from '../lib/prices'
import { Change, HeldApart, type Holdings, type Marker, TokenList, TokenRowsReading, holdsApart, marked } from './safe-shared'
import { fromEndpoint } from '../lib/rpc-errors'
import { chainById } from '../lib/chains'
import { isSoloSafe } from '../lib/solo'
import { type QueueItem, queue } from '../lib/flows'
import { type Away, isQueueCancel } from '../lib/queues'
import { SAFE_ABI, type Decoded, allowedTokensOf, tokensOf } from '../lib/safe'
import { Addr, AddrFull, AddrPic, BAR_TEXTS, Chevron, Glyph, type MenuAction, NetworkMark, Panel, PicAddr, RoundAction, Screen, Term, go, homeSection, icon } from '../ui'
import { amountAttrs } from '../lib/amounts'
import { amountFigure, usdFigure } from '../lib/poster-figure'
import { SafeSettingsView, useSafeSettings } from './guards'
import { pendingAcross, plainWallet, safeName, showWaiting } from '../lib/wallet-view'
import { type ListedCounts, countingAt, splitCancelApprovals, hideable, listedCounts, listedHash, splitHidden } from '../lib/queue-view'
import { hiddenHashes, hideEntry, unhideEntry } from '../lib/queue-hidden'
import { Describe, FieldsDiffer, NotAtService, QueuesAway, useChainOffer, useSafeService, useTokens } from './safe-shared'
import type { Tokens } from './approvals'
import { cachedTerms, relayerUrl } from '../lib/relayer'
import { L2Long, NoSafeApp } from './l2'
import { ASK_TEAM_TEXTS, AskTeam } from './ask-team'
import { useJoinedSafes, useWaitsForYou, watchesOnly } from './switcher'
import { Away as AwayLines, usePartyNames } from './activity'
import { TEXTS as MENU, waitsIn } from '../lib/account-menu'
import { txPage } from '../lib/send-routes'
import { activityShown, pendingGroups, pendingWords } from '../lib/activity'
import { keepKnown, knownKey, lastKnown } from '../lib/last-known'

/** Each range's words, on the range's button and after the change (#178). */
const RANGE_WORDS: Record<Range, string> = { '24h': '24h', '1w': '1W', '1m': '1M' }
/** The span each range covers, in words, as the range's name and its live region say it. */
const RANGE_SPAN: Record<Range, string> = { '24h': '24 hours', '1w': '7 days', '1m': '30 days' }

/** The sentences this file adds or changes (#69, #70, #75, #88), in one place for the wording read. */
const TEXTS = {
  /** the wallet's Details, under its address: the signer's, and what it is for */
  signerLabel: 'Your Winterlock signer',
  signerFor: 'It signs for your wallet. To sign for another Safe too, give this address to one of its signers.',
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
  unchecked: (n: number) => (n === 1 ? 'The queue lists a signature for it that your RPC endpoint couldn’t check.' : `The queue lists ${n} signatures for it that your RPC endpoint couldn’t check.`),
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
  review: 'Review',
  /** while the poster's values are read, said once for a screen reader (design/components.css, 59) */
  reading: 'Reading…',
  /** in the place of the line under the balance, where a network it counts couldn't be read again and
   * its last amounts still show (data-testid="balance-old"): `names`, those networks where others
   * are current; `at`, when they were read (readAt), null where they were at different times */
  old: (names: string | null, at: string | null) => `Not up to date${names ? `: ${names}` : ''}${at ? `${names ? '' : ':'} read ${at}` : ''}.`,
  /** a line for those networks, over Try again (data-testid="home-away") */
  oldFrom: (names: string, n: number, at: string) => `${names} couldn’t be read. ${n > 1 ? 'Their' : 'Its'} amounts are from ${at.replace(/^(at|on) /, '')}.`,
  /** the same line for networks that never answered here, whose amounts Home doesn't know (#385); and
   * for Home's own, where its ETH came with the Safe and its tokens didn't */
  notIn: (names: string, n: number) => `${names} couldn’t be read. ${n > 1 ? 'Their' : 'Its'} amounts aren’t in the total.`,
  tokensNotIn: (name: string) => `Your tokens on ${name} couldn’t be read. They aren’t in the total.`,
  /** on the waiting screen, on an entry that waits for this browser's signer: the dot's words for a
   * screen reader (Q148); on one that waits on the other signers, its chip (Q157) */
  yours: 'Your signature',
  waitingTag: 'waiting',
  /** a team Safe whose signers or threshold differ between the networks it is on (#195, Max's Q63;
   * data-testid="signers-differ"): the warning's title, its line, and each network's */
  differTitle: 'Signers differ between networks',
  differ: 'This Safe has its own signers and threshold on each network. A change made on one network isn’t made on the others.',
  differOn: (threshold: number, signers: number) => `${threshold} of ${signers} signers`,
}

/** A payment that waits outside the Safe's queue: the flat wallet's pending payment, or the play
 * page's sent when gas is low. Home's block counts it with what waits in the queue, and the waiting
 * screen lists it as the queue's entries are (Describe): `d`, what it does, a transfer, a site's call
 * or a cancellation; `tokens`, the symbol and decimals of a token it sends; `href`, its own screen,
 * where it is checked and cancelled. */
export interface OwnWaiting {
  chain: number
  safe: Address
  nonce: bigint
  d: Decoded
  tokens?: Tokens
  href: string
}

/** What waits outside the Safe's queue, as the host reads it (OwnWaiting): none where it gives none. */
export const OwnWaitingContext = createContext<(db: IDBDatabase) => Promise<OwnWaiting[]>>(async () => [])

/** A count the host raises where what Home shows changed outside it, as when a site's request ended
 * in the wallet (wallet-shell.tsx, #324): Home reads everything again with each rise. */
export const ReadAgainContext = createContext(0)

/** How often a screen with something in its Safe's queue reads the Safe's nonce again. */
const NONCE_POLL_MS = 20_000

/** Where the host has a transaction's screen (screens/transaction.tsx) for Review to open, and a
 * Safe's Activity: null, on every network, as the play page has, Activity where Safe's service gives
 * one (activityShown); else on that network only, as the wallet has on its own, its Activity read
 * from the chain, so on every network it works on (screens/wallet-shell.tsx, walletRoutes; #347). */
export const TxPagesContext = createContext<number | null>(null)

/** What a network's read gave Home: the account's holdings there and the relayer's USDC; on another
 * network than Home's, the Safe read standing there; and when. */
interface NetRead {
  chain: number
  h: Sorted
  usdcToken: Address | null
  on: SafeOn | null
  at: number
}

/** When something was last read, and whether reading it again failed since, so it may be old. */
interface LastRead {
  at: number
  failed: boolean
}
const failedAgain = (r: LastRead | null) => r && { ...r, failed: true }

/** When a value was read, for a line that says it is old: "at 14:05", or "on 20 Dec at 14:05". */
export function readAt(at: number, now = Date.now()): string {
  const d = new Date(at)
  const time = d.toLocaleTimeString([], { hour: '2-digit', minute: '2-digit' })
  return d.toDateString() === new Date(now).toDateString() ? `at ${time}` : `on ${d.toLocaleDateString([], { day: 'numeric', month: 'short' })} at ${time}`
}

const NO_HOLDINGS: Sorted = { main: [], hidden: [], other: [], choice: NO_CHOICE }

/** What Home last read of a Safe on a network for a signer (lib/last-known.ts): shown at once on the
 * way back to it, and read again behind it (design/components.css, 59, the quiet refresh). */
interface HomeKnown {
  aview: SafeView
  viewRead: LastRead | null
  items: QueueItem[]
  queueRead: LastRead | null
  hidden: Set<string>
  away: Away[]
  own: OwnWaiting[]
  usdcToken: Address | null
  reads: NetRead[]
  unread: number[]
  quotes: Quotes | null
  range: Range | undefined
}

/** A Safe's screen, at the top of the app: the home shows the chosen Safe here, and opening a Safe
 * chooses it (lib/current.ts). `view`: what waits for signatures, or its Details, on a screen of
 * its own. `home`: on the waiting screen, the network of the Home whose Review opened it, where that
 * is another; its way back, and its transactions' (screens/transaction.tsx), lead to that Home. */
export function SafeScreen(props: { chain: number; safe: Address; view?: 'home' | 'waiting' | 'details'; home?: number }) {
  const app = useApp()
  const account = app.safeAccount!
  useEffect(() => {
    chooseSafe(app.env.db, props.chain, props.safe).catch(() => {})
  }, [])
  // the name the member gave it in the switcher, in its title and address label (#145)
  const inList = useJoinedSafes()?.find((s) => s.chain === props.chain && isAddressEqual(s.safe, props.safe))
  const name = inList?.name
  // the names over the recipients the waiting screen lists, on this network, as Activity names a
  // party but for ENS names, which a list doesn't read (#283; screens/activity.tsx, usePartyNames),
  // read once for the screen
  const nameOf = usePartyNames(props.chain, [])
  const names = (a: Address) => nameOf(a, props.chain)
  // Home's last-known values of this Safe on this network for this signer, where it read them
  // before in this page (HomeKnown): shown at once, as content, and read again behind them
  const homeView = !props.view || props.view === 'home'
  const known = knownKey('home', props.chain, props.safe, account.owner)
  const [last] = useState(() => (homeView ? lastKnown<HomeKnown>(known) : undefined))
  const [aview, setAview] = useState<SafeView | null>(last?.aview ?? null)
  const [items, setItems] = useState<QueueItem[] | null>(last?.items ?? null)
  const [viewRead, setViewRead] = useState<LastRead | null>(last?.viewRead ?? null)
  const [queueRead, setQueueRead] = useState<LastRead | null>(last?.queueRead ?? null)
  // #88: the entries this browser hides (lib/queue-hidden.ts), and whether they are shown for now
  const [hidden, setHidden] = useState<Set<string> | null>(last?.hidden ?? null)
  const [showHidden, setShowHidden] = useState(false)
  const [away, setAway] = useState<Away[]>(last?.away ?? [])
  const [loadError, setLoadError] = useState<string | null>(null)
  const [k, setK] = useState(0)
  // the reads under way whose values the screen shows: while any is, over values already shown, the
  // refresh line along the horizon's top edge (design/components.css, 59)
  const [inFlight, setInFlight] = useState(0)
  function tracked<T>(p: Promise<T>): Promise<T> {
    setInFlight((n) => n + 1)
    return p.finally(() => setInFlight((n) => n - 1))
  }
  // each figure as it last showed, and how often it changed since (Marker): a figure that changes
  // is marked once as it does, the rest stay still (design/components.css, 50 and 59); not on the
  // first read, while each network's amounts come in
  const firstRead = useRef(!last)
  const figures = useRef(new Map<string, { text: string; n: number }>())
  const mark: Marker = (key, text) => {
    const was = figures.current.get(key)
    const n = was ? was.n + (was.text === text || firstRead.current ? 0 : 1) : 0
    figures.current.set(key, { text, n })
    return n
  }
  // the host's count (ReadAgainContext): each rise after the first read is one more read
  const again = useContext(ReadAgainContext)
  const seen = useRef(again)
  useEffect(() => {
    if (seen.current === again) return
    seen.current = again
    setK((n) => n + 1)
  }, [again])
  const pendingId = useId()
  // what waits for the signer in each account, as the background last counted it for the count badge
  // (lib/waiting-badge.ts, waitingForYou): no request to a queue, read again with the rest
  const waits = useWaitsForYou(k)
  // what waits outside its queue (OwnWaiting), read again with the rest
  const readOwn = useContext(OwnWaitingContext)
  const [own, setOwn] = useState<OwnWaiting[]>(() => last?.own ?? lastKnown<OwnWaiting[]>(knownKey('own', props.chain, props.safe, account.owner)) ?? [])
  const txOn = useContext(TxPagesContext)
  const txPages = txOn === null || txOn === props.chain
  useEffect(() => {
    let live = true
    readOwn(app.env.db).then(
      (l) => {
        if (!live) return
        const here = l.filter((w) => w.chain === props.chain && isAddressEqual(w.safe, props.safe))
        setOwn(here)
        // the tokens a site's call deals with, read as the queue's are
        want(here.flatMap((w) => tokensOf(w.d)), here.flatMap((w) => allowedTokensOf(w.d)))
      },
      () => {},
    )
    return () => {
      live = false
    }
  }, [k, readOwn])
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
  // its USDC as Home last read it, until the offer is read again
  const usdcToken = offer === undefined ? (last?.usdcToken ?? null) : (offer?.usdc ?? null)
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
  // what each network last gave (NetRead), shown as each comes, Home's own and the others it is on
  // (lib/account-networks.ts, #195): its other tokens (lib/held-tokens.ts), those in its list, those
  // hidden and those that look like spam (lib/hidden-tokens.ts, #171); and the networks that couldn't
  // be read since: what they last gave stays, and Home says it is old
  const [reads, setReads] = useState<NetRead[]>(last?.reads ?? [])
  const [unread, setUnread] = useState<number[]>(last?.unread ?? [])
  const wallet = isSoloSafe(props.safe, getAddress(account.owner))
  const ownRead = reads.find((r) => r.chain === props.chain)
  const held = ownRead?.h ?? NO_HOLDINGS
  const usdc = ownRead?.h.usdc ?? null
  const holdings = (r: NetRead): Holdings => ({ chain: r.chain, eth: r.h.eth ?? 0n, usdc: r.h.usdc ?? null, usdcToken: r.usdcToken, held: r.h.main, other: r.h.other, hidden: r.h.hidden, hide: r.h.choice.hidden })
  // the wallet on each network the build uses, a team Safe on each where it stands (#195); what a
  // team Safe's address holds where none stands listed apart, never counted (#200)
  const there = byStanding(buildNetworks().flatMap((n) => reads.filter((r) => r.chain === n && n !== props.chain)), wallet, (r) => holdsApart(holdings(r)))
  const others = there.on.map(holdings)
  const apart = there.apart.map(holdings)
  // whether they have been read once: the balance in dollars waits for them, so it doesn't change as they come in
  const [heldRead, setHeldRead] = useState(!!last)
  useEffect(() => {
    firstRead.current = !heldRead
  }, [heldRead])
  // how often every network's read has ended
  const [ended, setEnded] = useState(0)
  // the prices (lib/prices.ts): undefined while they are read, null where there are none
  const [quotes, setQuotes] = useState<Quotes | null | undefined>(last ? last.quotes : pricedTokens(props.chain).length ? undefined : null)
  // the range the change and the ridge are over (#178), kept per browser: undefined while it is read
  const [range, setRange] = useState<Range | undefined>(last?.range)
  // its modules, guard and fallback handler, read again with the rest
  const settings = useSafeSettings(props.chain, props.safe, k)

  useEffect(() => {
    if (offer === undefined) return
    let live = true
    void tracked((async () => {
      // one read on each network (#195): the known tokens include those the chain prices
      // (lib/held-tokens.ts, knownTokensIn); the relayer's USDC there is read in the same call, and
      // shown on its own; on another network, a team Safe's threshold and signers in the same read
      // (lib/account-networks.ts, safeReads), and its balances there wherever it stands or not: where
      // none stands they are listed apart (byStanding, #200). Each shows as it comes. A network that
      // doesn't answer keeps what it last gave (`unread`); of one that never answered a line says so.
      const nets = [props.chain, ...buildNetworks().filter((c) => c !== props.chain)]
      await Promise.all(
        nets.map(async (chain) => {
          try {
            const ctx = await readCtx(app.env.db, chain)
            const usdcToken = chain === props.chain ? (offer?.usdc ?? null) : await chainOffer(app.env.db, chain).then((o) => o.usdc, () => null)
            const also = !wallet && chain !== props.chain ? safeReads(ctx, props.safe) : []
            const h = await sortedHoldings(app.env.db, ctx, props.safe, [], usdcToken, also)
            // an endpoint that is down gives no ETH and no tokens, not an error (balancesOf)
            const none = !h.usdc && !h.main.length && !h.other.length && !h.hidden.length
            if (h.eth == null && (none || reads.some((r) => r.chain === chain))) throw new Error('not read')
            if (!live) return
            setReads((had) => [...had.filter((r) => r.chain !== chain), { chain, h, usdcToken, on: also.length ? safeOn(chain, h.also ?? []) : null, at: Date.now() }])
            setUnread((had) => had.filter((n) => n !== chain))
          } catch {
            if (live) setUnread((had) => [...had.filter((n) => n !== chain), chain])
          }
        }),
      )
      if (!live) return
      setEnded((n) => n + 1)
      setHeldRead(true)
    })())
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
    tracked(quotesFor(app.env.db, props.chain)).then(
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
    void tracked((async () => {
      let viewed = false
      try {
        const av = await safeView(app.env, account, props.chain, props.safe)
        if (!live) return
        viewed = true
        setAview(av)
        setViewRead({ at: Date.now(), failed: false })
        // a Safe still to be created has nothing at Safe's service
        if (av.toCreate) {
          setItems([])
          setQueueRead({ at: Date.now(), failed: false })
          return
        }
        const q = await queue(app.env, account, props.chain, props.safe, av.state.nonce)
        if (!live) return
        setItems(q.items)
        setAway(q.away)
        setQueueRead({ at: Date.now(), failed: false })
        const ds = q.items.map((it) => it.decoding.decoded)
        want(ds.flatMap(tokensOf), ds.flatMap(allowedTokensOf))
        // the tokens its queue deals with (lib/held-tokens.ts)
        noteTokens(app.env.db, props.chain, props.safe, q.items.flatMap((it) => tokensOf(it.decoding.decoded))).catch(() => {})
      } catch (e) {
        if (!live) return
        if (!viewed) setViewRead(failedAgain)
        setQueueRead(failedAgain)
        // an endpoint's failure over a balance shown: Home says it is old instead (`old`)
        if (viewed || !aview || !homeView || !fromEndpoint(e)) setLoadError(short(e))
      }
    })())
    return () => {
      live = false
    }
  }, [k])

  // what Home read, kept for the way back to it (HomeKnown), once all of it is read
  useEffect(() => {
    if (!homeView || !aview || !items || !hidden || !heldRead || quotes === undefined) return
    keepKnown<HomeKnown>(known, { aview, viewRead, items, queueRead, hidden, away, own, usdcToken, reads, unread, quotes, range })
  }, [aview, viewRead, items, queueRead, hidden, away, own, usdcToken, reads, unread, heldRead, quotes, range])

  // a Safe still to be created: read again every 15 seconds, so that funds sent to it show
  useEffect(() => {
    if (!aview?.toCreate) return
    const t = setTimeout(() => setK((n) => n + 1), 15_000)
    return () => clearTimeout(t)
  }, [aview])

  // while something waits in the queue of a screen left open: read again once the Safe's nonce moved,
  // so a transaction that went through waits no more
  const nonce = aview?.state.nonce
  const waitsOn = !!items?.length && nonce !== undefined
  useEffect(() => {
    if (!waitsOn) return
    const t = setInterval(() => {
      if (document.visibilityState !== 'visible') return
      readCtx(app.env.db, props.chain)
        .then((ctx) => ctx.client.readContract({ address: props.safe, abi: SAFE_ABI, functionName: 'nonce' }))
        .then((n) => Number(n) !== nonce && setK((x) => x + 1), () => {})
    }, NONCE_POLL_MS)
    return () => clearInterval(t)
  }, [waitsOn, nonce])

  const state = aview?.state
  const isOwner = aview?.isOwner
  // a Safe the member only watches (Max, 23 Dec, Q393): Send opens "Ask your team to add you", never a
  // payment (AskTeam). Until its signers are read, as they were last read here
  const [keptWatched, setKeptWatched] = useState(false)
  useEffect(() => {
    if (wallet || !homeView) return
    keptSafeNetworks(app.env.db, props.safe).then((on) => setKeptWatched(watchesOnly(on.filter((s) => s.chain === props.chain), account.owner)))
  }, [])
  const watching = state ? !isOwner : keptWatched
  const [asking, setAsking] = useState(false)
  const ask = () => setAsking(true)
  // a team Safe on each network it stands on, this one's from its state (lib/account-networks.ts):
  // kept for the switcher's row; where its signers differ, the warning under the tokens (Q63)
  const on: SafeOn[] = state && !wallet && heldRead ? [{ chain: props.chain, threshold: state.threshold, owners: state.owners }, ...there.on.flatMap((r) => (r.on ? [r.on] : []))] : []
  const differ = on.length > 1 && signersDiffer(on)
  useEffect(() => {
    if (!ended || wallet || !state) return
    const answered = [props.chain, ...reads.map((r) => r.chain).filter((n) => n !== props.chain && !unread.includes(n))]
    keepSafeNetworks(app.env.db, props.safe, answered, on.filter((s) => answered.includes(s.chain))).catch(() => {})
  }, [ended, state])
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
  // Activity, as a round action (no row under the tokens): where Safe's Transaction Service keeps
  // something of the account's on any network it is on (lib/activity.ts, activityShown), this one
  // once the Safe is created, a team Safe's others, where it stands, the wallet's where it holds
  // something; in the wallet, on its own network (TxPagesContext)
  const hasActivity = txOn === null ? activityShown(props.chain, !aview?.toCreate, others, wallet) : txPages
  // what it holds on every network it is on (#195), valued where there are prices: the balance in
  // dollars, its change, its 30 days; the tokens hidden and those that look like spam left out (#171)
  const assets = aview
    ? [
        ...countedAssets(aview.balance, usdc, usdcToken, held.main, held.choice),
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
  const queued = split?.shown.length ?? 0
  const pending = queued + own.length
  // what waits here, for this browser's signer and on the others or to be sent, as Activity's To
  // sign and Waiting list it (lib/activity.ts, pendingGroups), and what waits outside the queue
  const grouped = state ? pendingGroups(split?.shown ?? [], state.threshold, !!isOwner) : null
  const counts = { toSign: grouped?.toSign.length ?? 0, waiting: (grouped?.waiting.length ?? queued) + own.length }
  // Home's block on every network the account is on (#195): this one's counts from Home's own read
  // of its queue; on the others, what waits for the signer as the count badge counts it, with no
  // read of their queues here (lib/wallet-view.ts, pendingAcross); Review opens the network with the
  // most to sign, naming this Home's network where it is another, so its way back leads here
  const across = pendingAcross(
    { chain: props.chain, ...counts },
    buildNetworks()
      .filter((n) => n !== props.chain)
      .map((n) => ({ chain: n, toSign: waitsIn(waits, { chain: n, safe: props.safe }) })),
  )
  const pendingAll = pending + across.toSign - counts.toSign
  // while the queue is read (design/components.css, 59): the block only where the screen knows
  // something waits, a payment saved in this browser or what the count badge last counted for the
  // signer on a network, its count a placeholder
  const queueReading = !split && !loadError && !aview?.toCreate
  const knownToWait = own.length > 0 || buildNetworks().some((n) => waitsIn(waits, { chain: n, safe: props.safe }) > 0)

  // its Details, on their own screen from the bar's menu, and in Home's page unseen
  const detailsId = plain ? 'wallet-details' : 'safe-details'
  const details = (
    <>
      <Addr label={TEXTS.addressLabel(wallet || name ? safeName(wallet, props.safe, name) : 'Safe', shownName(props.chain), wallet)} value={props.safe} testid="safe-address" />
      {wallet && (
        <>
          <Addr label={TEXTS.signerLabel} value={getAddress(account.owner)} testid="signer-address" />
          <p class="t-small t-muted" data-testid="signer-for">
            {TEXTS.signerFor}
          </p>
        </>
      )}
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
    // the check runs on its own screen, once tapped; here what it last answered (lib/exposure.ts)
    exposure: {
      label: MENU.exposure,
      href: `#/check/${props.chain}/${props.safe}`,
      testid: 'menu-exposure',
      run: () => cameFrom('check'),
      aside: <ExposureLine {...exposureStatus(inList?.exposure, state && !viewRead?.failed ? { threshold: state.threshold, owners: state.owners, modules: settings.s && !settings.s.moreModules ? settings.s.modules.length : undefined } : null)} />,
    },
  }
  const menu = { label: section.label, actions: section.actions.map((k) => sectionActions[k]) }

  // what waits for signatures, on its own screen: what waits for this browser's signer each in its
  // own box with the dot, what waits on the other signers with the "waiting" chip (EntryHead,
  // entryClass, entryMark; Q148, Q157)
  if (props.view === 'waiting') {
    // a queued transaction's row opens its screen where the host has one there, else it is no link (#326)
    const Entry = (txPages ? 'a' : 'div') as 'a'
    return (
      <Screen title={TEXTS.pendingHead} back={`/safe/${props.home ?? props.chain}/${props.safe}`} testid="waiting">
        {loadError && <p class="error">{loadError}</p>}
        <section class="panel" data-testid="queue">
          {items === null && !loadError && <p class="t-muted">Reading the queues…</p>}
          <QueuesAway away={away} shared={(state?.threshold ?? 1) > 1} />
          {items?.length === 0 && !own.length && <p class="t-muted">Nothing pending.</p>}
          {!aview?.toCreate && !c.safeApp && !wallet && <NoSafeApp chain={c} />}
          <ul class="list">
            {own.map((o) => (
              <li key={o.href} class={entryClass('wait')}>
                <a class="list-row list-row--link" href={`#${o.href}`} data-testid="own-waiting" data-nonce={String(o.nonce)}>
                  <span class="list-row__main">
                    <EntryHead nonce={o.nonce} mark="wait" />
                    <Describe d={o.d} tokens={{ ...tokens, ...o.tokens }} safe={props.safe} names={names} />
                  </span>
                </a>
              </li>
            ))}
            {listed?.map((it, i) => (
              <Fragment key={it.hash}>
                {/* the entries at one nonce compete: said once, before the first of them (#75) */}
                {state && items && (i === 0 || listed[i - 1].tx.nonce !== it.tx.nonce) && <Competing split={splitCancelApprovals(props.safe, items, it.tx.nonce)} n={countingAt(state.nonce, items, Number(it.tx.nonce)).length} nonce={Number(it.tx.nonce)} />}
                <li class={entryClass(entryMark(it, !!grouped?.toSign.includes(it), state?.threshold))}>
                  <Entry {...(txPages ? { class: 'list-row list-row--link', href: `#${txPage(props.chain, props.safe, it.hashOk ? it.hash : it.service.safeTxHash, props.home)}` } : { class: 'list-row' })} data-testid="queue-item" data-hash={it.hash}>
                    <span class="list-row__main">
                      <EntryHead nonce={it.tx.nonce} mark={entryMark(it, !!grouped?.toSign.includes(it), state?.threshold)} />
                      {it.hashOk ? (
                        <Describe d={it.decoding.decoded} tokens={tokens} safe={props.safe} names={names} />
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
                            // the member's own Winterlock signer: its picture at 24 px
                            // (design/components.css, 40)
                            <span class="addr-pic-inline">
                              <AddrPic address={account.owner} />
                              you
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
                  </Entry>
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
            <button type="button" class="btn btn--secondary" data-testid="refresh" onClick={() => setK(k + 1)}>
              Refresh
            </button>
          </div>
        </section>
      </Screen>
    )
  }

  // what waits for signatures (design/components.css, 51), on top, after the round actions: a heading
  // over the count (PendingCount), then Review and its chevron
  const waitingBlock = (queueReading ? knownToWait || relayerAway : showWaiting(pendingAll, relayerAway)) && (
    <section class="pending-block" aria-labelledby={pendingId} data-testid="pending-block">
      <h2 class="pending-block__head" id={pendingId}>
        {TEXTS.pendingHead}
      </h2>
      <ul class="list">
        <li>
          <a class="list-row list-row--link" href={`#${reviewPage({ chain: props.chain, safe: props.safe, review: across.review, all: pendingAll, own, queued: split?.shown ?? [], txPages })}`} data-testid="go-waiting" data-count={pendingAll}>
            <span class="list-row__main">
              <span class="pending-block__line">
                {queueReading ? <CountReading /> : pendingAll > 0 && <PendingCount toSign={across.toSign} waiting={across.waiting} />}
                <span class="pending-block__review">
                  {TEXTS.review}
                  <Chevron />
                </span>
              </span>
              {relayerAway && <span class="list-row__meta">The relayer’s queue doesn’t answer.</span>}
              {queueRead?.failed && !!split && (
                <span class="list-row__meta" data-testid="pending-old">
                  {TEXTS.old(null, readAt(queueRead.at))}
                </span>
              )}
            </span>
          </a>
        </li>
      </ul>
    </section>
  )
  // the home, as a wallet's: the balance as the poster over the horizon, its round actions, what
  // waits, the tokens, then only what needs doing; its rows in the bar's menu, its
  // address, threshold and modules on its Details screen
  // the balance once it can be shown whole: until then, while nothing failed, every slot that is read
  // holds its place with a placeholder in it (design/components.css, 59), so nothing moves as it lands
  const ready = !!aview && quotes !== undefined && (!quotes || heldRead)
  const loading = !ready && !loadError
  // the networks whose last amounts show though reading them again failed: Home's own, its ETH read
  // with the Safe's state and its tokens apart, and those listed with it; and when each was read
  const homeOld = [...(aview && viewRead?.failed ? [viewRead.at] : []), ...(ownRead && unread.includes(props.chain) ? [ownRead.at] : [])]
  const old = [
    ...(aview && homeOld.length ? [{ chain: props.chain, at: Math.min(...homeOld) }] : []),
    ...[...there.on, ...there.apart].filter((r) => unread.includes(r.chain)).map((r) => ({ chain: r.chain, at: r.at })),
  ]
  const oldCounted = old.filter((o) => !there.apart.some((r) => r.chain === o.chain))
  // the networks that never answered here (#385): nothing of theirs is in the total
  const never = unread.filter((n) => !reads.some((r) => r.chain === n))
  const neverOthers = buildNetworks().filter((n) => n !== props.chain && never.includes(n))
  const by = (chains: number[]) => (chains.length === 1 ? { chain: chains[0] } : { chains })
  const times = [...new Set(old.map((o) => readAt(o.at)))]
  const oldTimes = [...new Set(oldCounted.map((o) => readAt(o.at)))]
  // read again behind values already shown, the last-known ones or a read before: the refresh line
  const refreshing = ready && inFlight > 0 && (!!last || k > 0)
  const screen = (
    <Screen title={safeName(wallet, props.safe, name)} testid="safe" switcher menu={menu}>
      <section class="poster poster--steady" aria-label="Balance" aria-busy={loading ? 'true' : undefined}>
        {ready ? (
          total ? (
            <DollarFigure usd={total.usd} left={total.left} mark={mark('balance', `$${usdText(total.usd)}`)} />
          ) : (
            <PosterFigure value={ethAll} decimals={18} unit="ETH" testid="balance-figure" mark={mark('balance', `${ethAll}`)} />
          )
        ) : (
          loading && <FigureReading dollars={quotes !== null} />
        )}
        {ready && oldCounted.length ? (
          <p class="poster__sub" data-testid="balance-old">
            {TEXTS.old(oldCounted.length <= there.on.length ? namesOf(oldCounted.map((o) => o.chain)) : null, oldTimes.length === 1 ? oldTimes[0] : null)}
          </p>
        ) : noPrice ? (
          <p class="poster__sub" data-testid="no-price">
            {TEXTS.testnet}
          </p>
        ) : loading ? (
          <SubReading />
        ) : (
          range &&
          (change !== null || ranged) && <ChangeLine change={change} range={range} choose={ranged ? chooseRange : undefined} mark={change !== null ? mark(`change:${range}`, changeText(change).text) : 0} />
        )}
        {loading && (
          <p class="sr-only" role="status" data-testid="poster-status">
            {TEXTS.reading}
          </p>
        )}
        {watching && TRIES.viewOnly?.('corner', ask, account.owner)}
      </section>
      <Horizon points={ridge} range={range} loading={loading} refresh={refreshing} />
      {watching && TRIES.viewOnly?.('actions', ask, account.owner)}
      <div class="wallet-actions wallet-actions--poster">
        <RoundAction icon="send" label="Send" primary onClick={() => (watching ? ask() : go(`${here}/send`))} testid="new-transfer" />
        <RoundAction icon="receive" label="Receive" href={`#${here}/receive`} testid="go-receive" />
        {hasActivity && <RoundAction icon="activity" label="Activity" href={`#${here}/activity`} testid="activity-action" />}
      </div>
      {waitingBlock}
      {loadError && aview && <p class="error">{loadError}</p>}
      <AwayLines
        testid="home-away"
        lines={
          aview
            ? [
                ...times.map((t) => {
                  const chains = old.filter((o) => readAt(o.at) === t).map((o) => o.chain)
                  return { ...by(chains), text: TEXTS.oldFrom(namesOf(chains), chains.length, t), error: true }
                }),
                ...(never.includes(props.chain) ? [{ chain: props.chain, text: TEXTS.tokensNotIn(shownName(props.chain)), error: true }] : []),
                ...(neverOthers.length ? [{ ...by(neverOthers), text: TEXTS.notIn(namesOf(neverOthers), neverOthers.length), error: true }] : []),
              ]
            : // the Safe never read: why, and the same way to ask again
              loadError ? [{ chain: props.chain, text: loadError, error: true }] : []
        }
        again={() => setK((n) => n + 1)}
        busy={inFlight > 0}
      />
      {!aview && !loadError && <TokenRowsReading />}
      {aview && <TokenList chain={props.chain} safe={props.safe} eth={aview.balance} usdc={usdc} usdcToken={usdcToken} held={held.main} other={held.other} hidden={held.hidden} hide={held.choice.hidden} read={heldRead} quotes={quotes} others={others} mark={mark} />}
      {aview && <HeldApart apart={apart} quotes={quotes} />}
      {differ && <SignersDiffer on={on} />}
      {aview && !aview.toCreate && <SafeSettingsView chain={props.chain} safe={props.safe} read={settings} undo={false} part="rest" />}
      {!plain && <L2Long chain={c} whose={wallet ? 'wallet' : 'safe'} />}
      {state && !isOwner && TRIES.viewOnly?.('foot', ask, account.owner)}
      {state && !isOwner && !TRIES.viewOnly && (
        <Panel title="Ask your team to add you" tone="warn" testid="not-owner">
          <p>
            Your Winterlock signer isn’t <Term tip={TEXTS.addHow(!!c.safeApp)}>a signer of this Safe</Term> yet. Send its address to one of its signers.
          </p>
          <AddrFull value={account.owner} name={ASK_TEAM_TEXTS.signer} testid="not-owner-signer" />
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
  return <AskTeam open={asking && watching} onClose={() => setAsking(false)} signer={account.owner} under={screen} />
}

/** The exposure check's last answer in the bar's menu (design/components.css, 44): its mark after the
 * action's words, in the quiet ink where the answer is old, an eye where there is none; and under
 * them its line. */
function ExposureLine(props: ReturnType<typeof exposureStatus>) {
  const { state, old, text } = props
  return (
    <>
      <span class={`menu__mark${state === 'none' ? '' : ` state-mark state-mark--${old ? 'unknown' : state}`}`} data-testid="menu-exposure-mark" data-state={state} data-old={old ? 'yes' : undefined}>
        {state === 'none' ? (
          <svg aria-hidden="true" focusable="false">
            <use href={icon('token-show')} />
          </svg>
        ) : (
          <Glyph id={state === 'protected' ? 'state-yes' : state === 'danger' ? 'state-no' : 'state-unknown'} />
        )}
      </span>
      <span class="menu__status" data-testid="menu-exposure-status">
        {text}
      </span>
    </>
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
 * a token's page. `mark`: how often it changed as it showed (safe-shared.tsx, marked). */
export function PosterFigure(props: { value: bigint; decimals: number; unit: string; testid: string; mark?: number }) {
  const attrs = amountAttrs(props.value, props.decimals, props.unit)
  const fit = amountFigure(props.value, props.decimals, props.unit)
  const figure = (
    <>
      {mutedDecimals(fit.text)} <span class="poster__unit">{fit.unit}</span>
    </>
  )
  return (
    <p class={fit.cls} data-testid={props.testid} {...attrs}>
      {said(marked(props.mark, figure), fit.rounded, attrs.title)}
    </p>
  )
}

/** The balance in dollars on the poster (lib/poster-figure.ts, usdFigure): the total of the tokens
 * with a price, its sign before it at half its size, the cents muted where the dollars carry the
 * amount; from $1,000,000 up no cents, and on one line as an amount held is ("$1.23B" past the
 * smallest size's room). Where the figure isn't exact, the exact one in its title and for a screen
 * reader. No tip (Max, 14 Dec): the tokens it leaves out are in data-left, and each says it has no
 * price on its page. `mark`: how often it changed as it showed (safe-shared.tsx, marked). */
export function DollarFigure(props: { usd: number; left: string[]; mark?: number }) {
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
      {said(marked(props.mark, figure), fit.rounded, `$${exact}`)}
    </p>
  )
}

/** The poster's figure while it is read (design/components.css, 59): its line at the poster's size,
 * with the "$" in its place and the dollars and the cents two blocks (`dollars`), else the amount
 * and its unit at the unit's half size; hidden from a screen reader, which hears the status. */
export function FigureReading(props: { dollars?: boolean }) {
  return props.dollars ? (
    <p class="poster__figure poster__figure--loading" aria-hidden="true" data-testid="figure-reading">
      <span class="poster__sign">$</span>
      <span class="placeholder" />
      <span class="placeholder placeholder--muted poster__decimals" />
    </p>
  ) : (
    <p class="poster__figure poster__figure--loading" aria-hidden="true" data-testid="figure-reading">
      <span class="placeholder" /> <span class="placeholder placeholder--muted poster__unit" />
    </p>
  )
}

/** A line under the poster's figure while it is read (59): a muted block, `width` where the line
 * is longer than the change's (a token's price line). */
export function SubReading(props: { width?: string }) {
  return (
    <p class="poster__sub" aria-hidden="true" data-testid="sub-reading">
      <span class="placeholder placeholder--muted" style={props.width ? { '--placeholder-w': props.width } : undefined} />
    </p>
  )
}

/** The horizon under the poster (design/components.css, 30): the alpenglow cut by the ridge, the
 * balance over the range (lib/prices.ts, ridgeShape: x in % of the line's box, y in % of the
 * band), the sky clipped to it and the ridge drawn as a line ending in a dot; flat, where the
 * gradient reaches dusk, with no line and no dot, where there are no `points`. The line draws in
 * again when the `range` changes. `token`: a token's price on its page, on the token's band in the
 * alpenglow's duotone (47). `label`: a drawn ridge's words, an image's name for a screen reader and
 * its tip, where the band's scale needs saying (47: "Range $0.9997 to $1.0001"). `loading`: while
 * what it shows is read, the band flat at its height, its alpenglow crossed by the placeholders'
 * light (59); `refresh`: while what it shows is read again behind it, the refresh line along its top
 * edge, out of the flow. */
export function Horizon(props: { points: { x: number; y: number }[] | null; range?: Range; token?: boolean; label?: string; loading?: boolean; refresh?: boolean }) {
  const pts = props.points
  const r = props.range
  const cls = props.token ? 'horizon horizon--token stratum--bleed' : 'horizon stratum--bleed'
  if (props.loading)
    return (
      <div class={`${cls} horizon--loading`} aria-hidden="true" data-testid="horizon" data-ridge="loading">
        <div class="horizon__sky" />
      </div>
    )
  const line = props.refresh && <span class="refresh-line" aria-hidden="true" data-testid="refresh-line" />
  if (!pts)
    return (
      <div class={cls} data-testid="horizon" data-ridge="flat" data-range={r}>
        {line}
        <div class="horizon__sky" aria-hidden="true" />
      </div>
    )
  const end = pts[pts.length - 1]
  const at = (x: number) => (x === 0 ? '0' : `calc((100% - var(--space-6)) * ${Number((x / 100).toFixed(4))})`)
  const sky = ['0 0', '100% 0', `100% ${end.y}%`, `calc(100% - var(--space-6)) ${end.y}%`, ...pts.slice(0, -1).reverse().map((p) => `${at(p.x)} ${p.y}%`)].join(', ')
  return (
    <div class={cls} data-testid="horizon" data-ridge="drawn" data-points={pts.length} data-range={r} role={props.label ? 'img' : undefined} aria-label={props.label} title={props.label}>
      {line}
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
export function ChangeLine(props: { change: number | null; range: Range; choose?: (r: Range) => void; mark?: number }) {
  const { change, range, choose } = props
  const figure = change !== null && marked(props.mark, <Change pct={change} testid="balance-change" after={choose ? undefined : TEXTS.changeAfter(range)} />)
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

/** Where Review on Home's block leads (Q243): where one waits, and only one, straight to it, its
 * own screen (OwnWaiting) or its transaction's, where the host has one (`txPages`); else, and where
 * more wait, the waiting screen of the network with the most to sign (`review`), naming Home's
 * network where it is another. `all`: what waits on every network; `own` and `queued`, what waits on
 * Home's, outside its queue and in it. */
export function reviewPage(p: { chain: number; safe: Address; review: number; all: number; own: readonly OwnWaiting[]; queued: readonly Pick<QueueItem, 'hashOk' | 'hash' | 'service'>[]; txPages: boolean }): string {
  if (p.all === 1 && p.own.length === 1) return p.own[0].href
  if (p.txPages && p.all === 1 && p.queued.length === 1 && !p.own.length) {
    const it = p.queued[0]
    return txPage(p.chain, p.safe, it.hashOk ? it.hash : it.service.safeTxHash)
  }
  return `/safe/${p.review}/${p.safe}/waiting${p.review !== p.chain ? `/home/${p.chain}` : ''}`
}

/** The count on Home's block of what waits (design/components.css, 51; Q135, Q147): a chip for each
 * where there is some, what waits for this browser's signer, "2 to sign" in amber
 * (.pending-block__sign), then what waits on the others or to be sent (lib/activity.ts,
 * pendingGroups), "1 waiting" in the pending chip, a space between them for a screen reader. */
export function PendingCount(props: { toSign: number; waiting: number }) {
  return (
    <span class="pending-block__counts" data-testid="pending-count" data-to-sign={props.toSign} data-waiting={props.waiting}>
      {props.toSign > 0 && <CountChip amber words={pendingWords({ toSign: props.toSign, waiting: 0 })} />}
      {props.toSign > 0 && props.waiting > 0 && ' '}
      {props.waiting > 0 && <CountChip words={pendingWords({ toSign: 0, waiting: props.waiting })} />}
    </span>
  )
}

/** The count on Home's block while the queue is read (design/components.css, 59): a chip of the
 * pending chip's own box, a glyph's place and a block in it. */
function CountReading() {
  return (
    <span class="state-mark state-mark--chip state-mark--placeholder" aria-hidden="true" data-testid="pending-reading">
      <span class="placeholder placeholder--glyph state-mark__glyph" />
      <span class="placeholder" />
    </span>
  )
}

/** A count in a chip: amber where something waits for the signer, else the pending chip. */
function CountChip(props: { amber?: boolean; words: string }) {
  return (
    <span class={props.amber ? 'state-mark state-mark--chip pending-block__sign' : 'state-mark state-mark--pending state-mark--chip'}>
      <Glyph id="state-part" />
      {props.words}
    </span>
  )
}

/** How the waiting screen marks an entry (design/components.css, 51; Q148, Q157): 'sign', one that
 * waits for this browser's signer (`toSign`, lib/activity.ts's pendingGroups); 'wait', one that waits
 * only on the other signers, sound and short of `threshold`; else none: one fully signed says
 * "ready", and one broken or forged says so. */
export type EntryMark = 'sign' | 'wait' | null
export function entryMark(it: Pick<QueueItem, 'hashOk' | 'confirmations'>, toSign: boolean, threshold: number | undefined): EntryMark {
  if (toSign) return 'sign'
  return it.hashOk && threshold !== undefined && it.confirmations < threshold ? 'wait' : null
}

/** The class of an entry on the waiting screen: one that waits for this browser's signer in its own
 * box in To sign's amber tint; the others plain rows. */
export function entryClass(mark: EntryMark): string {
  return mark === 'sign' ? 'entry queue-sign' : 'entry'
}

/** An entry's first line on the waiting screen: its nonce; at the line's end, where it waits for
 * this browser's signer, the amber dot with "Your signature" for a screen reader, a space before
 * them; where it waits on the other signers, "waiting" in the pending chip, as Home's count. */
export function EntryHead(props: { nonce: bigint; mark: EntryMark }) {
  const nonce = (
    <>
      Nonce <span class="mono">{props.nonce.toString()}</span>
    </>
  )
  if (!props.mark) return <span class="list-row__eyebrow">{nonce}</span>
  return (
    <span class="list-row__eyebrow queue-head">
      <span>{nonce}</span>{' '}
      {props.mark === 'wait' ? (
        <span class="state-mark state-mark--pending state-mark--chip queue-wait__chip">
          <Glyph id="state-part" />
          {TEXTS.waitingTag}
        </span>
      ) : (
        <>
          <span class="queue-sign__dot" aria-hidden="true" />
          <span class="sr-only">{TEXTS.yours}</span>
        </>
      )}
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
    <span class="t-small t-muted" data-testid="not-counted" data-n={props.n} data-invalid={k.invalid} data-forged={k.forged} data-duplicate={k.duplicate} data-unchecked={k.unchecked}>
      {[k.invalid > 0 && TEXTS.invalid(k.invalid), k.unchecked > 0 && TEXTS.unchecked(k.unchecked), k.duplicate > 0 && TEXTS.duplicate(k.duplicate)].filter(Boolean).join(' ')}
    </span>
  )
}

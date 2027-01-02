// The flat wallet on the test networks, in our screens (screens/router.tsx): once
// browser-wallet.tsx has read and checked the wallet, the router under the app's context, the
// wallet's Safe as the browser's own (lib/solo.ts: its 1-of-1 Safe is "your Winterlock Wallet"),
// the switcher in the screen bar, and johba's site bar and requests on Home. What the wallet does
// its own way stays johba's: a pending payment (wallet-send.tsx) and his setup flow before there is
// a wallet (browser-wallet.tsx). Send is ours on his payment path (flat-send.tsx), Activity ours
// over his read of it (activity.tsx; flatHistory): its filter, and each row opening its details,
// and a token's page is ours (token.tsx, through flatTokenPage). A payment that waits shows on Home
// as what waits in a Safe's queue does, and opens his pending screen; until it is in a block, every
// Send route of its Safe opens it, as one payment blocks the next (#281, #364: flat-owner.ts,
// blocksNext). A team Safe's Send proposes
// through the relayer's queue (team-send.tsx), and its queued transactions are signed and sent on
// their review; its own payments don't wait for the wallet's. A transaction's details are ours
// (activity-detail.tsx), over the entry Activity reads, for Send's result screen (#333) and
// Activity's rows (#336) to open.

import type { ComponentChildren, VNode } from 'preact'
import { useEffect, useMemo, useRef, useState } from 'preact/hooks'
import { type Address, isAddress, isAddressEqual } from 'viem'
import { AppContext, type AppState } from '../app'
import { flatNetwork } from '../lib/account-networks'
import { type ActivityStop, type NetHistory, keepListed, listedEntry } from '../lib/activity'
import { short } from '../lib/chain'
import { type FlatActivity, readFlatActivity } from '../lib/flat-home'
import { flatRpcUrl } from '../lib/flat-networks'
import { type FlatAccount, blocksNext, connectFlat } from '../lib/flat-owner'
import { listedToken } from '../lib/flat-tokens'
import type { Env } from '../lib/flows'
import { decode, safeTx } from '../lib/safe'
import { addSafe } from '../lib/safe-list'
import { sendWaiting } from '../lib/send-routes'
import { HeaderAlerts, HeaderExtra, HeaderSheet, HeaderStrip, Screen, SiteSlot } from '../ui'
import { useWallet } from '../wallet-context'
import { ActivityScreen, BACK, activityRoute } from './activity'
import { ActivityDetail, NotFound } from './activity-detail'
import { TEXTS as FLAT_TEXTS } from './flat-home'
import { FlatSend, TEXTS as FLAT_SEND_TEXTS } from './flat-send'
import { type FlatConnection, FlatConnectedSites } from './flat-sites'
import { TeamSend, teamActions } from './team-send'
import { type Routes, route, txScreen } from './router'
import { type OwnWaiting, OwnWaitingContext, ReadAgainContext, TxPagesContext } from './safe-home'
import { SafeSwitch, WaitsForYouContext } from './switcher'
import { WordsStrip } from './change-words'
import { SubmitStrip } from './submit-strip'
import { TokenScreen, routeToken } from './token'
import { type PendingTransfer, standing, useWaitingChecks } from './wallet-send'
import { WalletOwners, walletJoin, walletWaits } from './wallet-team'

/** The wallet as browser-wallet.tsx read and checked it, with johba's screens and slots for it. */
export interface ShellWallet {
  account: FlatAccount
  chain: number
  /** the payment or site's call that waits, signed: on Home's block, and johba's pending screen */
  pending?: PendingTransfer
  /** johba's pending screen (wallet-send.tsx) */
  send: VNode
  /** johba's site bar (FlatSiteBar), on Home; a site's request over every screen from its bar's row
   * (`sheet`), and under the row what stays once it closed (`asks`; flat-sites.tsx, useFlatSiteAsk) */
  siteBar: ComponentChildren
  asks: ComponentChildren
  sheet?: ComponentChildren
  /** the sites connected to the wallet in this window, for Connected sites (flat-sites.tsx, useFlatSites) */
  connected?: FlatConnection[]
  /** the last payment's outcome (TransferResult), on Home */
  outcome?: ComponentChildren
  /** how many site requests have ended in the wallet (sent, paid or refused after the hold): Home
   * reads again with each (ReadAgainContext, #324) */
  ended?: number
}

/** The payment that waits (`pending`) as Home's block counts it, as what it does: a transfer of ETH
 * or a listed token; a site's call, as the app's decoder reads it (as johba's pending screen does); a
 * cancellation, as the payment it would cancel, or as a cancellation where none is kept. Its own
 * screen is johba's pending screen. */
export function ownWaiting(w: Pick<ShellWallet, 'chain' | 'account'>, pending: PendingTransfer): OwnWaiting {
  const { intent } = pending.intent.kind === 'cancel' && pending.original ? pending.original : pending
  const safe = w.account.safe
  const at = { chain: w.chain, safe, nonce: pending.nonce, href: sendWaiting(w.chain, safe), hashes: [pending.hash, ...(pending.original ? [pending.original.hash] : [])] }
  switch (intent.kind) {
    case 'eth':
      return { ...at, d: { kind: 'eth', to: intent.to, value: intent.value } }
    case 'erc20':
      return { ...at, d: { kind: 'erc20', token: intent.token.address, to: intent.to, amount: intent.amount }, tokens: { [intent.token.address.toLowerCase()]: { symbol: intent.token.symbol, decimals: intent.token.decimals } } }
    case 'call':
      return { ...at, d: decode(safeTx({ to: intent.to, value: intent.value, data: intent.data, nonce: intent.nonce }), safe).decoded }
    case 'cancel':
      return { ...at, d: { kind: 'cancel' } }
  }
}

export const SHELL_TEXTS = {
  /** a transaction's details where the Safe's Activity doesn't list it */
  missing: 'This transaction isn’t in this account’s Activity now.',
  /** a transfer in that the blocks read don't hold, and behind "Why?" how far back they go */
  notFound: 'We couldn’t find this transfer.',
  searched: (blocks: bigint) => `Only the last ${blocks.toLocaleString('en-US')} blocks are searched.`,
}

/** A read of `safe`'s Activity as johba's gives it: his, on the wallet's connection; on the play
 * page, a state's sample (play/states-flat-activity.ts). */
export type FlatList = (db: IDBDatabase, safe: Address) => Promise<FlatActivity>
const readList: FlatList = (db, safe) => connectFlat().then((local) => readFlatActivity(db, local, safe))

const said = (e: unknown): ActivityStop => ({ status: 'failed', reason: 'said', text: short(e) })

/** `safe`'s History on the wallet's network `chain`, as Activity reads it (screens/activity.tsx,
 * `read`): johba's read (lib/flat-home.ts, readFlatActivity), the whole of it at once; where the
 * transfers in weren't read from the wallet's first block or the chain's start, his line that says
 * from how many blocks back; where it failed, or a payment's receipt did, why, in its own words. */
export const flatHistory =
  (chain: number, safe: Address, list: FlatList = readList) =>
  async (db: IDBDatabase): Promise<NetHistory> => {
    try {
      const l = await list(db, safe)
      keepListed(chain, safe, l.entries)
      return { chain, entries: l.entries, next: null, stop: l.unread ? said(l.unread) : null, ...(l.complete ? {} : { note: FLAT_TEXTS.range(l.blocks) }) }
    } catch (e) {
      return { chain, entries: [], next: null, stop: said(e) }
    }
  }

/** The details of entry `id` of `safe`'s Activity on `chain` (screens/activity-detail.tsx), as
 * Activity read it this session, else as johba's read gives it (lib/flat-home.ts, readFlatActivity):
 * a payment of the wallet's, or of a team Safe's through it, by its SafeTx hash, from the moment the
 * wallet records it; a transfer in, by its transaction's hash and its log's index. An entry isn't
 * there only where the read that lacks it was whole: a payment's receipt that couldn't be read, or
 * for a transfer in, how few blocks were read, are said instead. */
export function FlatDetail(props: { chain: number; safe: Address; id: string; list?: FlatList }) {
  const { chain, safe, id } = props
  const read = async (db: IDBDatabase) => {
    const kept = listedEntry(chain, safe, id)
    if (kept) return kept
    const l = await (props.list ?? readList)(db, safe)
    const entry = l.entries.find((e) => e.id === id)
    if (entry) return entry
    const transfer = id.includes(':')
    if (l.unread && !transfer) throw l.unread
    if (!l.complete && transfer) throw new NotFound(SHELL_TEXTS.notFound, SHELL_TEXTS.searched(l.blocks))
    return null
  }
  return <ActivityDetail chain={chain} safe={safe} on={chain} id={id} read={read} missing={SHELL_TEXTS.missing} />
}

/** A token's page of the wallet's own Safe `safe` on `chain` (screens/token.tsx), keyed by the
 * network and the token, so a route to another token starts it afresh (#328). Send is on for ETH
 * and the listed tokens, which alone the wallet pays (lib/flat-tokens.ts), else off with why; the
 * foot's Activity is the wallet's own, on each of its networks, filtered to the token
 * (lib/activity.ts, activityPage). */
export function flatTokenPage(chain: number, safe: Address, token: string) {
  const t = routeToken(token)
  const noSend = t && !listedToken(chain, t) ? FLAT_SEND_TEXTS.unlisted : null
  return <TokenScreen key={`${chain}/${safe}/token/${token}`} chain={chain} safe={safe} token={token} noSend={noSend} hasActivity />
}

/** The routes of the wallet's own Safe on its network (Routes): our Send on johba's payment path,
 * and his pending screen while a payment blocks the next (blocksNext); our Activity over his read of it, filtered as its
 * route says (a token's), and a transaction's details over its entry; our token's page
 * (flatTokenPage); Add a Safe and a Safe's signers on the wallet's port and reads (wallet-team.tsx);
 * Connected sites, the sites connected to the wallet's Safe in this window, from any Safe's home
 * (flat-sites.tsx). A team Safe's on the wallet's network: Send through the team port
 * (team-send.tsx); a queued transaction, its approvals counted as the Safe counts them
 * (lib/confirmations.ts), signed and sent there (teamActions); Activity, with what it paid through
 * the wallet, and a transaction's details there. */
export function walletRoutes(w: Pick<ShellWallet, 'account' | 'chain' | 'send' | 'pending' | 'connected'>, env?: Env): Routes {
  const mine = (chain: number, safe: string) => chain === w.chain && isAddressEqual(safe as `0x${string}`, w.account.safe)
  return {
    full: false,
    send: (chain, safe, rest) => {
      if (mine(chain, safe)) return w.pending && (rest[0] === 'waiting' || blocksNext(w.pending, w.account.nonce)) ? w.send : rest[0] === 'waiting' ? null : <FlatSend key={['send', ...rest].join('/')} wallet={w.account} chain={chain} rest={rest} />
      return chain === w.chain && rest[0] !== 'waiting' ? <TeamSend key={[safe, 'send', ...rest].join('/')} wallet={w.account} chain={chain} safe={safe} rest={rest} /> : null
    },
    activity: (chain, safe, rest) => {
      if (chain !== w.chain) return null
      const at = mine(chain, safe) ? w.account.safe : safe
      return rest[0] === 'tx' && rest[1] ? (
        <FlatDetail key={`${safe}/activity/tx/${rest[1]}`} chain={chain} safe={at} id={decodeURIComponent(rest[1])} />
      ) : (
        <ActivityScreen key={`${safe}/activity/${rest.join('/')}`} chain={chain} safe={at} filter={activityRoute(rest, chain)} back={rest[0] === BACK} read={flatHistory(chain, at)} />
      )
    },
    token: (chain, safe, token) => (mine(chain, safe) ? flatTokenPage(chain, w.account.safe, token) : null),
    owners: (chain, safe) => <WalletOwners key={`${chain}/${safe}/owners`} chain={chain} safe={safe} wallet={w.account} />,
    sites: (chain, safe) => <FlatConnectedSites connected={w.connected ?? []} here={{ chain, safe }} />,
    tx: (chain, safe, hash, home) => (chain !== w.chain ? null : txScreen(chain, safe, hash, home, env && !mine(chain, safe) ? teamActions(env, chain, safe, w.account.owner) : undefined)),
    join: walletJoin(w.account, w.chain),
  }
}

/** Before the wallet is read (Settings): no Safe's screen. */
const NO_WALLET: Routes = { full: false, send: () => null, activity: () => null, token: () => null }

/** The wallet's screen at `path`. `wallet`: none on Settings, which opens before the wallet is read
 * (browser-wallet.tsx). `reload`: read the wallet again, keeping the screen. `sheet` and `asks`: on
 * Settings, a site's request and what stays of it (useFlatSiteAsk) where the listener runs over the
 * wallet shown. */
export function WalletShell(props: { path: string; wallet: ShellWallet | null; reload: () => void; asks?: ComponentChildren; sheet?: ComponentChildren }) {
  const { env } = useWallet()
  const w = props.wallet
  const owner = w?.account.owner
  // the wallet's network for the screens, and its Safe in the list the switcher and Home read,
  // before any screen reads them
  const [ready, setReady] = useState(!w)
  useEffect(() => {
    if (!w) return
    let live = true
    const undo = flatNetwork(w.chain, flatRpcUrl(w.chain))
    addSafe(env.db, w.chain, w.account.safe, true)
      .catch(() => {})
      .then(() => live && setReady(true))
    return () => {
      live = false
      undo()
    }
  }, [env, w?.chain, w?.account.safe])
  const app = useMemo<AppState>(() => ({ env, safeAccount: owner ? { owner } : null, reload: async () => props.reload() }), [env, owner])
  // a pending payment whose block is included or whose Safe nonce already advanced on chain is
  // checked automatically (read-only) at once and again (wallet-send.tsx, useWaitingChecks), and so
  // is the second one where two are saved, each on its own timer; on the pending screen that screen
  // checks both, so one of the two runs. Once one is recorded, or its block came or went, the
  // wallet is read again, and Home with it, so an already-executed payment doesn't stay stuck under
  // "Pending" when reopened later (#324). On Send none runs: its result screen checks the payment
  // it sent, the earlier one first (flat-send.tsx), and a wallet read again there would put the
  // pending screen in its place.
  const p = props.path.split('/').filter(Boolean)
  const onSend = !!w && p[0] === 'safe' && Number(p[1]) === w.chain && isAddress(p[2] ?? '') && isAddressEqual(p[2] as Address, w.account.safe) && p[3] === 'send'
  const [recorded, setRecorded] = useState(0)
  useWaitingChecks(env, onSend ? undefined : w ?? undefined, w?.pending, 0, () => {
    setRecorded((n) => n + 1)
    props.reload()
  })
  // What waits as the wallet was last read (standing). Where that changed without a check from
  // here, Home reads again too: a cancellation or a site's transaction opens Home as soon as it is
  // saved, so Home read its queue before the Safe's nonce moved, and a delivery that records its
  // own outcome, or another window that does, runs no check here.
  const waits = w?.pending ? standing(w.pending) : ''
  const seenWaits = useRef(waits)
  useEffect(() => {
    if (seenWaits.current === waits) return
    seenWaits.current = waits
    setRecorded((n) => n + 1)
  }, [waits])
  if (!ready)
    return (
      <Screen title="Winterlock Wallet">
        <p class="t-muted">Opening wallet…</p>
      </Screen>
    )
  return (
    <ReadAgainContext.Provider value={(w?.ended ?? 0) + recorded}>
      {/* under the site bar, or the screen bar where there is none: a transaction going out (submit-strip.tsx) */}
      <HeaderStrip.Provider value={<><SubmitStrip /><WordsStrip /></>}>
        <ShellView app={app} path={props.path} wallet={w} asks={props.asks} sheet={props.sheet} />
      </HeaderStrip.Provider>
    </ReadAgainContext.Provider>
  )
}

/** No wallet, nothing waits for its signer. */
const NO_WAITS = async () => new Map<string, number>()

/** Whether `path` is a route of another Safe than the wallet's own (a team Safe's), where the
 * wallet's last payment's outcome isn't the Safe's. */
const otherSafe = (path: string, w: ShellWallet) => {
  const m = /^\/safe\/(\d+)\/(0x[0-9a-fA-F]{40})/.exec(path)
  return !!m && (Number(m[1]) !== w.chain || m[2].toLowerCase() !== w.account.safe.toLowerCase())
}

/** The router under the app's context (`app`, the wallet's owner its account), the switcher in
 * the screen bar, a site's request over the screen from its row and what stays of it under the row
 * (the wallet's, else `sheet` and `asks`), on Home the site bar and,
 * on the wallet's own Home, its last payment's outcome, the payment that waits for Home's block (OwnWaitingContext), and the
 * switcher's count badge from the wallet's own count of its team Safes (WaitsForYouContext: one
 * reader while the wallet and its network stay, walletWaits). Review on Home opens one transaction
 * that waits in the queue on the wallet's network, where its screen is routed, and the waiting
 * screen on the others (TxPagesContext). */
export function ShellView(props: { app: AppState; path: string; wallet: ShellWallet | null; asks?: ComponentChildren; sheet?: ComponentChildren }) {
  const w = props.wallet
  const pending = w?.pending
  // a new reader with each wallet read, so Home reads it again
  const waiting = async () => (w && pending ? [pending, ...(pending.other ? [pending.other] : [])].map((p) => ownWaiting(w, p)) : [])
  return (
    <AppContext.Provider value={props.app}>
      <HeaderExtra.Provider value={<SafeSwitch />}>
        <HeaderAlerts.Provider value={w ? w.asks : props.asks}>
          <HeaderSheet.Provider value={w ? w.sheet : props.sheet}>
            <SiteSlot.Provider value={w ? { bar: w.siteBar, below: w.outcome && !otherSafe(props.path, w) ? <div style={{ padding: 'var(--space-4) var(--screen-side) 0' }}>{w.outcome}</div> : undefined } : null}>
              <OwnWaitingContext.Provider value={waiting}>
                <WaitsForYouContext.Provider value={w ? walletWaits(props.app.env, w.account, w.chain) : NO_WAITS}>
                  <TxPagesContext.Provider value={w?.chain ?? null}>{route(props.path, props.app.safeAccount, w ? walletRoutes(w, props.app.env) : NO_WALLET)}</TxPagesContext.Provider>
                </WaitsForYouContext.Provider>
              </OwnWaitingContext.Provider>
            </SiteSlot.Provider>
          </HeaderSheet.Provider>
        </HeaderAlerts.Provider>
      </HeaderExtra.Provider>
    </AppContext.Provider>
  )
}

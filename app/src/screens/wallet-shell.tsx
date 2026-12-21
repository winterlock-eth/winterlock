// The flat wallet on the test networks, in our screens (screens/router.tsx): once
// browser-wallet.tsx has read and checked the wallet, the router under the app's context, the
// wallet's Safe as the browser's own (lib/solo.ts: its 1-of-1 Safe is "your Winterlock Wallet"),
// the switcher in the screen bar, and johba's site bar and requests on Home. What the wallet does
// its own way stays johba's: a pending payment (wallet-send.tsx), Activity and a token's page
// (flat-home.tsx), and his setup flow before there is a wallet (browser-wallet.tsx). Send is ours on
// his payment path (flat-send.tsx). A payment that waits shows on Home as what waits in a Safe's
// queue does, and opens his pending screen; until it is in a block, every Send route of its Safe
// opens it, as one payment blocks the next (#281, #364: flat-owner.ts, blocksNext).
// A team Safe's Send proposes through the relayer's queue
// (team-send.tsx), and its queued transactions are signed and sent on their review; its own
// payments don't wait for the wallet's. A transaction's details are ours (activity-detail.tsx), over
// the entry his Activity reads, for Send's result screen to open (#333).

import type { ComponentChildren, VNode } from 'preact'
import { useEffect, useMemo, useState } from 'preact/hooks'
import { type Address, isAddress, isAddressEqual } from 'viem'
import { AppContext, type AppState } from '../app'
import { flatNetwork } from '../lib/account-networks'
import { readFlatActivity } from '../lib/flat-home'
import { flatNetworkName, flatRpcUrl } from '../lib/flat-networks'
import { type FlatAccount, blocksNext, connectFlat, readPendingFlat, resolveFlatPayment } from '../lib/flat-owner'
import type { Env } from '../lib/flows'
import { recordRecipient } from '../lib/recipient-book'
import { decode, safeTx } from '../lib/safe'
import { addSafe } from '../lib/safe-list'
import { sendWaiting } from '../lib/send-routes'
import { HeaderAlerts, HeaderExtra, HeaderSheet, HeaderStrip, Screen, SiteSlot } from '../ui'
import { useWallet } from '../wallet-context'
import { ActivityDetail } from './activity-detail'
import { FlatActivity, FlatToken } from './flat-home'
import { FlatSend } from './flat-send'
import { type FlatConnection, FlatConnectedSites } from './flat-sites'
import { TeamSend, teamActions } from './team-send'
import { type Routes, route, txScreen } from './router'
import { type OwnWaiting, OwnWaitingContext, ReadAgainContext, TxPagesContext } from './safe-home'
import { SafeSwitch, WaitsForYouContext } from './switcher'
import { SubmitStrip } from './submit-strip'
import { type PendingTransfer, RECHECK_MS } from './wallet-send'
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
  const at = { chain: w.chain, safe, nonce: pending.nonce, href: sendWaiting(w.chain, safe) }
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

/** Checks the payment that waits (`pending`) as the pending screen's Check receipt does
 * (wallet-send.tsx), without its steps: true once the wallet recorded its outcome, a paid transfer's
 * recipient learnt as Send learns it, or where the check found its transaction in a block or gone
 * from it; false while its block isn't final, or the check failed. */
export async function checkWaiting(env: Env, w: Pick<ShellWallet, 'chain' | 'account'>, pending: PendingTransfer): Promise<boolean> {
  const local = await connectFlat().catch(() => undefined)
  if (!local) return false
  try {
    const result = await resolveFlatPayment(env, local, pending.hash)
    const { intent } = pending
    if (result.status === 'paid' && !pending.original && (intent.kind === 'eth' || intent.kind === 'erc20'))
      await recordRecipient(env.db, w.chain, w.account.safe, intent.kind === 'erc20' ? intent.to : pending.to).catch(() => {})
    return true
  } catch {
    // recorded by another check meanwhile, or its block came or went
    return readPendingFlat(env, local, pending.hash).then((now) => !now || !now.included !== !pending.included, () => false)
  }
}

export const SHELL_TEXTS = {
  /** a transaction's details where the Safe's Activity doesn't list it */
  missing: 'This transaction isn’t in this account’s Activity now.',
}

/** The details of entry `id` of `safe`'s Activity on `chain` (screens/activity-detail.tsx), as
 * johba's Activity reads it (lib/flat-home.ts, readFlatActivity): a payment of the wallet's, or of
 * a team Safe's through it, by its SafeTx hash, from the moment the wallet records it. */
export function FlatDetail(props: { chain: number; safe: Address; id: string }) {
  const { chain, safe, id } = props
  const read = (db: IDBDatabase) =>
    connectFlat()
      .then((local) => readFlatActivity(db, local, safe))
      .then((l) => l.entries.find((e) => e.id === id) ?? null)
  return <ActivityDetail chain={chain} safe={safe} on={chain} id={id} read={read} missing={SHELL_TEXTS.missing} />
}

/** The routes of the wallet's own Safe on its network (Routes): our Send on johba's payment path,
 * and his pending screen while a payment blocks the next (blocksNext);
 * his Activity and token pages, and a transaction's
 * details over his Activity's entry; Add a Safe and a Safe's signers on the wallet's port and reads
 * (wallet-team.tsx); Connected sites, the sites connected to the wallet's Safe in this window,
 * from any Safe's home (flat-sites.tsx). A team Safe's on the wallet's network: Send through the
 * team port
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
      const wallet = mine(chain, safe) ? w.account : { ...w.account, safe }
      return rest[0] === 'tx' && rest[1] ? (
        <FlatDetail key={`${safe}/activity/tx/${rest[1]}`} chain={chain} safe={wallet.safe} id={decodeURIComponent(rest[1])} />
      ) : (
        <FlatActivity key={safe} wallet={wallet} chain={chain} />
      )
    },
    token: (chain, safe, token) => (mine(chain, safe) ? <FlatToken wallet={w.account} chain={chain} token={token} network={flatNetworkName(chain)} /> : null),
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
  // checked automatically (read-only) at once and every RECHECK_MS, as its pending screen does
  // where that shows: once recorded the wallet is read again, and Home with it, so an
  // already-executed payment doesn't stay stuck under "Pending" when reopened later (#324)
  // an earlier payment in a block, beside a later one that waits, is checked here on every screen
  const earlier = w?.pending?.other?.included ? w.pending.other : undefined
  const pending = earlier ?? (w?.pending && (w.pending.included || w.account.nonce > w.pending.nonce) ? w.pending : undefined)
  const p = props.path.split('/').filter(Boolean)
  const onPending = !!w && p[0] === 'safe' && Number(p[1]) === w.chain && isAddress(p[2] ?? '') && isAddressEqual(p[2] as Address, w.account.safe) && p[3] === 'send'
  const [recorded, setRecorded] = useState(0)
  useEffect(() => {
    if (!w || !pending || (onPending && !earlier)) return
    let live = true
    const check = () =>
      checkWaiting(env, w, pending).then((done) => {
        if (!live || !done) return
        setRecorded((n) => n + 1)
        props.reload()
      })
    void check()
    const timer = setInterval(check, RECHECK_MS)
    return () => {
      live = false
      clearInterval(timer)
    }
  }, [env, pending?.hash, !pending?.included, onPending])
  if (!ready)
    return (
      <Screen title="Winterlock Wallet">
        <p class="t-muted">Opening wallet…</p>
      </Screen>
    )
  return (
    <ReadAgainContext.Provider value={(w?.ended ?? 0) + recorded}>
      {/* under the site bar, or the screen bar where there is none: a transaction going out (submit-strip.tsx) */}
      <HeaderStrip.Provider value={<SubmitStrip />}>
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

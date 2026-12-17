// The flat wallet on the test networks, in our screens (screens/router.tsx): once
// browser-wallet.tsx has read and checked the wallet, the router under the app's context, the
// wallet's Safe as the browser's own (lib/solo.ts: its 1-of-1 Safe is "your Winterlock Wallet"),
// the switcher in the screen bar, and johba's site bar and requests on Home. What the wallet does
// its own way stays johba's: Send and a pending payment (wallet-send.tsx), Activity and a token's
// page (flat-home.tsx), and his setup flow before there is a wallet (browser-wallet.tsx).

import type { ComponentChildren, VNode } from 'preact'
import { useEffect, useMemo, useState } from 'preact/hooks'
import { isAddressEqual } from 'viem'
import { AppContext, type AppState } from '../app'
import { flatNetwork } from '../lib/account-networks'
import { flatNetworkName, flatRpcUrl } from '../lib/flat-networks'
import type { FlatAccount } from '../lib/flat-owner'
import { addSafe } from '../lib/safe-list'
import { HeaderAlerts, HeaderExtra, Screen, SiteSlot } from '../ui'
import { useWallet } from '../wallet-context'
import { FlatActivity, FlatToken } from './flat-home'
import { type Routes, route } from './router'
import { SafeSwitch } from './switcher'

/** The wallet as browser-wallet.tsx read and checked it, with johba's screens and slots for it. */
export interface ShellWallet {
  account: FlatAccount
  chain: number
  /** a payment or a site's call waits: johba's pending screen, whatever the route */
  pending: boolean
  /** johba's Send, and his pending screen (wallet-send.tsx) */
  send: VNode
  /** johba's site bar (FlatSiteBar), and a site's request (FlatSiteAsk), on Home */
  siteBar: ComponentChildren
  asks: ComponentChildren
  /** the last payment's outcome (TransferResult), on Home */
  outcome?: ComponentChildren
}

/** The routes of the wallet's own Safe on its network (Routes): johba's Send, Activity and token
 * pages; none for another Safe, nor Add a Safe or a Safe's signers yet. */
export function walletRoutes(w: Pick<ShellWallet, 'account' | 'chain' | 'send'>): Routes {
  const mine = (chain: number, safe: string) => chain === w.chain && isAddressEqual(safe as `0x${string}`, w.account.safe)
  return {
    full: false,
    send: (chain, safe) => (mine(chain, safe) ? w.send : null),
    activity: (chain, safe) => (mine(chain, safe) ? <FlatActivity wallet={w.account} chain={chain} /> : null),
    token: (chain, safe, token) => (mine(chain, safe) ? <FlatToken wallet={w.account} chain={chain} token={token} network={flatNetworkName(chain)} /> : null),
  }
}

/** Before the wallet is read (Settings): no Safe's screen. */
const NO_WALLET: Routes = { full: false, send: () => null, activity: () => null, token: () => null }

/** The wallet's screen at `path`. `wallet`: none on Settings, which opens before the wallet is read
 * (browser-wallet.tsx). `reload`: read the wallet again, keeping the screen. */
export function WalletShell(props: { path: string; wallet: ShellWallet | null; reload: () => void }) {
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
  if (!ready)
    return (
      <Screen title="Winterlock Wallet">
        <p class="t-muted">Opening wallet…</p>
      </Screen>
    )
  return <ShellView app={app} path={props.path} wallet={w} />
}

/** The router under the app's context (`app`, the wallet's owner its account), the switcher in
 * the screen bar, a site's request under it, and on Home the site bar and the last payment's
 * outcome; johba's pending screen in place of any route while a payment waits. */
export function ShellView(props: { app: AppState; path: string; wallet: ShellWallet | null }) {
  const w = props.wallet
  return (
    <AppContext.Provider value={props.app}>
      <HeaderExtra.Provider value={<SafeSwitch />}>
        <HeaderAlerts.Provider value={w?.asks}>
          <SiteSlot.Provider value={w ? { bar: <>{w.siteBar}{w.outcome && <div style={{ padding: 'var(--space-4) var(--screen-side) 0' }}>{w.outcome}</div>}</> } : null}>
            {w?.pending ? w.send : route(props.path, props.app.safeAccount, w ? walletRoutes(w) : NO_WALLET)}
          </SiteSlot.Provider>
        </HeaderAlerts.Provider>
      </HeaderExtra.Provider>
    </AppContext.Provider>
  )
}

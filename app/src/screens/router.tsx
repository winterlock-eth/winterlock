// The screens' router, for the play page's catalog (play/catalog.tsx) and the flat wallet on the
// test networks (screens/wallet-shell.tsx): a route's screen, given what each puts where they
// differ (Routes). The catalog has every screen, on its sample data and stand-ins; the wallet has
// Home, Receive, Settings, a Safe's Details, what waits and a queued transaction's review, and
// johba's flat Send, Activity and token pages, until the slices after it wire the rest.

import type { VNode } from 'preact'
import { useContext, useEffect, useState } from 'preact/hooks'
import { type Address, isAddressEqual } from 'viem'
import { useApp } from '../app'
import { type Chosen, currentSafe } from '../lib/current'
import { chosenKey, keepKnown, knownKey, lastKnown } from '../lib/last-known'
import type { Hex, SafeAccount } from '../lib/db'
import { joinedSafes } from '../lib/safe-list'
import { waitingForYou } from '../lib/waiting-badge'
import { BAR_TEXTS, Screen, go } from '../ui'
import { BatchScreen } from './batch'
import { ConnectedSites, DappAskScreen } from './dapp-ask'
import { type JoinPort, JoinPage } from './join'
import { Welcome } from './onboarding'
import { Receive } from './receive'
import { WordsPage } from './recovery-words'
import { InspectSafe } from './safe-ask'
import { OwnWaitingContext, SafeScreen } from './safe-home'
import { WaitsForYouContext, readWaitsNow } from './switcher'
import { AddDeviceView, JoinView, KeyGone, SAMPLE_CODE, SAMPLE_JOIN } from './device-join'
import { DevicesView, RemoveView, SAMPLE_DEVICES } from './devices'
import { SecurityPage } from './security'
import { Settings } from './settings'
import { routeNetwork } from './token'
import { type TxActions, TxScreen } from './transaction'
import { WalletConnectPanel } from './walletconnect'

/** What the catalog and the wallet each put on a route where they differ. A handler that gives
 * null has no screen there: the route opens Home. */
export interface Routes {
  /** the catalog: every screen, also those the wallet doesn't have yet (the welcome, the recovery
   * words, a site's request, Security's samples, a Safe's check, a transaction, a batch, Connected
   * sites but where the wallet lists its own); the wallet: false */
  full: boolean
  /** Send, its list or its form on a token: `rest`, the route after /send */
  send(chain: number, safe: Address, rest: string[]): VNode | null
  /** Activity, filtered, or an entry of it: `rest`, the route after /activity */
  activity(chain: number, safe: Address, rest: string[]): VNode | null
  /** a token's page: `token`, "native" or its address; `on`, the network it is on where it is another */
  token(chain: number, safe: Address, token: string, on: number | undefined): VNode | null
  /** a Safe's signers and threshold, where there is a screen for them */
  owners?(chain: number, safe: Address): VNode
  /** Connected sites' list, where the wallet has one (screens/flat-sites.tsx), and in the catalog
   * where it gives the wallet's; else the catalog's is the extension's sites and WalletConnect's dapps */
  sites?(chain: number, safe: Address): VNode | null
  /** a queued transaction's review, in the wallet, and in the catalog where it gives its own (else
   * the catalog has it on every Safe, read-only): `hash`, its SafeTx hash; `home`, the network of
   * the Home it was opened from, where that is another */
  tx?(chain: number, safe: Address, hash: Hex, home: number | undefined): VNode | null
  /** Add a Safe's port, where Add a Safe is: the catalog's sample (play/states-join.ts), the
   * wallet's (screens/wallet-team.tsx) */
  join?: JoinPort
  /** a route with no screen: the catalog says it is retired; the wallet opens Home */
  none?(): VNode
}

/** The screen at `path` (the route after #), for the browser's owner (`device`, none before there
 * is one). */
export function route(path: string, device: SafeAccount | null, routes: Routes): VNode {
  const p = path.split('/').filter(Boolean)
  const full = routes.full
  const none = () => routes.none?.() ?? <Home />
  if (full && !device && !p.length) return <Welcome fixture />
  if (full && p[0] === 'flat') return <Screen title="Local wallet"><p>Open the local app to create a wallet.</p></Screen>
  // Settings' Password and lock opens Security's screens, which go back to Settings
  if (p[0] === 'settings' && (p[1] === 'lock' || p[1] === 'password')) return <SecurityPage key={path} p={p} />
  if (p[0] === 'settings') return <Settings at={p[1]} />
  // Security, from the bar's menu: every group and change, with sample data (screens/security.tsx);
  // the wallet's, This browser alone, opens before the router (wallet.tsx)
  if (full && p[0] === 'security' && p[1] === 'devices' && (p[3] === 'remove' || p[3] === 'removed'))
    return <RemoveView key={path} read={SAMPLE_DEVICES} block={p[2]} done={p[3] === 'removed'} onRemove={() => go(`/security/devices/${p[2]}/removed`)} />
  if (full && p[0] === 'security' && p[1] === 'devices' && ['add', 'review', 'added'].includes(p[2]))
    return <AddDeviceView key={path} chain={SAMPLE_JOIN.chain} code={SAMPLE_CODE} answer="" done={p[2] === 'added'} onAnswer={() => {}} onNext={() => {}}
      device={p[2] === 'review' ? { ...SAMPLE_JOIN, type: 'leanSphincs160', material: `0x${'11'.repeat(32)}` } : undefined} onAdd={() => go('/security/devices/added')} />
  if (full && p[0] === 'security' && p[1] === 'devices' && ['join', 'answer', 'stale'].includes(p[2]))
    return <JoinView key={path} code="" joining={p[2] === 'join' ? undefined : SAMPLE_JOIN} stale={p[2] === 'stale'} onCode={() => {}} onNext={() => {}} onAnother={() => {}} />
  if (full && p[0] === 'security' && p[1] === 'devices' && p[2] === 'gone') return <KeyGone key={path} chain={SAMPLE_JOIN.chain} safe={SAMPLE_JOIN.safe} joined onCheck={() => {}} />
  if (full && p[0] === 'security' && p[1] === 'devices') return <DevicesView key={path} read={SAMPLE_DEVICES} block={p[2]} />
  if (full && p[0] === 'security') return <SecurityPage key={path} p={p} />
  // setup's recovery words and their check, before there is a wallet (screens/recovery-words.tsx)
  if (full && p[0] === 'words') return <WordsPage key={path} p={p} />
  if (full && device && p[0] === 'dapp') return <DappAskScreen />
  // Add a Safe, from the switcher's menu: found or by address, then this browser's key for it (screens/join.tsx)
  if (routes.join && device && p[0] === 'join') return <JoinPage key={path} p={p} owner={device.owner} port={routes.join} />
  if (full && device && p[0] === 'safe' && p[1] && p[2] && p[3] === 'check') {
    return <InspectSafe key={path} safe={p[2]} chain={p[1]} owner={device.owner} />
  }
  if (device && p[0] === 'safe' && p[1] && p[2]) return safePage(p, routes) ?? none()
  if (device && !p.length) return <Home />
  return full ? <Screen title="Design preview"><p>This screen has been retired.</p></Screen> : none()
}

/** The home: the chosen Safe (lib/current.ts), or the owner's screen while there is none. On the
 * way back (Settings, Receive, a token's page), the choice this page kept for the signer
 * (lib/last-known.ts) at once, never "Opening…", and read again; kept anew once read. */
export function Home() {
  const app = useApp()
  const owner = app.safeAccount?.owner
  const key = chosenKey(app.env.db, owner)
  const readWaits = useContext(WaitsForYouContext)
  const readOwn = useContext(OwnWaitingContext)
  const [read, setRead] = useState<{ key: string; chosen: Chosen | null }>()
  useEffect(() => {
    const db = app.env.db
    const cold = !lastKnown(key)
    joinedSafes(db)
      .then((l) => currentSafe(db, l))
      .then(async (chosen) => {
        // the first open: "Opening…" stays until what waits is read too (the badge's count and the
        // wallet's own payment), so Home's first frame places its pending block where it stays: local
        // reads only. The wallet counts its team Safes over the network (wallet-team.tsx,
        // walletWaits), which never holds Home; that count comes in after, as it always did
        if (chosen && cold)
          await Promise.all([
            readWaits === waitingForYou ? readWaitsNow(db, readWaits) : undefined,
            readOwn(db).then((l) => keepKnown(knownKey('own', chosen.chain, chosen.safe, owner), l.filter((w) => w.chain === chosen.chain && isAddressEqual(w.safe, chosen.safe)))),
          ]).catch(() => {})
        return chosen
      })
      .then(
        (chosen) => {
          if (chosen) keepKnown(key, chosen)
          setRead({ key, chosen })
        },
        () => setRead({ key, chosen: null }),
      )
  }, [key])
  const chosen = read?.key === key ? read.chosen : lastKnown<Chosen>(key)
  if (chosen === undefined)
    return (
      <Screen title="Winterlock">
        <p class="t-muted">Opening…</p>
      </Screen>
    )
  return chosen ? <SafeHome chain={chosen.chain} safe={chosen.safe} /> : <Screen title="Design preview"><p>No sample Safe.</p></Screen>
}

/** A Safe's home, started afresh for another Safe. */
function SafeHome(props: { chain: number; safe: `0x${string}` }) {
  return <SafeScreen key={`${props.chain}/${props.safe}`} chain={props.chain} safe={props.safe} />
}

/** Connected sites, from the bar's menu on a Safe's home: the sites connected through the
 * extension, then the dapps through WalletConnect; in the wallet, its own `list` (Routes.sites). */
function SitesScreen(props: { chain: number; safe: `0x${string}`; list?: VNode | null }) {
  return (
    <Screen title={BAR_TEXTS.sites} back={`/safe/${props.chain}/${props.safe}`} testid="home-sites">
      {props.list ?? <ConnectedSites here={{ chain: props.chain, safe: props.safe }} untitled />}
      {!props.list && <WalletConnectPanel />}
    </Screen>
  )
}

/** A queued transaction's review, started afresh for another transaction or Safe; `act`, the
 * host's Sign and Send where it signs. */
export const txScreen = (chain: number, safe: Address, hash: Hex, home?: number, act?: TxActions) => <TxScreen key={`${chain}/${safe}/${hash}`} chain={chain} safe={safe} hash={hash} home={home} act={act} />

function safePage(p: string[], routes: Routes): VNode | null {
  const chain = Number(p[1])
  const safe = p[2] as `0x${string}`
  const full = routes.full
  // keyed, so going from one transaction or Safe to another starts the screen afresh
  if (p[3] === 'tx' && p[4]) {
    const home = p[5] === 'home' ? routeNetwork(p[6]) : undefined
    return routes.tx ? (routes.tx(chain, safe, p[4] as Hex, home) ?? null) : full ? txScreen(chain, safe, p[4] as Hex, home) : null
  }
  if (p[3] === 'token' && p[4]) return routes.token(chain, safe, p[4], routeNetwork(p[5]))
  if (p[3] === 'send') return routes.send(chain, safe, p.slice(4))
  if (p[3] === 'owners') return routes.owners?.(chain, safe) ?? null
  if (full && p[3] === 'batch') return <BatchScreen key={`${chain}/${safe}/batch`} chain={chain} safe={safe} />
  if (p[3] === 'activity') return routes.activity(chain, safe, p.slice(4))
  if (p[3] === 'receive') return <Receive key={`${chain}/${safe}/receive/${p[4] ?? ''}`} chain={chain} safe={safe} move={p[4] === 'move'} />
  // the waiting screen; after it, home/{chain ID}: the network of the Home whose Review opened it
  if (p[3] === 'waiting') return <SafeScreen key={`${chain}/${safe}/waiting`} chain={chain} safe={safe} view="waiting" home={p[4] === 'home' ? routeNetwork(p[5]) : undefined} />
  if (p[3] === 'details') return <SafeScreen key={`${chain}/${safe}/details`} chain={chain} safe={safe} view="details" />
  if (p[3] === 'sites' && (full || routes.sites)) return <SitesScreen key={`${chain}/${safe}/sites`} chain={chain} safe={safe} list={routes.sites?.(chain, safe)} />
  if (p[3] !== undefined && !full) return null
  return <SafeHome key={`${chain}/${safe}`} chain={chain} safe={safe} />
}

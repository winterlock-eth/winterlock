// Only the design catalog renders the old multi-account screens, with
// seeded fake records and the non-signing stand-in core. It has no boot
// path in main.tsx, and no wallet or worker credentials.
import { useEffect, useState } from 'preact/hooks'
import { AppContext, useApp } from '../app'
import { type SafeAccount, getSafeAccount } from '../lib/db'
import { type Chosen, currentSafe } from '../lib/current'
import { startDapps } from '../lib/dapp-ext'
import { joinedSafes } from '../lib/safe-list'
import { startSiteHere } from '../lib/site-here'
import { BAR_TEXTS, HeaderAlerts, HeaderExtra, Screen, ScreenDb, SiteSlot } from '../ui'
import { ActivityScreen, activityRoute } from '../screens/activity'
import { ActivityDetail } from '../screens/activity-detail'
import { BatchScreen } from '../screens/batch'
import { AskBar, ConnectedSites, DappAskScreen } from '../screens/dapp-ask'
import { RefusedBar } from '../screens/dapp-refused'
import { VaultGate } from '../screens/lock'
import { Welcome } from '../screens/onboarding'
import { OwnersScreen } from '../screens/owners'
import { Receive } from '../screens/receive'
import { WordsPage } from '../screens/recovery-words'
import { JoinPage } from '../screens/join'
import { InspectSafe } from '../screens/safe-ask'
import { SafeScreen } from '../screens/safe-home'
import { TokenScreen, routeNetwork } from '../screens/token'
import { SiteBar } from '../screens/site-bar'
import { Settings } from '../screens/settings'
import { SecurityPage } from '../screens/security'
import { SafeSwitch } from '../screens/switcher'
import { TxScreen } from '../screens/transaction'
import { WalletConnectPanel } from '../screens/walletconnect'
import { WalletContext } from '../wallet-context'
import { standInCore } from './core'
import { CatalogSend } from './catalog-send'
import { JOIN_SAMPLE } from './states-join'
import { TEAM_SIGNERS } from './states-team'

export function Catalog({ db }: { db: IDBDatabase }) {
  const [env] = useState(() => ({ db, core: standInCore() }))
  const [device, setDevice] = useState<SafeAccount | null>()
  const [path, setPath] = useState(location.hash.slice(1))
  const reload = async () => setDevice((await getSafeAccount(db)) ?? null)
  useEffect(() => {
    void reload()
    const navigate = () => setPath(location.hash.slice(1))
    addEventListener('hashchange', navigate)
    return () => removeEventListener('hashchange', navigate)
  }, [])
  useEffect(() => {
    if (!device) return
    const listening = startDapps(env, () => device)
    return () => {
      void listening.then((stop) => stop())
    }
  }, [device, env])
  // the site in the window's active tab, for the site bar (lib/site-here.ts)
  useEffect(() => {
    let closed = false
    let stop: (() => void) | undefined
    void startSiteHere().then((close) => (closed ? close() : (stop = close)), () => {})
    return () => {
      closed = true
      stop?.()
    }
  }, [])
  if (device === undefined) return null
  return (
    <AppContext.Provider value={{ env, safeAccount: device, reload }}>
      <WalletContext.Provider value={{ env }}>
        <ScreenDb.Provider value={db}>
          {device ? (
            <VaultGate path={path}>
              <HeaderExtra.Provider value={<SafeSwitch />}>
                <HeaderAlerts.Provider value={<><AskBar /><RefusedBar /></>}>
                  <SiteSlot.Provider value={{ bar: <SiteBar /> }}>{page(path, device)}</SiteSlot.Provider>
                </HeaderAlerts.Provider>
              </HeaderExtra.Provider>
            </VaultGate>
          ) : page(path, device)}
        </ScreenDb.Provider>
      </WalletContext.Provider>
    </AppContext.Provider>
  )
}

export function page(path: string, device: SafeAccount | null) {
  const p = path.split('/').filter(Boolean)
  if (!device && !p.length) return <Welcome fixture />
  if (p[0] === 'flat') return <Screen title="Local wallet"><p>Open the local app to create a wallet.</p></Screen>
  // Settings' Password and lock opens Security's screens, which go back to Settings
  if (p[0] === 'settings' && (p[1] === 'lock' || p[1] === 'password')) return <SecurityPage key={path} p={p} />
  if (p[0] === 'settings') return <Settings at={p[1]} />
  // Security, from the bar's menu: every group and change, with sample data (screens/security.tsx)
  if (p[0] === 'security') return <SecurityPage key={path} p={p} />
  // setup's recovery words and their check, before there is a wallet (screens/recovery-words.tsx)
  if (p[0] === 'words') return <WordsPage key={path} p={p} />
  if (device && p[0] === 'dapp') return <DappAskScreen />
  // Add a Safe, from the switcher's menu: found or by address, then this browser's key for it (screens/join.tsx)
  if (device && p[0] === 'join') return <JoinPage key={path} p={p} owner={device.owner} sample={JOIN_SAMPLE} />
  if (device && p[0] === 'safe' && p[1] && p[2] && p[3] === 'check') {
    return <InspectSafe key={path} safe={p[2]} chain={p[1]} owner={device.owner} />
  }
  if (device && p[0] === 'safe' && p[1] && p[2]) return safePage(p)
  if (device && !p.length) return <Home />
  return <Screen title="Design preview"><p>This screen has been retired.</p></Screen>
}

/** The home: the chosen Safe (lib/current.ts), or the owner's screen while there is none. */
function Home() {
  const app = useApp()
  const [chosen, setChosen] = useState<Chosen | null | undefined>(undefined)
  useEffect(() => {
    joinedSafes(app.env.db)
      .then((l) => currentSafe(app.env.db, l))
      .then(setChosen, () => setChosen(null))
  }, [])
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
 * extension, then the dapps through WalletConnect. */
function SitesScreen(props: { chain: number; safe: `0x${string}` }) {
  return (
    <Screen title={BAR_TEXTS.sites} back={`/safe/${props.chain}/${props.safe}`} testid="home-sites">
      <ConnectedSites here={{ chain: props.chain, safe: props.safe }} untitled />
      <WalletConnectPanel />
    </Screen>
  )
}

function safePage(p: string[]) {
  const chain = Number(p[1])
  const safe = p[2] as `0x${string}`
  // keyed, so going from one transaction or Safe to another starts the screen afresh
  if (p[3] === 'tx' && p[4]) return <TxScreen key={`${chain}/${safe}/${p[4]}`} chain={chain} safe={safe} hash={p[4] as `0x${string}`} home={p[5] === 'home' ? routeNetwork(p[6]) : undefined} />
  if (p[3] === 'token' && p[4]) return <TokenScreen key={`${chain}/${safe}/token/${p.slice(4).join('/')}`} chain={chain} safe={safe} token={p[4]} on={routeNetwork(p[5])} />
  // Send's list, or its form on a token, through the catalog's own port (play/catalog-send.tsx)
  if (p[3] === 'send') return <CatalogSend key={p.join('/')} chain={chain} safe={safe} rest={p.slice(4)} />
  // owners/a and owners/b: Q235's looks, with the play page's signers (play/states-team.ts)
  if (p[3] === 'owners') return <OwnersScreen key={`${chain}/${safe}/owners/${p[4] ?? ''}`} chain={chain} safe={safe} look={p[4] === 'a' || p[4] === 'b' ? { look: p[4], signers: TEAM_SIGNERS } : undefined} />
  if (p[3] === 'batch') return <BatchScreen key={`${chain}/${safe}/batch`} chain={chain} safe={safe} />
  // Activity, from a token's page filtered to that token on its network (screens/activity.tsx, activityRoute)
  if (p[3] === 'activity' && p[4] === 'tx' && p[5]) return <ActivityDetail key={p.join('/')} chain={chain} safe={safe} on={routeNetwork(p[6]) ?? chain} id={decodeURIComponent(p[5])} />
  if (p[3] === 'activity') return <ActivityScreen key={`${chain}/${safe}/activity/${p.slice(4).join('/')}`} chain={chain} safe={safe} filter={activityRoute(p.slice(4), chain)} />
  if (p[3] === 'receive') return <Receive key={`${chain}/${safe}/receive/${p[4] ?? ''}`} chain={chain} safe={safe} move={p[4] === 'move'} />
  // the waiting screen; after it, home/{chain ID}: the network of the Home whose Review opened it
  if (p[3] === 'waiting') return <SafeScreen key={`${chain}/${safe}/waiting`} chain={chain} safe={safe} view="waiting" home={p[4] === 'home' ? routeNetwork(p[5]) : undefined} />
  if (p[3] === 'details') return <SafeScreen key={`${chain}/${safe}/details`} chain={chain} safe={safe} view="details" />
  if (p[3] === 'sites') return <SitesScreen key={`${chain}/${safe}/sites`} chain={chain} safe={safe} />
  return <SafeHome key={`${chain}/${safe}`} chain={chain} safe={safe} />
}

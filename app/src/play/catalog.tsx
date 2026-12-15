// Only the design catalog renders the old multi-account screens, with
// seeded fake records and the non-signing stand-in core. It has no boot
// path in main.tsx, and no wallet or worker credentials.
import { useEffect, useState } from 'preact/hooks'
import { AppContext, useApp } from '../app'
import { type AdminDeviceRecord, getAdminDevice } from '../lib/db'
import { type Chosen, currentSafe } from '../lib/current'
import { joinedSafes } from '../lib/admin-join'
import { BAR_TEXTS, Screen, ScreenDb } from '../ui'
import { AdminJoin } from '../screens/admin-join'
import { AdminHome } from '../screens/admin'
import { ReadAdminKey } from '../screens/setup'
import { Welcome } from '../screens/onboarding'
import { ActivityScreen } from '../screens/activity'
import { BatchScreen } from '../screens/batch'
import { ConnectedSites, DappAskScreen } from '../screens/dapp-ask'
import { OwnersScreen } from '../screens/owners'
import { Receive } from '../screens/receive'
import { SafeScreen } from '../screens/safe-home'
import { TokenScreen, routeToken } from '../screens/token'
import { Send } from '../screens/send'
import { Settings } from '../screens/settings'
import { TxScreen } from '../screens/transaction'
import { WalletConnectPanel } from '../screens/walletconnect'
import { WalletContext } from '../wallet-context'
import { standInCore } from './core'

export function Catalog({ db }: { db: IDBDatabase }) {
  const [env] = useState(() => ({ db, core: standInCore() }))
  const [device, setDevice] = useState<AdminDeviceRecord | null>()
  const [path, setPath] = useState(location.hash.slice(1))
  const reload = async () => setDevice((await getAdminDevice(db)) ?? null)
  useEffect(() => {
    void reload()
    const navigate = () => setPath(location.hash.slice(1))
    addEventListener('hashchange', navigate)
    return () => removeEventListener('hashchange', navigate)
  }, [])
  if (device === undefined) return null
  return (
    <AppContext.Provider value={{ env, adminDevice: device, reload }}>
      <WalletContext.Provider value={{ env }}>
        <ScreenDb.Provider value={db}>
          {page(path, device)}
        </ScreenDb.Provider>
      </WalletContext.Provider>
    </AppContext.Provider>
  )
}

export function page(path: string, device: AdminDeviceRecord | null) {
  const p = path.split('/').filter(Boolean)
  if (p[0] === 'settings') return <Settings at={p[1]} />
  if (!device && !p.length) return <Welcome />
  if (!device && path === '/setup/key') return <ReadAdminKey />
  if (device && path === '/owner') return <AdminHome back="/" />
  if (device && p[0] === 'join') return p[1] === 'first'
    ? <AdminJoin key="first" first />
    : <AdminJoin key={path} safe={p[1]} chain={p[2]} />
  if (device && p[0] === 'dapp') return <DappAskScreen />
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
  if (p[3] === 'tx' && p[4]) return <TxScreen key={`${chain}/${safe}/${p[4]}`} chain={chain} safe={safe} hash={p[4] as `0x${string}`} />
  if (p[3] === 'send')
    return (
      <Send
        key={`${chain}/${safe}/send/${p[4] ?? ''}/${p[5] ?? ''}`}
        chain={chain}
        safe={safe}
        token={p[4] === 'token' && p[5] ? routeToken(p[5]) : undefined}
        nonce={/^\d+$/.test(p[4] ?? '') ? Number(p[4]) : undefined}
        replaces={/^0x[0-9a-fA-F]{64}$/.test(p[5] ?? '') ? (p[5] as `0x${string}`) : undefined}
      />
    )
  if (p[3] === 'token' && p[4]) return <TokenScreen key={`${chain}/${safe}/token/${p[4]}`} chain={chain} safe={safe} token={p[4]} />
  if (p[3] === 'owners') return <OwnersScreen key={`${chain}/${safe}/owners`} chain={chain} safe={safe} />
  if (p[3] === 'batch') return <BatchScreen key={`${chain}/${safe}/batch`} chain={chain} safe={safe} />
  if (p[3] === 'activity') return <ActivityScreen key={`${chain}/${safe}/activity`} chain={chain} safe={safe} />
  if (p[3] === 'receive') return <Receive key={`${chain}/${safe}/receive/${p[4] ?? ''}`} chain={chain} safe={safe} move={p[4] === 'move'} />
  if (p[3] === 'waiting') return <SafeScreen key={`${chain}/${safe}/waiting`} chain={chain} safe={safe} view="waiting" />
  if (p[3] === 'details') return <SafeScreen key={`${chain}/${safe}/details`} chain={chain} safe={safe} view="details" />
  if (p[3] === 'sites') return <SitesScreen key={`${chain}/${safe}/sites`} chain={chain} safe={safe} />
  return <SafeHome key={`${chain}/${safe}`} chain={chain} safe={safe} />
}

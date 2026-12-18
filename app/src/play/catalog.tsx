// Only the design catalog renders the old multi-account screens, with
// seeded fake records and the non-signing stand-in core. It has no boot
// path in main.tsx, and no wallet or worker credentials.
import { useEffect, useState } from 'preact/hooks'
import { AppContext } from '../app'
import { type SafeAccount, getSafeAccount } from '../lib/db'
import { startDapps } from '../lib/dapp-ext'
import { startSiteHere } from '../lib/site-here'
import { HeaderAlerts, HeaderExtra, ScreenDb, SiteSlot } from '../ui'
import { ActivityScreen, activityRoute } from '../screens/activity'
import { ActivityDetail } from '../screens/activity-detail'
import { AskBar } from '../screens/dapp-ask'
import { RefusedBar } from '../screens/dapp-refused'
import { VaultGate } from '../screens/lock'
import { OwnersScreen } from '../screens/owners'
import { type Routes, route } from '../screens/router'
import { TokenScreen, routeNetwork } from '../screens/token'
import { SiteBar } from '../screens/site-bar'
import { OwnWaitingContext } from '../screens/safe-home'
import { SafeSwitch } from '../screens/switcher'
import { WalletContext } from '../wallet-context'
import { standInCore } from './core'
import { CatalogSend, CatalogTx, standInWaiting } from './catalog-send'
import { JOIN_GRANT, JOIN_SAMPLE } from './states-join'
import { TEAM, TEAM_SIGNERS } from './states-team'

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
                  <SiteSlot.Provider value={{ bar: <SiteBar /> }}>
                    {/* the payment sent when gas is low, on Home's block (play/catalog-send.tsx) */}
                    <OwnWaitingContext.Provider value={standInWaiting}>{page(path, device)}</OwnWaitingContext.Provider>
                  </SiteSlot.Provider>
                </HeaderAlerts.Provider>
              </HeaderExtra.Provider>
            </VaultGate>
          ) : page(path, device)}
        </ScreenDb.Provider>
      </WalletContext.Provider>
    </AppContext.Provider>
  )
}

/** What the catalog puts where the wallet puts its own (screens/router.tsx): Send through the
 * catalog's port, Activity and a token's page over Safe's service and the sample chain, a Team
 * Safe's signers with each one's kind, and Add a Safe's sample. */
const CATALOG: Routes = {
  full: true,
  // Send's list, or its form on a token, through the catalog's own port (play/catalog-send.tsx)
  send: (chain, safe, rest) => <CatalogSend key={['safe', chain, safe, 'send', ...rest].join('/')} chain={chain} safe={safe} rest={rest} />,
  // Activity, from a token's page filtered to that token on its network (screens/activity.tsx, activityRoute)
  activity: (chain, safe, rest) =>
    rest[0] === 'tx' && rest[1] ? (
      <ActivityDetail key={['safe', chain, safe, 'activity', ...rest].join('/')} chain={chain} safe={safe} on={routeNetwork(rest[2]) ?? chain} id={decodeURIComponent(rest[1])} />
    ) : (
      <ActivityScreen key={`${chain}/${safe}/activity/${rest.join('/')}`} chain={chain} safe={safe} filter={activityRoute(rest, chain)} />
    ),
  token: (chain, safe, token, on) => <TokenScreen key={`${chain}/${safe}/token/${[token, ...(on === undefined ? [] : [on])].join('/')}`} chain={chain} safe={safe} token={token} on={on} />,
  // the Team Safe's with each signer's kind, the play page's stand-ins (play/states-team.ts)
  owners: (chain, safe) => <OwnersScreen key={`${chain}/${safe}/owners`} chain={chain} safe={safe} kinds={safe.toLowerCase() === TEAM.toLowerCase() ? TEAM_SIGNERS : undefined} />,
  // a queued transaction's review, its Sign and Send stand-ins where the play page sets them
  tx: (chain, safe, hash, home) => <CatalogTx key={`${chain}/${safe}/${hash}`} chain={chain} safe={safe} hash={hash} home={home} />,
  // the sample; with the wallet's grant where a state asks for it (play/states-join.ts, JOIN_GRANT)
  get join() {
    return JOIN_GRANT.on ? { ...JOIN_SAMPLE, grant: async () => {} } : JOIN_SAMPLE
  },
}

/** The catalog's screen at `path` (screens/router.tsx). */
export function page(path: string, device: SafeAccount | null) {
  return route(path, device, CATALOG)
}

// Only the design catalog renders the old multi-account screens, with
// seeded fake records and the non-signing stand-in core. It has no boot
// path in main.tsx, and no wallet or worker credentials.
import { useEffect, useState } from 'preact/hooks'
import { AppContext } from '../app'
import { type SafeAccount, getSafeAccount } from '../lib/db'
import { asks, startDapps, watchAsks } from '../lib/dapp-ext'
import { startSiteHere } from '../lib/site-here'
import { BarSheet, HeaderAlerts, HeaderExtra, HeaderSheet, HeaderStrip, ScreenDb, SiteSlot } from '../ui'
import { ActivityScreen, BACK, activityRoute } from '../screens/activity'
import { ActivityDetail } from '../screens/activity-detail'
import { AskBar } from '../screens/dapp-ask'
import { RefusedBar } from '../screens/dapp-refused'
import { VaultGate } from '../screens/lock'
import { OwnersScreen } from '../screens/owners'
import { type Routes, route } from '../screens/router'
import { Welcome } from '../screens/onboarding'
import { HAVE_ROUTE, HaveWallet, Intro, introAt } from '../screens/side-doors'
import { ReadyOver } from '../screens/ready-over'
import { TokenScreen, routeNetwork } from '../screens/token'
import { ctxFor } from '../lib/chain'
import { FlatReader } from '../screens/flat-site-review'
import { FlatConnectedSites, FlatSiteAsk, FlatSiteBar, flatAskTitle, isFullSiteAsk } from '../screens/flat-sites'
import { SiteBar } from '../screens/site-bar'
import { OwnWaitingContext } from '../screens/safe-home'
import { SafeSwitch } from '../screens/switcher'
import { SubmitStrip, useSubmitStrip } from '../screens/submit-strip'
import { FlatDetail, flatHistory, flatTokenPage } from '../screens/wallet-shell'
import { WalletContext } from '../wallet-context'
import { standInCore } from './core'
import { WordsReminder } from '../screens/own-words'
import { SETUP_STEP, SETUP_STEP_ROUTE, SetupSteps } from './setup-steps'
import { CatalogSend, CatalogTx, standInWaiting } from './catalog-send'
import { FLAT_TOKEN, SITE_ASK } from './states'
import { JOIN_GRANT, JOIN_SAMPLE, joinSample } from './states-join'
import { TEAM, TEAM_SIGNERS } from './states-team'
import { DOORS, READY_OVER } from './states-welcome'
import { FLAT_LIST } from './states-flat-activity'
import { CHAIN, OWNER, WALLET } from './world'

/** How many sites' requests wait in the catalog's stand-in queue while locked. */
function useCatalogWaiting(): number {
  const [, setN] = useState(0)
  useEffect(() => watchAsks(() => setN((n) => n + 1)), [])
  return asks().length
}

export function Catalog({ db }: { db: IDBDatabase }) {
  const [env] = useState(() => ({ db, core: standInCore() }))
  const [device, setDevice] = useState<SafeAccount | null>()
  const [path, setPath] = useState(location.hash.slice(1))
  const waiting = useCatalogWaiting()
  // a site's request leaves as its transaction goes out (play/states-pay-tries.ts)
  useSubmitStrip()
  const reload = async () => setDevice((await getSafeAccount(db)) ?? null)
  useEffect(() => {
    void reload()
    const navigate = () => {
      setPath(location.hash.slice(1))
      // as the app does (src/main.tsx)
      scrollTo({ top: 0, behavior: 'instant' })
    }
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
          {/* the setup's review has no account yet, so no switcher and no site bar, as in the wallet */}
          {device && !(path === SETUP_STEP_ROUTE && SETUP_STEP.at) ? (
            <VaultGate path={path} waiting={waiting}>
              <HeaderExtra.Provider value={<SafeSwitch />}>
                {/* a site's request over the wallet's screen, where a state set one (siteAsk) */}
                <HeaderAlerts.Provider value={SITE_ASK.ask ? null : <><AskBar /><RefusedBar /></>}>
                  <HeaderSheet.Provider value={siteAsk(db)}>
                    <SiteSlot.Provider value={{ below: SETUP_STEP.at === 'reminder' ? <div style={{ padding: 'var(--space-4) var(--screen-side) 0' }}><WordsReminder backup={{ words: 12, checked: false }} /></div> : undefined, bar: SITE_ASK.connection ? <FlatSiteBar connection={SITE_ASK.connection} /> : <SiteBar /> }}>
                      {/* the payment sent when gas is low, on Home's block (play/catalog-send.tsx); the
                          submitting strip, where a state set one (play/states-strip.ts) */}
                      <HeaderStrip.Provider value={<SubmitStrip />}>
                        <OwnWaitingContext.Provider value={standInWaiting}>{page(path, device)}</OwnWaitingContext.Provider>
                      </HeaderStrip.Provider>
                    </SiteSlot.Provider>
                  </HeaderSheet.Provider>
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
  // Activity, from a token's page filtered to that token on its network (screens/activity.tsx,
  // activityRoute), and from a row's details back to the list it kept (BACK); the flat wallet's,
  // where a state set its read (play/states-flat-activity.ts), through the wallet's own reader and
  // details (screens/wallet-shell.tsx)
  activity: (chain, safe, rest) =>
    FLAT_LIST.read ? (
      rest[0] === 'tx' && rest[1] ? (
        <FlatDetail key={['safe', chain, safe, 'activity', ...rest].join('/')} chain={chain} safe={safe} id={decodeURIComponent(rest[1])} list={FLAT_LIST.read} />
      ) : (
        <ActivityScreen key={`${chain}/${safe}/activity/${rest.join('/')}`} chain={chain} safe={safe} filter={activityRoute(rest, chain)} back={rest[0] === BACK} read={flatHistory(chain, safe, FLAT_LIST.read)} />
      )
    ) : rest[0] === 'tx' && rest[1] ? (
      <ActivityDetail key={['safe', chain, safe, 'activity', ...rest].join('/')} chain={chain} safe={safe} on={routeNetwork(rest[2]) ?? chain} id={decodeURIComponent(rest[1])} />
    ) : (
      <ActivityScreen key={`${chain}/${safe}/activity/${rest.join('/')}`} chain={chain} safe={safe} filter={activityRoute(rest, chain)} back={rest[0] === BACK} />
    ),
  // the flat wallet's page where a state set it (play/states.ts, FLAT_TOKEN)
  token: (chain, safe, token, on) => FLAT_TOKEN.on ? flatTokenPage(chain, safe, token) : <TokenScreen key={`${chain}/${safe}/token/${[token, ...(on === undefined ? [] : [on])].join('/')}`} chain={chain} safe={safe} token={token} on={on} />,
  // the Team Safe's with each signer's kind, the play page's stand-ins (play/states-team.ts)
  owners: (chain, safe) => <OwnersScreen key={`${chain}/${safe}/owners`} chain={chain} safe={safe} kinds={safe.toLowerCase() === TEAM.toLowerCase() ? TEAM_SIGNERS : undefined} />,
  // the flat wallet's Connected sites where a state set them (play/states.ts, SITE_ASK.connected); else the release's
  sites: (chain, safe) => (SITE_ASK.connected ? <FlatConnectedSites connected={SITE_ASK.connected} here={{ chain, safe }} /> : null),
  // a queued transaction's review, its Sign and Send stand-ins where the play page sets them
  tx: (chain, safe, hash, home) => <CatalogTx key={`${chain}/${safe}/${hash}`} chain={chain} safe={safe} hash={hash} home={home} />,
  // the sample; with the wallet's grant where a state asks for it (play/states-join.ts, JOIN_GRANT)
  get join() {
    return JOIN_GRANT.on ? { ...JOIN_SAMPLE, grant: async () => {} } : joinSample()
  },
}

/** A site's request over the screen from its bar's row, as the wallet opens it there
 * (screens/flat-sites.tsx, useFlatSiteAsk), where a state set one (play/states.ts, SITE_ASK); a
 * transaction's balance changes run on the sample chain. The flat wallet's site bar takes the
 * release's place where a state connected a site to it (SITE_ASK.connection). */
function siteAsk(db: IDBDatabase) {
  const ask = SITE_ASK.ask
  if (!ask) return null
  const wallet = { owner: OWNER, safe: WALLET, nonce: 0n, balance: 0n, registration: '0x' as const }
  const full = isFullSiteAsk(ask)
  return (
    <BarSheet label={flatAskTitle(ask)} onEscape={ask.reject} full={full} testid="flat-site-sheet">
      <FlatReader.Provider value={() => ctxFor(db, CHAIN)}>
        <FlatSiteAsk ask={ask} offline={false} wallet={wallet} sheet />
      </FlatReader.Provider>
    </BarSheet>
  )
}

/** The catalog's screen at `path` (screens/router.tsx). */
export function page(path: string, device: SafeAccount | null) {
  if (path === SETUP_STEP_ROUTE && SETUP_STEP.at) return <SetupSteps at={SETUP_STEP.at} />
  return welcomeOption(path, device) ?? route(path, device, CATALOG)
}

/** The welcome's side doors and the screens built before for its paths, on the play page
 * (play/states-welcome.ts): /welcome/doors, the welcome with them; /setup/start/wallet and
 * /setup/start/safe, round 3's intro each door opened; and Home with the panel over it after
 * creating (screens/ready-over.tsx), while a home-ready- state has it and until it is closed or Home left.
 * Once the doors are in use, / with no wallet in the browser is the welcome with them: the routes
 * those screens go back to, as the wallet has them, are / (DOORS). */
function welcomeOption(path: string, device: SafeAccount | null) {
  const p = path.split('/').filter(Boolean)
  if (p[0] === 'welcome' && p[1] === 'doors') {
    DOORS.on = true
    return <Welcome doors />
  }
  // Back to the welcome, from the doors' paths: the one with the doors (play/states-welcome.ts)
  if (!p.length && !device && DOORS.on) return <Welcome doors />
  if (path === HAVE_ROUTE) return <HaveWallet />
  const intro = introAt(path)
  if (intro) return <Intro key={intro} kind={intro} />
  if (p.length) READY_OVER.at = null
  if (READY_OVER.at && device) {
    return (
      <ReadyOver at={READY_OVER.at} receive={`/safe/${CHAIN}/${WALLET}/receive`} onClose={() => (READY_OVER.at = null)}>
        {route(path, device, CATALOG)}
      </ReadyOver>
    )
  }
  return null
}

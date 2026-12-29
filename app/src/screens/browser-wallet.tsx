// The ordinary create and wallet routes for a single local browser device.
// Reading a wallet never deploys, grants rights or completes a pending write.
import type { VNode } from 'preact'
import { lazy } from 'preact/compat'
import { get, putSetting, setting } from '../lib/db'
import { PHONE_PROFILE } from '../lib/sealed'
import { useEffect, useRef, useState } from 'preact/hooks'
import type { Address } from 'viem'
import { useWallet } from '../wallet-context'
import { flatManagerSession } from '../core/flat-manager-client'
import { assertWalletProfile } from '../lib/browser-profile'
import { inActivity } from '../lib/flat-home'
import { DEFAULT_FLAT_TESTNET, FLAT_TESTNETS, flatNetworkName, flatTestnets } from '../lib/flat-networks'
import {
  type Enrollment, type FlatAccount, OldWalletError, RemovedKeyError, closeFlatNotice, confirmEnrollment, connectFlat,
  dropPhoneEnrollment, flatNotices, lastFlatOutcome, prepareEnrollment, preparePhoneEnrollment, readFlat, readPendingFlat, selectFlatNetwork, stored,
} from '../lib/flat-owner'
import { termsText } from '../lib/flat-refusals'
import { flatRelayerTerms } from '../lib/flat-relay'
import { noManager } from '../lib/flat-phone'
import { type FlatOutcome, isNotice, outcomeId } from '../lib/flat-receipt'
import { mayHoldKeys } from '../lib/platform'
import { onSubmitSettled, submitClock, submitSeen, submitStrip } from '../lib/submit-strip'
import { Addr, BAR_TEXTS, ErrorLine, HeaderAlerts, HeaderSheet, HeaderStrip, HoldButton, Progress, Screen, ScreenFoot, go, useAction } from '../ui'
import { JoinWallet, KeyGone } from './device-join'
import ChangeWords, { CHANGE_WORDS, WordsStrip } from './change-words'
import Devices from './devices'
import { ExtensionVersion } from './extension-version'
import { FlatActivity, FlatHome, FlatToken } from './flat-home'
import { FlatConnectedSites, FlatSiteBar, useFlatSiteAsk, useFlatSites } from './flat-sites'
import { hasLocalWallet } from './intro'
import { LockSettings } from './lock'
import { Install, Welcome } from './onboarding'
import { type ReadyAt, type ReadyPath, ReadyOver } from './ready-over'
import { ReceiveAddress } from './receive-address'
import Security from './security'
import { SetupCodeReader } from './signer-exchange'
import { Intro, JOIN_SETUP, PHONE_SETUP, introAt, setupAt } from './side-doors'
import { SubmitStrip } from './submit-strip'
import { type PendingTransfer, TransferResult, WalletSend } from './wallet-send'
import { WalletShell } from './wallet-shell'

const PhoneWallet = lazy(() => import('./phone-wallet'))
// `standIn`: Home for the Safe the review showed, not read, under the panel while the wallet is made
// `join`: this browser joins a wallet, or waits for it; `gone`: its key isn't registered any more
// `old`: its wallet is of another version of the contracts
type View = 'phone' | 'setup-code' | 'welcome' | 'choose' | 'join' | 'old' | { gone: RemovedKeyError } | { review: Enrollment } | { wallet: FlatAccount; chain: number; pending?: PendingTransfer; outcomes?: { last?: FlatOutcome; earlier: FlatOutcome[] }; standIn?: true }

const testnets = flatTestnets()
const dismissedOutcomeKey = (chain: number, safe: string) => `flat-outcome-dismissed.v1:${chain}:${safe.toLowerCase()}`

/** The reviewed Safe as Home shows it before it is read: nothing in it yet. */
const reviewed = (review: Enrollment): FlatAccount => ({ owner: review.owner, safe: review.safe, nonce: 0n, balance: 0n, registration: '0x' })

/** On the test networks: what the relayer offers a setup on `chain` today, in short lines; null
 * while it is read. A failed read says so, and the setup can still be tried. */
function useSetupTerms(chain: number | undefined) {
  const [terms, setTerms] = useState<{ chain: number; open: boolean; lines: string[] } | null>(null)
  useEffect(() => {
    if (!testnets || chain === undefined) return
    let live = true
    setTerms(null)
    const name = flatNetworkName(chain)
    flatRelayerTerms(chain).then(
      t => live && setTerms({ chain, ...termsText(t, name) }),
      e => live && setTerms({ chain, open: true, lines: [`Couldn’t read the relayer’s terms for ${name}: ${e instanceof Error ? e.message : e}`] }),
    )
    return () => { live = false }
  }, [chain])
  return terms?.chain === chain ? terms : null
}

function SetupTerms({ chain }: { chain: number }) {
  const terms = useSetupTerms(chain)
  if (!terms) return <p class="t-small t-muted" data-testid="setup-terms" data-state="reading">Reading the relayer’s terms…</p>
  return (
    <div class={`note${terms.open ? '' : ' note--pending'}`} data-testid="setup-terms" data-state={terms.open ? 'open' : 'closed'}>
      {terms.lines.map(line => <p key={line} class="t-small">{line}</p>)}
    </div>
  )
}

/** The network a new wallet works on (test networks only). Its address is the same on each. */
function ChooseNetwork({ onChoose }: { onChoose: (chain: number) => void }) {
  const [chain, setChain] = useState(DEFAULT_FLAT_TESTNET)
  return (
    <Screen title="Choose a network" back="/" testid="network-choice">
      <fieldset class="choice-group" data-testid="network-options">
        <legend class="field__label">Network</legend>
        {FLAT_TESTNETS.map(id => (
          <label key={id} class="choice">
            <input type="radio" name="flat-network" data-testid="network-option" data-chain={id} checked={chain === id} onChange={() => setChain(id)} />
            <span>{flatNetworkName(id)}</span>
          </label>
        ))}
      </fieldset>
      <p class="t-small">This wallet works on this network only. Test funds only.</p>
      <SetupTerms chain={chain} />
      <ScreenFoot testid="network-foot">
        <button class="btn btn--primary" type="button" data-testid="network-continue" onClick={() => onChoose(chain)}>Continue</button>
      </ScreenFoot>
    </Screen>
  )
}

/** A wallet of another version of the contracts: this one can't pay from it, and never deletes its keys. */
function OldWallet() {
  return (
    <Screen title="Wallet from an earlier version" testid="old-wallet">
      <p>{new OldWalletError().message}</p>
      <p>Its test funds are still at its address. To start over, remove this extension and add it again. That deletes this wallet’s keys, and its test funds can’t be moved after that.</p>
    </Screen>
  )
}

/** A pending approval this screen resolves: a payment or a site's call (#271), or a cancellation
 * of one, never another wallet's. */
function resolvable(pending: PendingTransfer, wallet: FlatAccount) {
  const kinds = ['eth', 'erc20', 'call']
  if (pending.safe !== wallet.safe || pending.cosigner) return false
  if (pending.intent.kind === 'cancel') return !!pending.original && kinds.includes(pending.original.intent.kind)
  return !pending.original && kinds.includes(pending.intent.kind)
}

export default function BrowserWallet({ path }: { path: string }) {
  const { env } = useWallet()
  const act = useAction()
  // The panel over Home after a setup a person starts (screens/ready-over.tsx; Max, Q276, Q290,
  // Q298): 'creating' while the wallet is made, then the end of the path the setup started on
  // (setupAt), which its route kept through the password and the review. `made`: the wallet was
  // made under the panel, and its first read shows the path's end. Made on a setup's route, the
  // panel comes to / with Home for the reviewed Safe, as this screen stays across routes (wallet.tsx).
  const [over, setOver] = useState<ReadyAt | null>(null)
  const made = useRef<ReadyPath | null>(null)
  // Closed once, it stays closed: Security shows without it, and Home comes back after that.
  const overClosed = useRef(false)
  const [view, setView] = useState<View | undefined>()
  // `soft`: read the wallet again and keep the screen until it is read, so open site
  // connections stay (screens/flat-sites.tsx), and Home for the reviewed Safe under the panel.
  const [refresh, setRefresh] = useState({ n: 0, soft: false })
  // On the test networks: the network chosen for a new wallet, on this screen.
  const [picked, setPicked] = useState<number>()
  // Settings opens without reading the wallet; on the test networks its parts too (screens/router.tsx)
  const settings = path === '/settings' || (testnets && path.startsWith('/settings/'))
  // Security, from the bar's menu: this browser's lock, auto-lock and password; over the wallet
  // shown, as Settings opens, so a connected site stays connected
  const security = path === '/security' || path.startsWith('/security/')
  // the intros the welcome's doors open (screens/side-doors.tsx)
  const intro = introAt(path)
  // another route over the wallet shown reads it again softly, so a connected site stays connected
  const last = useRef(path)
  useEffect(() => {
    const moved = last.current !== path
    last.current = path
    if (path === '/install' || settings || security || intro) {
      // the wallet isn't read here; a strip whose delivery is over still learns whether its payment is
      // pending. A read that fails (locked) leaves it.
      const at = submitClock()
      if (submitStrip()?.delivering === false)
        void connectFlat().then(local => readPendingFlat(env, local)).then(pending => submitSeen(!!pending && !pending.included, at)).catch(() => {})
      return
    }
    let active = true
    const keep = moved && !!view && typeof view === 'object' && 'wallet' in view
    if (!refresh.soft && !keep) setView(undefined)
    // where this read starts, for the submitting strip (lib/submit-strip.ts)
    const asked = submitClock()
    void act.run(async step => {
      try {
        if (!import.meta.env.VITE_FLAT_RELAYER && !testnets && mayHoldKeys() &&
            (path === '/setup/start/phone' || await get(env.db, 'settings', PHONE_PROFILE))) {
          await assertWalletProfile(env.db, 'phone')
          if (active) setView('phone')
          return
        }
        await assertWalletProfile(env.db)
        const exists = await hasLocalWallet(env.db)
        if (!exists && path === JOIN_SETUP && mayHoldKeys()) {
          if (active) setView('join')
          return
        }
        // a setup starts on "Create a new wallet", the intros' Create wallet and More options'
        // phone and board (setupAt)
        if (!exists && (setupAt(path) === null || !mayHoldKeys())) {
          if (active) setView('welcome')
          return
        }
        const keys = exists ? await stored(env.db) : undefined
        if (testnets) {
          // A wallet works on its keys' network; a new one on the network chosen first.
          if (keys) selectFlatNetwork(keys.chain)
          else if (picked === undefined) {
            if (active) setView('choose')
            return
          } else selectFlatNetwork(picked)
        }
        if (keys && 'joined' in keys && keys.enrolling) {
          if (active) setView('join')
          return
        }
        const local = await connectFlat()
        if (!active) return
        if (!exists && path === PHONE_SETUP) {
          setView('setup-code')
          return
        }
        if (!exists || keys?.enrolling) {
          const manager = keys?.holder ? noManager : flatManagerSession()
          try {
            const review = await prepareEnrollment(env, manager, local, step)
            if (active) setView({ review })
          } finally {
            manager.end()
          }
          return
        }
        if (keys?.tree?.held || keys?.tree?.installing) throw new Error('Resolve the pending one-time key operation first.')
        const wallet = await readFlat(env, local)
        const pending = await readPendingFlat(env, local)
        if (pending && !resolvable(pending, wallet))
          throw new Error('Resolve the pending operation in its original wallet.')
        // beside a payment that waits, only an outcome to be told of (isNotice); a bare hash, as a
        // Close saved before, hides nothing
        const latest = await lastFlatOutcome(env.db, local.chain, wallet.safe)
        const dismissed = latest && await setting<string>(env.db, dismissedOutcomeKey(local.chain, wallet.safe)).catch(() => undefined)
        const last = latest && dismissed !== outcomeId(latest) && (!pending || isNotice(latest)) ? latest : undefined
        const earlier = (await flatNotices(env.db, local.chain, wallet.safe)).filter(o => !latest || outcomeId(o) !== outcomeId(latest))
        if (active) {
          setView({ wallet, chain: local.chain, pending, outcomes: { last, earlier } })
          // one in a block already went out, though its outcome waits to be final
          submitSeen(!!pending && !pending.included, asked)
          // the wallet made under the panel, read: the path's end, and Home's reads again under it
          const end = made.current
          if (end) {
            made.current = null
            setOver(end)
            setEnded(n => n + 1)
          }
        }
      } catch (e) {
        if (e instanceof RemovedKeyError) {
          if (active) setView(e.joined && path === JOIN_SETUP ? 'join' : { gone: e })
          return
        }
        if (active) setView(e instanceof OldWalletError ? 'old' : undefined)
        if (e instanceof OldWalletError) return
        throw e
      }
    })
    return () => { active = false }
  }, [env, path, refresh, picked])
  const reload = (soft: boolean) => setRefresh(r => ({ n: r.n + 1, soft }))
  // a transaction or cancellation the submitting strip shows, delivered: the wallet read again
  useEffect(() => onSubmitSettled(() => reload(true)), [])
  /** Closes an outcome's notice, the last one's or an earlier one's. */
  const close = (chain: number, safe: Address, outcome: FlatOutcome, earlier: boolean) => {
    const others = (o?: FlatOutcome) => !!o && outcomeId(o) !== outcomeId(outcome)
    setView(cur => {
      if (!cur || typeof cur !== 'object' || !('wallet' in cur) || !cur.outcomes) return cur
      const { last, earlier } = cur.outcomes
      return { ...cur, outcomes: { last: others(last) ? last : undefined, earlier: earlier.filter(others) } }
    })
    if (!earlier) void putSetting(env.db, dismissedOutcomeKey(chain, safe), outcomeId(outcome)).catch(() => {})
    void closeFlatNotice(env.db, chain, safe, outcome).catch(() => {})
  }
  /** Last transfer, and the earlier ones still to be told of (flatNotices). The last one has a Close
   * where Activity lists it, so its notice stays there, or once a newer payment waits. */
  const results = ({ wallet: { safe }, chain, pending, outcomes }: Extract<View, { wallet: FlatAccount }>) => {
    const { last, earlier = [] } = outcomes ?? {}
    if (!last && !earlier.length) return undefined
    return (
      <div class="stack">
        {last && <TransferResult key={outcomeId(last)} result={last} onDismiss={pending || inActivity(last) ? () => close(chain, safe, last, false) : undefined} />}
        {earlier.map(o => <TransferResult key={outcomeId(o)} result={o} earlier onDismiss={() => close(chain, safe, o, true)} />)}
      </div>
    )
  }
  // Sites reach every screen over the wallet shown, and their requests show on each: a site stays
  // connected until a Disconnect, a lock or a forget. The test networks' build has no provider for
  // sites (scripts/build-extension.mjs), so nothing listens there.
  const shown = view && typeof view === 'object' && 'wallet' in view ? view : undefined
  const listening = !testnets && shown && !shown.standIn
  // a site's request that ended (sent, paid or refused after the hold): the wallet read again, and
  // on the test networks our Home's reads too (wallet-shell.tsx, #324)
  const [ended, setEnded] = useState(0)
  const sites = useFlatSites(listening ? shown.wallet : undefined, () => {
    setEnded(n => n + 1)
    reload(true)
  })
  // a site's request over every screen over the wallet shown, Home and the pending screen too, from
  // the screen bar's row as the account menu opens; under the row what stays once it has closed
  // (screens/flat-sites.tsx, useFlatSiteAsk)
  const { sheet, alerts } = useFlatSiteAsk(sites, shown?.wallet)
  const withAlerts = (screen: VNode) => (
    <HeaderAlerts.Provider value={alerts}>
      <HeaderStrip.Provider value={<><SubmitStrip /><WordsStrip /></>}>
        <HeaderSheet.Provider value={sheet}>{screen}</HeaderSheet.Provider>
      </HeaderStrip.Provider>
    </HeaderAlerts.Provider>
  )

  if (path === '/install') return <Install />
  if (intro) return <Intro kind={intro} />
  if (path === CHANGE_WORDS) return withAlerts(<ChangeWords />)
  if (/^\/security\/devices(\/|$)/.test(path)) return withAlerts(<Devices path={path} />)
  if (security) return withAlerts(<Security path={path} />)
  // on the test networks, our Settings (screens/wallet-shell.tsx); a shell of its own, so the
  // wallet's sets its network again before its screens read (WalletShell, ready)
  if (settings && testnets) return <WalletShell key="settings" path={path} wallet={null} reload={() => reload(true)} asks={alerts} sheet={sheet} />
  if (path === '/settings') return withAlerts(
    <Screen title="Settings" back="/" testid="settings">
      <LockSettings />
      <p class="t-small">{testnets ? 'Test networks' : 'Local Anvil'} · Test funds only · No backup</p>
      <ExtensionVersion />
    </Screen>
  )
  if (view === 'phone') return <PhoneWallet />
  if (view === 'welcome') return <Welcome phone={!import.meta.env.VITE_FLAT_RELAYER && !testnets} doors />
  if (view === 'choose') return <ChooseNetwork onChoose={setPicked} />
  if (view === 'join') return <JoinWallet onJoined={() => path === '/' ? reload(false) : go('/')} />
  if (view === 'setup-code') return (
    <Screen title="Create a new wallet" back="/" testid="phone-setup">
      <p>Open Winterlock Signer on your offline phone and show its setup code. Read it here.</p>
      <SetupCodeReader onRead={manager => void act.run(async () =>
        setView({ review: await preparePhoneEnrollment(env, await connectFlat(), manager) }))} />
      <ErrorLine error={act.error} />
    </Screen>
  )
  if (view === 'old') return <OldWallet />
  if (view && 'gone' in view) return withAlerts(<KeyGone chain={view.gone.chain} safe={view.gone.safe} joined={view.gone.joined} onCheck={() => reload(false)} />)
  if (view && 'wallet' in view) {
    const { wallet, chain, pending, standIn } = view
    function reopen() {
      if (path !== '/') return go('/')
      reload(true)
    }
    const network = flatNetworkName(chain)
    const home = `/safe/${chain}/${wallet.safe}`
    const receive = `${home}/receive`
    const send = `${home}/send`
    // johba's pending screen afresh on each route, as when each route had a screen of its own
    const walletSend = <WalletSend key={path} {...view} reopen={reopen} reload={() => reload(true)} back={testnets ? home : undefined} />
    // Home under the panel after a setup (screens/ready-over.tsx), which stays once closed so Home
    // stays as it is
    const under = (screen: VNode) => over ? (
      <ReadyOver at={over} receive={receive} closed={overClosed.current} onClose={() => { overClosed.current = true }}>{screen}</ReadyOver>
    ) : screen
    // on the test networks, our screens over this wallet (screens/wallet-shell.tsx); Home for the
    // reviewed Safe under the panel
    if (testnets) return under(
      <WalletShell path={standIn ? '/' : path} reload={() => reload(true)} wallet={{
        account: wallet, chain, pending, send: walletSend, asks: alerts, sheet, ended, connected: sites.connected,
        siteBar: <FlatSiteBar connection={sites.connection} />,
        outcome: results(view),
      }} />
    )
    if (pending || path === send) return withAlerts(walletSend)
    if (path === receive) return withAlerts(
      <Screen title="Receive" back="/" testid="receive">
        <ReceiveAddress safe={wallet.safe} label="Your Winterlock Wallet" name="Winterlock Wallet" network={network} hash={wallet.verifiedQuorum} />
      </Screen>
    )
    if (path === `${home}/activity`) return withAlerts(<FlatActivity wallet={wallet} chain={chain} />)
    // keyed by the route, so another token's starts afresh (#328)
    if (path.startsWith(`${home}/token/`)) return withAlerts(<FlatToken key={path} wallet={wallet} chain={chain} token={path.slice(`${home}/token/`.length)} network={network} />)
    // Connected sites, from the bar's menu on Home: the sites connected to this wallet in this
    // window, each with its Disconnect (screens/flat-sites.tsx), as our Home's menu opens them on
    // the test networks
    if (path === `${home}/sites`) return withAlerts(
      <Screen title={BAR_TEXTS.sites} back="/" testid="home-sites">
        <FlatConnectedSites connected={sites.connected} here={{ chain, safe: wallet.safe }} />
      </Screen>
    )
    const menu = { label: BAR_TEXTS.thisWallet, actions: [{ label: BAR_TEXTS.sites, href: `#${home}/sites`, testid: 'menu-sites' }] }
    return withAlerts(under(
      <Screen title="Winterlock Wallet" testid="safe" menu={menu}>
        <FlatSiteBar connection={sites.connection} />
        <FlatHome wallet={wallet} chain={chain} network={network} />
        {results(view)}
        <Addr value={wallet.safe} picture verifiedQuorum={wallet.verifiedQuorum} label="Safe" testid="wallet-safe" full />
        <p class="t-small">{wallet.holder ? 'Your keys are on your phone. This browser stores no signing key.' : wallet.joined ? 'This browser has a payment key of its own. Your wallet’s words aren’t here.' : 'No backup. Deleting your browser data loses this wallet.'}</p>
        <button class="btn btn--secondary" type="button" onClick={reopen}>Refresh balance</button>
      </Screen>
    ))
  }
  const review = view?.review
  function confirm() {
    if (!review || act.busy) return
    void act.run(step => createUnder(review, step))
  }
  /** Another phone, or the same one set up anew, while nothing came back from this one. */
  function readAgain() {
    if (!review || act.busy) return
    void act.run(async () => {
      await dropPhoneEnrollment(env, review)
      if (path === PHONE_SETUP) reload(false)
      else go(PHONE_SETUP)
    })
  }
  /** The Hold (Max, Q276, Q290, Q298): Home for the reviewed Safe under the panel, "Creating your
   * wallet…" while the wallet is made, then, once it is read, the end of the path the setup started
   * on (setupAt). Where the build has no Add a Safe (the local Anvil wallet), "I have a Safe" ends
   * as "Create a new wallet" does. A creation that fails shows the review again with its error, and
   * the Hold resumes it. */
  async function createUnder(review: Enrollment, step: (label: string) => void) {
    const at = review.phone ? 'phone' : setupAt(path) ?? 'create'
    const end = at === 'safe' && !testnets ? 'create' : at
    const stand = { wallet: reviewed(review), chain: review.chain }
    overClosed.current = false
    setOver('creating')
    setView({ ...stand, standIn: true })
    try {
      const local = await connectFlat()
      const manager = review.phone ? noManager : flatManagerSession()
      try {
        await confirmEnrollment(env, manager, local, review, step)
      } finally {
        manager.end()
      }
    } catch (e) {
      setOver(null)
      setView({ review })
      throw e
    }
    // Reopen through the same Safe checks after a resumed enrollment, the reviewed Safe's Home kept
    // until it is read.
    made.current = end
    if (path === '/') return reload(true)
    go('/')
  }
  return (
    <Screen title={review ? 'Create a new wallet' : 'Opening wallet'} testid="wallet-setup">
      {review && <>
        <p class="note note--pending" data-testid="setup-network" data-chain={review.chain}>{flatNetworkName(review.chain)} · Test funds only</p>
        {testnets && <SetupTerms chain={review.chain} />}
        <p>{review.phone
          ? 'This creates a Safe with one owner. Your phone holds the manager key and a reusable payment key that can sign transactions and messages for this Safe. This browser stores no signing key.'
          : 'This creates a Safe with one owner. This browser holds the manager key and a reusable device key that can sign transactions and messages for this Safe.'}</p>
        <Addr value={review.safe} label="Safe" testid="wallet-safe" full />
        <Addr value={review.owner} label="Winterlock owner" testid="wallet-owner" full />
        <p>{review.phone
          ? 'Keep the recovery words you wrote down. You need them if you lose the phone.'
          : 'No backup. Losing the password or deleting this browser’s data loses access to this wallet.'}</p>
        <HoldButton label="Hold to create wallet" testid="wallet-confirm" disabled={act.busy} onDone={confirm} />
        {review.phone && <button class="btn btn--secondary" type="button" disabled={act.busy} data-testid="phone-setup-again" onClick={readAgain}>Read another setup code</button>}
      </>}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {!review && act.error && <button class="btn btn--secondary" type="button" onClick={() => reload(false)}>Try again</button>}
    </Screen>
  )
}

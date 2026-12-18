// The ordinary create and wallet routes for a single local browser device.
// Reading a wallet never deploys, grants rights or completes a pending write.
import { lazy } from 'preact/compat'
import { get } from '../lib/db'
import { PHONE_PROFILE } from '../lib/sealed'
import { useEffect, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { flatManagerSession } from '../core/flat-manager-client'
import { assertWalletProfile } from '../lib/browser-profile'
import { DEFAULT_FLAT_TESTNET, FLAT_TESTNETS, flatNetworkName, flatTestnets } from '../lib/flat-networks'
import {
  type Enrollment, type FlatAccount, confirmEnrollment, connectFlat,
  lastFlatOutcome, prepareEnrollment, readFlat, readPendingFlat, selectFlatNetwork, stored,
} from '../lib/flat-owner'
import { termsText } from '../lib/flat-refusals'
import { flatRelayerTerms } from '../lib/flat-relay'
import type { FlatOutcome } from '../lib/flat-receipt'
import { mayHoldKeys } from '../lib/platform'
import { Addr, ErrorLine, HoldButton, Progress, Screen, ScreenFoot, go, useAction } from '../ui'
import { ExtensionVersion } from './extension-version'
import { FlatActivity, FlatHome, FlatToken } from './flat-home'
import { FlatSiteAsk, FlatSiteBar, useFlatSites } from './flat-sites'
import { hasLocalWallet } from './intro'
import { LockSettings } from './lock'
import { Install, Welcome } from './onboarding'
import { ReceiveAddress } from './receive-address'
import { type PendingTransfer, TransferResult, WalletSend } from './wallet-send'
import { WalletShell } from './wallet-shell'

const PhoneWallet = lazy(() => import('./phone-wallet'))
type View = 'phone' | 'welcome' | 'choose' | { review: Enrollment } | { wallet: FlatAccount; chain: number; pending?: PendingTransfer; outcome?: FlatOutcome }

const testnets = flatTestnets()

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
  const [view, setView] = useState<View>()
  // `soft`: read the wallet again and keep the screen until it is read, so open site
  // connections stay (screens/flat-sites.tsx).
  const [refresh, setRefresh] = useState({ n: 0, soft: false })
  // On the test networks: the network chosen for a new wallet, on this screen.
  const [picked, setPicked] = useState<number>()
  // Settings opens without reading the wallet; on the test networks its parts too (screens/router.tsx)
  const settings = path === '/settings' || (testnets && path.startsWith('/settings/'))
  useEffect(() => {
    if (path === '/install' || settings) return
    let active = true
    if (!refresh.soft) setView(undefined)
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
        if (!exists && (path !== '/setup/start/create' || !mayHoldKeys())) {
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
        const local = await connectFlat()
        if (!active) return
        if (!exists || keys?.enrolling) {
          const manager = flatManagerSession()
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
        const outcome = pending ? undefined : await lastFlatOutcome(env.db, local.chain, wallet.safe)
        if (active) setView({ wallet, chain: local.chain, pending, outcome })
      } catch (e) {
        if (active) setView(undefined)
        throw e
      }
    })
    return () => { active = false }
  }, [env, path, refresh, picked])
  const reload = (soft: boolean) => setRefresh(r => ({ n: r.n + 1, soft }))
  // Sites reach the home and the pending screen only, where their requests show. The test networks'
  // build has no provider for sites (scripts/build-extension.mjs), so nothing listens there.
  const shown = view && typeof view === 'object' && 'wallet' in view ? view : undefined
  const home = shown && `/safe/${shown.chain}/${shown.wallet.safe}`
  const listening = !testnets && shown && (shown.pending || ![`${home}/send`, `${home}/receive`, `${home}/activity`].includes(path) && !path.startsWith(`${home}/token/`))
  // a site's request that ended (sent, paid or refused after the hold): the wallet read again, and
  // on the test networks our Home's reads too (wallet-shell.tsx, #324)
  const [ended, setEnded] = useState(0)
  const sites = useFlatSites(listening ? shown.wallet : undefined, () => {
    setEnded(n => n + 1)
    reload(true)
  })

  if (path === '/install') return <Install />
  // on the test networks, our Settings (screens/wallet-shell.tsx)
  if (settings && testnets) return <WalletShell path={path} wallet={null} reload={() => reload(true)} />
  if (path === '/settings') return (
    <Screen title="Settings" back="/" testid="settings">
      <LockSettings />
      <p class="t-small">{testnets ? 'Test networks' : 'Local Anvil'} · Test funds only · No backup</p>
      <ExtensionVersion />
    </Screen>
  )
  if (view === 'phone') return <PhoneWallet />
  if (view === 'welcome') return <Welcome phone={!import.meta.env.VITE_FLAT_RELAYER && !testnets} />
  if (view === 'choose') return <ChooseNetwork onChoose={setPicked} />
  if (view && 'wallet' in view) {
    const { wallet, chain, pending, outcome } = view
    function reopen() {
      if (path !== '/') return go('/')
      reload(true)
    }
    const network = flatNetworkName(chain)
    const home = `/safe/${chain}/${wallet.safe}`
    const receive = `${home}/receive`
    const send = `${home}/send`
    const asks = <FlatSiteAsk {...sites} wallet={wallet} />
    const walletSend = <WalletSend {...view} reopen={reopen} sites={pending && asks} back={testnets ? home : undefined} />
    // on the test networks, our screens over this wallet (screens/wallet-shell.tsx)
    if (testnets) return (
      <WalletShell path={path} reload={() => reload(true)} wallet={{
        account: wallet, chain, pending, send: walletSend, asks, ended,
        siteBar: <FlatSiteBar connection={sites.connection} />, outcome: outcome && <TransferResult result={outcome} />,
      }} />
    )
    if (pending || path === send) return walletSend
    if (path === receive) return (
      <Screen title="Receive" back="/" testid="receive">
        <ReceiveAddress safe={wallet.safe} name="Your Winterlock Wallet" network={network} verifiedQuorum={wallet.verifiedQuorum} />
      </Screen>
    )
    if (path === `${home}/activity`) return <FlatActivity wallet={wallet} chain={chain} />
    if (path.startsWith(`${home}/token/`)) return <FlatToken wallet={wallet} chain={chain} token={path.slice(`${home}/token/`.length)} network={network} />
    return (
      <Screen title="Winterlock Wallet" testid="safe">
        <FlatSiteBar connection={sites.connection} />
        <FlatHome wallet={wallet} chain={chain} network={network}>
          {asks}
        </FlatHome>
        {outcome && <TransferResult result={outcome} />}
        <Addr value={wallet.safe} picture verifiedQuorum={wallet.verifiedQuorum} label="Safe" testid="wallet-safe" full />
        <p class="t-small">No backup. Deleting your browser data loses this wallet.</p>
        <button class="btn btn--secondary" type="button" onClick={reopen}>Refresh balance</button>
      </Screen>
    )
  }
  const review = view?.review
  function confirm() {
    if (!review || act.busy) return
    void act.run(async step => {
      const local = await connectFlat()
      const manager = flatManagerSession()
      try {
        await confirmEnrollment(env, manager, local, review, step)
        // Reopen through the same Safe checks after a resumed enrollment.
        if (path === '/') reload(false)
        else go('/')
      } finally {
        manager.end()
      }
    })
  }
  return (
    <Screen title={review ? 'Create a new wallet' : 'Opening wallet'} testid="wallet-setup">
      {review && <>
        <p class="note note--pending" data-testid="setup-network" data-chain={review.chain}>{flatNetworkName(review.chain)} · Test funds only</p>
        {testnets && <SetupTerms chain={review.chain} />}
        <p>This creates a Safe with one owner. This browser holds the manager key and a reusable device key that can sign transactions and messages for this Safe.</p>
        <Addr value={review.safe} label="Safe" testid="wallet-safe" full />
        <Addr value={review.owner} label="Winterlock owner" testid="wallet-owner" full />
        <p>No backup. Losing the password or deleting this browser’s data loses access to this wallet.</p>
        <HoldButton label="Hold to create wallet" testid="wallet-confirm" disabled={act.busy} onDone={confirm} />
      </>}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {!review && act.error && <button class="btn btn--secondary" type="button" onClick={() => reload(false)}>Try again</button>}
    </Screen>
  )
}

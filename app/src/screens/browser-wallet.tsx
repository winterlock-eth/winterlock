// The ordinary create and wallet routes for a single local browser device.
// Reading a wallet never deploys, grants rights or completes a pending write.
import { lazy } from 'preact/compat'
import { get } from '../lib/db'
import { PHONE_PROFILE } from '../lib/sealed'
import { useEffect, useState } from 'preact/hooks'
import { useWallet } from '../wallet-context'
import { flatManagerSession } from '../core/flat-manager-client'
import { assertWalletProfile } from '../lib/browser-profile'
import {
  type Enrollment, type FlatAccount, confirmEnrollment, connectFlat,
  lastFlatOutcome, prepareEnrollment, readFlat, readPendingFlat, stored,
} from '../lib/flat-owner'
import type { FlatOutcome } from '../lib/flat-receipt'
import { mayHoldKeys } from '../lib/platform'
import { Addr, ErrorLine, HoldButton, Progress, RoundAction, Screen, go, useAction } from '../ui'
import { ExtensionVersion } from './extension-version'
import { FlatSites } from './flat-sites'
import { hasLocalWallet } from './intro'
import { LockSettings } from './lock'
import { Install, Welcome } from './onboarding'
import { ReceiveAddress } from './receive-address'
import { Horizon, PosterFigure } from './wallet-balance'
import { type PendingTransfer, TransferResult, WalletSend } from './wallet-send'

const PhoneWallet = lazy(() => import('./phone-wallet'))
type View = 'phone' | 'welcome' | { review: Enrollment } | { wallet: FlatAccount; chain: number; pending?: PendingTransfer; outcome?: FlatOutcome }

export default function BrowserWallet({ path }: { path: string }) {
  const { env } = useWallet()
  const act = useAction()
  const [view, setView] = useState<View>()
  const [refresh, setRefresh] = useState(0)
  useEffect(() => {
    if (path === '/install' || path === '/settings') return
    let active = true
    setView(undefined)
    void act.run(async step => {
      if (!import.meta.env.VITE_FLAT_RELAYER && mayHoldKeys() &&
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
      if (pending && (pending.safe !== wallet.safe || pending.cosigner || pending.original || (pending.intent.kind !== 'eth' && pending.intent.kind !== 'erc20')))
        throw new Error('Resolve the pending operation in its original wallet.')
      const outcome = pending ? undefined : await lastFlatOutcome(env.db, local.chain, wallet.safe)
      if (active) setView({ wallet, chain: local.chain, pending, outcome })
    })
    return () => { active = false }
  }, [env, path, refresh])

  if (path === '/install') return <Install />
  if (path === '/settings') return (
    <Screen title="Settings" back="/" testid="settings">
      <LockSettings />
      <p class="t-small">Local Anvil · Test funds only · No backup</p>
      <ExtensionVersion />
    </Screen>
  )
  if (view === 'phone') return <PhoneWallet />
  if (view === 'welcome') return <Welcome phone={!import.meta.env.VITE_FLAT_RELAYER} />
  if (view && 'wallet' in view) {
    const { wallet, chain, pending, outcome } = view
    function reopen() {
      if (path !== '/') return go('/')
      setView(undefined)
      setRefresh(refresh + 1)
    }
    const network = `Local Anvil · chain ${chain}`
    const receive = `/safe/${chain}/${wallet.safe}/receive`
    const send = `/safe/${chain}/${wallet.safe}/send`
    if (pending || path === send) return <WalletSend {...view} reopen={reopen} />
    if (path === receive) return (
      <Screen title="Receive" back="/" testid="receive">
        <ReceiveAddress safe={wallet.safe} name="Your Winterlock Wallet" network={network} verifiedQuorum={wallet.verifiedQuorum} />
      </Screen>
    )
    return (
      <Screen title="Winterlock Wallet" testid="safe">
        <section class="poster" aria-label="Balance">
          <PosterFigure wei={wallet.balance} />
          <p class="poster__sub">{network} · Test funds only</p>
        </section>
        <Horizon points={null} />
        <div class="wallet-actions wallet-actions--poster">
          <RoundAction icon="send" label="Send" primary href={`#${send}`} testid="new-transfer" />
          <RoundAction icon="receive" label="Receive" href={`#${receive}`} testid="go-receive" />
        </div>
        <FlatSites key={wallet.registration} wallet={wallet} />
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
        if (path === '/') setRefresh(n => n + 1)
        else go('/')
      } finally {
        manager.end()
      }
    })
  }
  return (
    <Screen title={review ? 'Create a new wallet' : 'Opening wallet'} testid="wallet-setup">
      {review && <>
        <p class="note note--pending">Local Anvil · chain {review.chain} · Test funds only</p>
        <p>This creates a Safe with one owner. This browser holds the manager key and a reusable device key that can sign transactions and messages for this Safe.</p>
        <Addr value={review.safe} label="Safe" testid="wallet-safe" full />
        <Addr value={review.owner} label="Winterlock owner" testid="wallet-owner" full />
        <p>No backup. Losing the password or deleting this browser’s data loses access to this wallet.</p>
        <HoldButton label="Hold to create wallet" testid="wallet-confirm" disabled={act.busy} onDone={confirm} />
      </>}
      <Progress step={act.step} started={act.started} />
      <ErrorLine error={act.error} />
      {!review && act.error && <button class="btn btn--secondary" type="button" onClick={() => setRefresh(refresh + 1)}>Try again</button>}
    </Screen>
  )
}

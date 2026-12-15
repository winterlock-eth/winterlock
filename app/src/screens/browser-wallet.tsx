// The ordinary create and wallet routes for a single local browser device.
// Reading a wallet never deploys, grants rights or completes a pending write.
import { useEffect, useState } from 'preact/hooks'
import { useApp } from '../app'
import { flatManagerSession } from '../core/flat-manager-client'
import { assertWalletProfile } from '../lib/browser-profile'
import {
  type Enrollment, type FlatAccount, confirmEnrollment, connectFlat,
  prepareEnrollment, readFlat, requireNoPayment, stored,
} from '../lib/flat-owner'
import { mayHoldKeys } from '../lib/platform'
import { Addr, ErrorLine, HoldButton, Progress, RoundAction, Screen, go, useAction } from '../ui'
import { FlatSites } from './flat-sites'
import { hasLocalWallet } from './intro'
import { LockSettings } from './lock'
import { Install, Welcome } from './onboarding'
import { ReceiveAddress } from './receive-address'
import { Horizon, PosterFigure } from './wallet-balance'

type View = 'welcome' | { review: Enrollment } | { wallet: FlatAccount; chain: number }

export default function BrowserWallet({ path }: { path: string }) {
  const { env } = useApp()
  const act = useAction()
  const [view, setView] = useState<View>()
  const [refresh, setRefresh] = useState(0)
  useEffect(() => {
    if (path === '/install' || path === '/settings') return
    let active = true
    void act.run(async step => {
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
      await requireNoPayment(env.db)
      if (keys?.tree?.held || keys?.tree?.installing) throw new Error('Resolve the pending one-time key operation first.')
      const wallet = await readFlat(env, local)
      if (active) setView({ wallet, chain: local.chain })
    })
    return () => { active = false }
  }, [env, path, refresh])

  if (path === '/install') return <Install />
  if (path === '/settings') return (
    <Screen title="Settings" back="/" testid="settings">
      <LockSettings />
      <p class="t-small">Local Anvil · Test funds only · No backup</p>
    </Screen>
  )
  if (view === 'welcome') return <Welcome createOnly />
  if (view && 'wallet' in view) {
    const { wallet, chain } = view
    const network = `Local Anvil · chain ${chain}`
    const receive = `/safe/${chain}/${wallet.safe}/receive`
    if (path === receive) return (
      <Screen title="Receive" back="/" testid="receive">
        <ReceiveAddress safe={wallet.safe} name="Your Winterlock Wallet" network={network} />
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
          <RoundAction icon="receive" label="Receive" href={`#${receive}`} testid="go-receive" />
        </div>
        <FlatSites key={wallet.registration} wallet={wallet} />
        <Addr value={wallet.safe} label="Safe" testid="wallet-safe" full />
        <p class="t-small">No backup. Deleting your browser data loses this wallet.</p>
        <button class="btn btn--secondary" type="button" onClick={() => { setView(undefined); setRefresh(refresh + 1) }}>Refresh balance</button>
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
        const wallet = await confirmEnrollment(env, manager, local, review, step)
        if (path === '/') setView({ wallet, chain: local.chain })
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

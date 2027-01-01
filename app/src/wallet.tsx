import { lazy, Suspense } from 'preact/compat'
import { useEffect, useState } from 'preact/hooks'
import { closeCore, core } from './core/client'
import { assertWalletProfile } from './lib/browser-profile'
import { short } from './lib/chain'
import { watchPointerDowns } from './lib/click-guard'
import { PHONE_PROFILE } from './lib/sealed'
import { get, openDb } from './lib/db'
import { CAMERA_QUERY, inExtension } from './lib/extension'
import { flatTestnets } from './lib/flat-networks'
import type { Env } from './lib/flat-owner'
import { activeProfile } from './lib/profiles'
import { resumeVault } from './lib/vault'
import type { WalletRoute } from './lib/wallet-route'
import { AllowCamera } from './screens/allow-camera'
import { VaultGate } from './screens/lock'
import { Install, Welcome } from './screens/onboarding'
import { Screen, ScreenDb } from './ui'
import { WalletContext } from './wallet-context'
// the intros' picture (V-43; screens/side-doors.tsx), which the welcome's doors open
import '../../design/visuals/intro.js'

const BrowserWallet = lazy(() => import('./screens/browser-wallet'))
// the offline phone's request over the wallet's screens; another route cancels it, as does a lock
const PhoneExchange = lazy(() => import('./screens/signer-exchange').then(m => ({ default: m.SignerExchange })))
// the recovery words, typed for a request over the wallet's screens; ends as the phone's does
const WordsPrompt = lazy(() => import('./screens/words-ask').then(m => ({ default: m.WordsPrompt })))
const FlatWallet = lazy(() => import('./screens/flat-wallet'))
const FlatChains = lazy(() => import('./screens/flat-chains'))
const FlatGuardian = lazy(() => import('./screens/flat-guardian'))

function page(mode: WalletRoute, path: string) {
  // one wallet screen across its routes, Security's too (browser-wallet.tsx), so a site connected
  // to the wallet stays connected while it moves between them
  if (mode === 'ordinary') return <BrowserWallet path={path} />
  if (mode === 'guardian') return <FlatGuardian />
  if (mode === 'chains') return <FlatChains />
  if (path === '/flat') return <FlatWallet />
  if (path === '/install') return <Install />
  return <Welcome fixture />
}

export default function Wallet(props: { mode: WalletRoute; path: string }) {
  // the side panel's camera window (lib/extension.ts) opens no wallet
  return inExtension() && location.search === CAMERA_QUERY ? <AllowCamera /> : <Opened {...props} />
}

function Opened({ mode, path }: { mode: WalletRoute; path: string }) {
  const [env, setEnv] = useState<Env>()
  const [fatal, setFatal] = useState('')
  useEffect(() => watchPointerDowns(), [])
  useEffect(() => {
    let closed = false
    let db: IDBDatabase | undefined
    async function open() {
      if (!globalThis.indexedDB || !navigator.locks) throw new Error('This wallet requires IndexedDB and Web Locks.')
      const profile = await activeProfile(indexedDB)
      db = await openDb(indexedDB, profile.db, () => setFatal('Another version opened this profile. Reload to continue.'))
      if (closed) return db.close()
      const phone = mode === 'ordinary' && !import.meta.env.VITE_FLAT_RELAYER && !flatTestnets() && await get(db, 'settings', PHONE_PROFILE)
      await assertWalletProfile(db, phone ? 'phone' : mode)
      if (closed) return
      await resumeVault(db)
      if (!closed) setEnv({ db, core: core() })
    }
    open().catch(error => { if (!closed) setFatal(short(error)) })
    return () => {
      closed = true
      closeCore()
      db?.close()
    }
  }, [mode])
  if (fatal) return <Screen title="Winterlock"><p class="error" role="alert">{fatal}</p></Screen>
  if (!env) return <p>Opening wallet…</p>
  return (
    <WalletContext.Provider value={{ env }}>
      <ScreenDb.Provider value={env.db}>
        <div class="dock-pages">
          <VaultGate path={path}>
            <Suspense fallback={<p>Opening wallet…</p>}>{page(mode, path)}</Suspense>
            {mode === 'ordinary' && <Suspense fallback={null}><PhoneExchange key={path} db={env.db} /></Suspense>}
            {mode === 'ordinary' && <Suspense fallback={null}><WordsPrompt key={path} db={env.db} /></Suspense>}
          </VaultGate>
        </div>
      </ScreenDb.Provider>
    </WalletContext.Provider>
  )
}

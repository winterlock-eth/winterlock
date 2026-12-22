import { render } from 'preact'
import { lazy, Suspense } from 'preact/compat'
import { useEffect, useState } from 'preact/hooks'
import { browserWallet } from './lib/browser-profile'
import { walletRoute } from './lib/wallet-route'
import { trackInput } from './lib/input-mode'
import './styles.css'
import '../../design/visuals/kit.js'
import '../../design/visuals/turn.js'

const development = import.meta.env.DEV && import.meta.env.MODE === 'development'
// Keep the build flags at the import site. Vite discovers worker assets
// before it removes unused local constants.
const Wallet = import.meta.env.DEV && import.meta.env.MODE === 'development' &&
  (import.meta.env.VITE_FLAT_RPC || import.meta.env.VITE_FLAT_GUARDIAN_MODE === '1' || import.meta.env.VITE_FLAT_NETWORKS === 'testnets')
  ? lazy(() => import('./wallet')) : null

function route() {
  return location.hash.slice(1) || '/'
}

function App() {
  const [path, setPath] = useState(route())
  useEffect(() => {
    const change = () => {
      setPath(route())
      // a screen opens at its top; Activity's way back scrolls it as it was once it shows (activity.tsx)
      document.querySelector('.dock-pages')?.scrollTo(0, 0)
      scrollTo({ top: 0, behavior: 'instant' })
    }
    addEventListener('hashchange', change)
    return () => removeEventListener('hashchange', change)
  }, [])
  const mode = walletRoute(path, {
    DEV: development,
    VITE_FLAT_RPC: import.meta.env.VITE_FLAT_RPC,
    VITE_FLAT_SECOND_RPC: import.meta.env.VITE_FLAT_SECOND_RPC,
    VITE_FLAT_RELAYER: import.meta.env.VITE_FLAT_RELAYER,
    VITE_FLAT_GUARDIAN_MODE: import.meta.env.VITE_FLAT_GUARDIAN_MODE,
    VITE_FLAT_NETWORKS: import.meta.env.VITE_FLAT_NETWORKS,
  }, browserWallet)
  if (Wallet && mode) return (
    <Suspense fallback={<p>Opening wallet…</p>}>
      <Wallet key={mode} mode={mode} path={path} />
    </Suspense>
  )
  // No wallet module, storage, worker or provider opens in a release build.
  return (
    <main class="screen" data-testid="wallet-unavailable">
      <div class="body welcome">
        <h1 class="t-h1">Winterlock Wallet</h1>
        <p>Wallet access is unavailable in this build or on this route. Public networks are disabled.</p>
        <p class="t-small">For local testing, use a configured Anvil development build with a fresh browser profile.</p>
        {development && path !== '/' && <a class="btn btn--secondary" href="#/">Return to start</a>}
      </div>
    </main>
  )
}

trackInput()
render(<App />, document.getElementById('app')!)

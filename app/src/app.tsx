// Context for the separate design catalog. The wallet boots in main.tsx
// and uses WalletContext, which has no administrative account state.
import { createContext } from 'preact'
import { useContext } from 'preact/hooks'
import type { SafeAccount } from './lib/db'
import type { Env } from './lib/flows'

export interface AppState {
  env: Env
  /** Public address for read-only Safe previews. */
  safeAccount: SafeAccount | null
  reload(): Promise<void>
}

export const AppContext = createContext<AppState | null>(null)

export function useApp(): AppState {
  const s = useContext(AppContext)
  if (!s) throw new Error('no app state')
  return s
}

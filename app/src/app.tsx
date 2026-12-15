// Context for the separate design catalog. The wallet boots in main.tsx
// and uses WalletContext, which has no administrative account state.
import { createContext } from 'preact'
import { useContext } from 'preact/hooks'
import type { AdminDeviceRecord } from './lib/db'
import type { Env } from './lib/flows'

export interface AppState {
  env: Env
  /** this browser's device key under an AdminOwner, once set up */
  adminDevice: AdminDeviceRecord | null
  /** the owner is of AdminOwner's first version (set up with 0.2): this version can't manage it */
  earlierOwner?: boolean
  reload(): Promise<void>
}

export const AppContext = createContext<AppState | null>(null)

export function useApp(): AppState {
  const s = useContext(AppContext)
  if (!s) throw new Error('no app state')
  return s
}

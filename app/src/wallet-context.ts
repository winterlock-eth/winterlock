import { createContext } from 'preact'
import { useContext } from 'preact/hooks'
import type { Env } from './lib/flat-owner'

export const WalletContext = createContext<{ env: Env } | null>(null)

export function useWallet() {
  const state = useContext(WalletContext)
  if (!state) throw new Error('No wallet session.')
  return state
}

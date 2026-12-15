export type WalletRoute = 'ordinary' | 'fixture' | 'chains' | 'guardian'

function loopback(raw: string | undefined) {
  if (!raw) return false
  try {
    const url = new URL(raw)
    return url.protocol === 'http:' && url.hostname === '127.0.0.1' && !url.username && !url.password &&
      url.pathname === '/' && !url.search && !url.hash
  } catch {
    return false
  }
}

/** A fragment can select a screen but never configure a signer or endpoint. */
export function walletRoute(path: string, env: Partial<ImportMetaEnv>, ordinary: boolean): WalletRoute | null {
  if (!env.DEV) return null
  if (env.VITE_FLAT_GUARDIAN_MODE === '1') return !ordinary && path === '/flat/guardian' ? 'guardian' : null
  if (!loopback(env.VITE_FLAT_RPC) || (env.VITE_FLAT_RELAYER && !loopback(env.VITE_FLAT_RELAYER))) return null
  if (ordinary) {
    if (path === '/setup/start/phone' && !env.VITE_FLAT_RELAYER) return 'ordinary'
    return ['/', '/settings', '/install', '/setup/start/create'].includes(path) ||
      /^\/safe\/31337\/0x[\da-fA-F]{40}\/(send|receive|activity|token\/(native|0x[\da-fA-F]{40}))$/.test(path) ? 'ordinary' : null
  }
  if (env.VITE_FLAT_SECOND_RPC) return path === '/flat/chains' && loopback(env.VITE_FLAT_SECOND_RPC) ? 'chains' : null
  return ['/', '/flat', '/install'].includes(path) ? 'fixture' : null
}

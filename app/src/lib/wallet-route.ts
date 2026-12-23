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

/** The test networks' wallet takes the hosted relayer, another https one, or one on 127.0.0.1. */
function relayerOrigin(raw: string | undefined) {
  if (!raw) return true
  try {
    const url = new URL(raw)
    return (url.protocol === 'https:' || loopback(raw)) && !url.username && !url.password &&
      url.pathname === '/' && !url.search && !url.hash
  } catch {
    return false
  }
}

/** The welcome's doors (screens/side-doors.tsx): "I have a wallet", the intros, their setups, the way back from the
 * recovery words, and More options'. */
const DOORS = /^\/setup\/(start\/(words|wallet\/other|(wallet|safe)(\/next)?)|device\/(phone|board))$/

/** A fragment can select a screen but never configure a signer or endpoint. */
export function walletRoute(path: string, env: Partial<ImportMetaEnv>, ordinary: boolean): WalletRoute | null {
  if (!env.DEV) return null
  if (env.VITE_FLAT_NETWORKS !== undefined && env.VITE_FLAT_NETWORKS !== '') {
    // The test networks (lib/flat-networks.ts): the ordinary wallet alone, with no local chain.
    if (env.VITE_FLAT_NETWORKS !== 'testnets' || !ordinary || env.VITE_FLAT_RPC || env.VITE_FLAT_SECOND_RPC ||
        env.VITE_FLAT_GUARDIAN_MODE || !relayerOrigin(env.VITE_FLAT_RELAYER)) return null
    // our screens' routes (screens/router.tsx): Settings and its parts, Security's This browser
    // (wallet.tsx), a Safe's Home, Details, what waits and a queued transaction, Send's list, its
    // form on a token and the payment that waits (screens/flat-send.tsx); Connected sites
    // (screens/flat-sites.tsx); Activity, filtered to a token, or as a row left it (screens/
    // activity.tsx, BACK), and an entry's details, by its id as
    // Activity writes it (lib/activity.ts, detailPage: a hash, and a transfer in's log index after
    // an encoded ":"); the welcome's doors: the intros and the setups they and More options start
    // (screens/side-doors.tsx); Add a Safe at an address alone, on the wallet's network
    // (screens/join.tsx); Check, and what it found of an address (screens/check.tsx)
    return ['/', '/settings', '/install', '/setup/start/create', '/security', '/security/lock', '/security/password', '/security/passkey', '/security/use-password', '/security/words'].includes(path) ||
      /^\/settings\/[a-z-]+$/.test(path) || DOORS.test(path) ||
      /^\/safe\/(84532|421614|11155111)\/0x[\da-fA-F]{40}(\/(send(\/waiting|\/(pick|token)\/(native|0x[\da-fA-F]{40}))?|receive|activity(\/(back|native|0x[\da-fA-F]{40}|tx\/0x[\da-fA-F]{64}(%3A\d+)?))?|details|waiting|owners|sites|tx\/0x[\da-fA-F]{64}|token\/(native|0x[\da-fA-F]{40})))?$/.test(path) ||
      /^\/join(\/(84532|421614|11155111)\/0x[\da-fA-F]{40}(\/(key|review|sending|done|ask|guide(\/choose|\/(add|raise|rotate)\/[1-2])?))?|\/0x[\da-fA-F]{40})?$/.test(path) ||
      /^\/check(\/(84532|421614|11155111)\/0x[\da-fA-F]{40})?$/.test(path) ? 'ordinary' : null
  }
  if (env.VITE_FLAT_GUARDIAN_MODE === '1') return !ordinary && path === '/flat/guardian' ? 'guardian' : null
  if (!loopback(env.VITE_FLAT_RPC) || (env.VITE_FLAT_RELAYER && !loopback(env.VITE_FLAT_RELAYER))) return null
  if (ordinary) {
    if (path === '/setup/start/phone' && !env.VITE_FLAT_RELAYER) return 'ordinary'
    return ['/', '/settings', '/install', '/setup/start/create', '/security', '/security/words'].includes(path) || DOORS.test(path) ||
      /^\/safe\/31337\/0x[\da-fA-F]{40}\/(send|receive|activity|sites|token\/(native|0x[\da-fA-F]{40}))$/.test(path) ? 'ordinary' : null
  }
  if (env.VITE_FLAT_SECOND_RPC) return path === '/flat/chains' && loopback(env.VITE_FLAT_SECOND_RPC) ? 'chains' : null
  return ['/', '/flat', '/install'].includes(path) ? 'fixture' : null
}

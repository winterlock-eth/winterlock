// The development wallet uses Safe's locally compiled release. Pin these
// artifacts at build time, independently of any response from the RPC.
import { readFileSync } from 'node:fs'
import { type Hex, keccak256 } from 'viem'

export function walletPins(env: Record<string, string | undefined>, mode: string) {
  if (!env.VITE_FLAT_WALLET) return null
  if (env.VITE_FLAT_WALLET !== '1' || mode !== 'development' || env.NODE_ENV === 'production' ||
      env.MAINNETS_ON || env.CHAINS_ON || env.RELAYER_URL)
    throw new Error('The local wallet requires a development build with no public network configuration.')
  for (const raw of [env.VITE_FLAT_RPC, ...(env.VITE_FLAT_RELAYER ? [env.VITE_FLAT_RELAYER] : [])]) {
    if (!raw) throw new Error('The local wallet requires VITE_FLAT_RPC.')
    const url = new URL(raw)
    if (url.protocol !== 'http:' || url.hostname !== '127.0.0.1' || url.username || url.password ||
        url.pathname !== '/' || url.search || url.hash) throw new Error('The local wallet requires loopback URLs.')
  }
  const names = ['SafeProxyFactory', 'SafeL2', 'SafeProxy', 'CompatibilityFallbackHandler', 'MultiSendCallOnly']
  return Object.fromEntries(names.map(name => {
    const url = new URL(`../../contracts/lib/safe-smart-account-v1.4.1/build/forge-out/${name}.sol/${name}.json`, import.meta.url)
    const code = JSON.parse(readFileSync(url, 'utf8')).deployedBytecode.object as Hex
    if (!/^0x(?:[a-fA-F0-9]{2})+$/.test(code)) throw new Error('Missing local Safe artifact for ' + name)
    return [name, keccak256(code)]
  }))
}

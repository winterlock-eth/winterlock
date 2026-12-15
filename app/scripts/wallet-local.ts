// The development wallet uses Safe's locally compiled release. Pin these
// artifacts at build time, independently of any response from the RPC.
// With VITE_FLAT_NETWORKS=testnets it runs on the test networks instead,
// against Safe's canonical release there.
import { readFileSync } from 'node:fs'
import { type Hex, keccak256 } from 'viem'
import { SAFE_141_CODE } from '../src/lib/solo'

/** The endpoints a test networks build may name: the relayer and one RPC per network. */
const TESTNET_RPCS = ['VITE_FLAT_RPC_84532', 'VITE_FLAT_RPC_421614', 'VITE_FLAT_RPC_11155111']

function testnetEndpoint(name: string, raw: string, origin: boolean) {
  let url: URL
  try {
    url = new URL(raw)
  } catch {
    throw new Error(`${name} is not a URL.`)
  }
  const loopback = url.protocol === 'http:' && url.hostname === '127.0.0.1'
  if ((url.protocol !== 'https:' && !loopback) || url.username || url.password ||
      (origin && (url.pathname !== '/' || url.search || url.hash)))
    throw new Error(`${name} must be an https${origin ? ' origin' : ' URL'} without credentials, or on 127.0.0.1.`)
}

export function walletPins(env: Record<string, string | undefined>, mode: string) {
  if (!env.VITE_FLAT_WALLET) {
    if (env.VITE_FLAT_NETWORKS) throw new Error('VITE_FLAT_NETWORKS requires VITE_FLAT_WALLET=1 in a development build.')
    return null
  }
  if (env.VITE_FLAT_WALLET !== '1' || mode !== 'development' || env.NODE_ENV === 'production' ||
      env.MAINNETS_ON || env.CHAINS_ON || env.RELAYER_URL)
    throw new Error('The local wallet requires a development build with no public network configuration.')
  if (env.VITE_FLAT_NETWORKS) {
    // The test networks (src/lib/flat-networks.ts): Safe's canonical release, no local chain.
    if (env.VITE_FLAT_NETWORKS !== 'testnets') throw new Error('VITE_FLAT_NETWORKS accepts only testnets.')
    if (env.VITE_FLAT_RPC || env.VITE_FLAT_SECOND_RPC || env.VITE_FLAT_GUARDIAN_MODE)
      throw new Error('The test networks wallet has no local chain: unset VITE_FLAT_RPC.')
    for (const name of Object.keys(env).filter(n => /^VITE_FLAT_RPC_/.test(n) && env[n]))
      if (!TESTNET_RPCS.includes(name)) throw new Error(`${name} names no test network of the wallet.`)
    if (env.VITE_FLAT_RELAYER) testnetEndpoint('VITE_FLAT_RELAYER', env.VITE_FLAT_RELAYER, true)
    for (const name of TESTNET_RPCS) if (env[name]) testnetEndpoint(name, env[name]!, false)
    return { ...SAFE_141_CODE } as Record<string, string>
  }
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

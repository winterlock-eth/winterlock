// CHAINS_ON may add testnets to Sepolia. Public release builds remain disabled.

import type { Address } from 'viem'

/** Multicall3 (github.com/mds1/multicall), at the same address on each network that has it: an
 * account's ETH and its balances of the tokens the app knows read in one call, each other token's
 * reads in a call of their own (lib/held-tokens.ts, readSafely). */
export const MULTICALL3: Address = '0xcA11bde05977b3631167028862bE2a173976CA11'

export interface ChainConfig {
  id: number
  name: string
  enabled: boolean
  mainnet?: boolean
  /** Public endpoint, used unless the member sets their own in Settings. */
  defaultRpc: string
  /** Safe's Transaction Service, or null on a chain it doesn't serve: there the relayer's queue is
   * the only queue (queues.ts) and Find your Safes doesn't ask it (find-safes.ts). */
  service: string | null
  /** Safe's app, for adding an owner, or null on a chain it doesn't list. */
  safeApp: string | null
  explorer: string
  /** The prefix Safe's app uses in its URLs, such as sep:0x... */
  shortName: string
  /** An L2: the texts say that a Safe there is only as safe as that L2 (l2.ts). */
  l2?: boolean
  /** Multicall3 is at MULTICALL3 (viem's chain definitions name it on each network here, and each
   * network's public endpoint answers its aggregate3 there, 2026-12-14; Base and Base Sepolia's
   * endpoints have its code there, 2026-12-15). */
  multicall3?: boolean
}

export const CHAINS: ChainConfig[] = [
  {
    id: 11155111,
    name: 'Sepolia',
    enabled: true,
    defaultRpc: 'https://ethereum-sepolia-rpc.publicnode.com',
    service: 'https://api.safe.global/tx-service/sep/api',
    safeApp: 'https://app.safe.global',
    explorer: 'https://sepolia.etherscan.io',
    shortName: 'sep',
    multicall3: true,
  },
  {
    // Safe's config service doesn't list Arbitrum Sepolia (it answers 404, 2026-12-11 and
    // 2026-12-15), so there is no Transaction Service and no Safe's app on it
    id: 421614,
    name: 'Arbitrum Sepolia',
    enabled: false,
    // the official endpoint: about 32 minutes of state, enough for the reads pinned to a block
    // (chain.ts); publicnode's keeps 120 blocks, about 37 seconds
    defaultRpc: 'https://sepolia-rollup.arbitrum.io/rpc',
    service: null,
    safeApp: null,
    explorer: 'https://sepolia.arbiscan.io',
    shortName: 'arb-sep',
    multicall3: true,
    l2: true,
  },
  {
    // Safe's config service lists Base Sepolia, with its Transaction Service and Safe's app
    // (safe-config.safe.global, 2026-12-15)
    id: 84532,
    name: 'Base Sepolia',
    enabled: false,
    // the official endpoint (docs.base.org): state read 10 million blocks back (2026-12-15),
    // eth_getLogs over at most 201 blocks (find-safes.ts)
    defaultRpc: 'https://sepolia.base.org',
    service: 'https://api.safe.global/tx-service/basesep/api',
    safeApp: 'https://app.safe.global',
    explorer: 'https://sepolia.basescan.org',
    shortName: 'basesep',
    multicall3: true,
    l2: true,
  },
  {
    id: 1,
    name: 'Ethereum',
    mainnet: true,
    enabled: false,
    defaultRpc: 'https://ethereum-rpc.publicnode.com',
    service: 'https://api.safe.global/tx-service/eth/api',
    safeApp: 'https://app.safe.global',
    explorer: 'https://etherscan.io',
    shortName: 'eth',
    multicall3: true,
  },
  {
    id: 42161,
    mainnet: true,
    name: 'Arbitrum One',
    enabled: false,
    defaultRpc: 'https://arb1.arbitrum.io/rpc',
    service: 'https://api.safe.global/tx-service/arb1/api',
    safeApp: 'https://app.safe.global',
    explorer: 'https://arbiscan.io',
    shortName: 'arb1',
    multicall3: true,
    l2: true,
  },
  {
    id: 8453,
    mainnet: true,
    name: 'Base',
    enabled: false,
    // the official endpoint (docs.base.org)
    defaultRpc: 'https://mainnet.base.org',
    service: 'https://api.safe.global/tx-service/base/api',
    safeApp: 'https://app.safe.global',
    explorer: 'https://basescan.org',
    shortName: 'base',
    multicall3: true,
    l2: true,
  },
]

const testnets: readonly number[] = typeof __CHAINS_ON__ === 'undefined' ? [] : __CHAINS_ON__
const mainnets: readonly number[] = typeof __MAINNETS_ON__ === 'undefined' ? [] : __MAINNETS_ON__

export const chainOn = (c: ChainConfig) => mainnets.length ? !!c.mainnet && mainnets.includes(c.id) : !c.mainnet && (c.enabled || testnets.includes(c.id))
export const enabledChains = () => CHAINS.filter(chainOn)
export const chainEnabled = (id: number) => CHAINS.some((c) => c.id === id && chainOn(c))

export function chainById(id: number): ChainConfig {
  const c = CHAINS.find((x) => x.id === id)
  if (!c) throw new Error(`unknown chain ${id}`)
  return c
}

/** A test network's mark (design/components.css, 43): a letter on a disc of the palette, as a test
 * network has no logo (design/network-logos/ holds the mainnets'): Sepolia an S, Arbitrum Sepolia
 * Arbitrum's A, Base Sepolia Base's B. A mainnet shows its logo (ui.tsx, NetworkMark). */
export type NetMark = 'sepolia' | 'arbitrum' | 'base'

const MARKS: Record<number, NetMark> = { 11155111: 'sepolia', 421614: 'arbitrum', 84532: 'base' }

/** The mark of the test network `chain`, or null for a mainnet, which shows its logo. */
export const netMarkOf = (chain: number): NetMark | null => MARKS[chain] ?? null

/** Safe's Transaction Service on the chain, or null where it runs none. */
export const serviceOf = (chainId: number): string | null => chainById(chainId).service

/** scheme://host only: an RPC URL may carry an API key in its path (rpc.py's safe_url). */
export function safeUrl(url: string): string {
  try {
    const u = new URL(url)
    return `${u.protocol}//${u.host}`
  } catch {
    return 'an invalid URL'
  }
}

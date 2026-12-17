// CHAINS_ON may add testnets to Sepolia. Public release builds remain disabled.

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

/** A network's mark (design/components.css, "Network marks"): Ethereum's is ETH's diamond, every
 * other network's a letter on a disc of the palette; a test network takes its mainnet's. */
export type NetMark = 'ethereum' | 'sepolia' | 'arbitrum' | 'base'

const MARKS: Record<number, NetMark> = { 1: 'ethereum', 11155111: 'sepolia', 42161: 'arbitrum', 421614: 'arbitrum', 8453: 'base', 84532: 'base' }

/** The mark of the network `chain`, or null for one the design system has none for. */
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

// A site that asks for an L2 (wallet_switchEthereumChain, wallet_addEthereumChain, or EIP-5792's
// wallet_sendCalls with its chainId): when the request cannot be honored, it is refused
// with why, and the side panel says so too (screens/batch.tsx's bar), as lib/quiet.ts's
// bar says a site is quieted. Kept in the panel's memory only. And the networks the site bar offers
// a site to connect on, with their logos (below).

import { CHAINS, type ChainConfig, chainById, chainOn, enabledChains } from './chains'
import { CODE, RpcFail } from './dapp'

/** Why a site doesn't get an L2: to the site, and in the side panel. */
export const siteL2Why = (c: ChainConfig) =>
  chainOn(c)
    ? `This connection is on another network. Connect a Safe on ${c.name} first.`
    : `Winterlock connects sites on ${enabledChains().map((n) => n.name).join(', ')} only: it doesn’t serve ${c.name} yet.`

/** `origin` asked for an L2 this app knows: refused with why, and noted for the side panel. Null
 * for any other chain, which the caller refuses as before. */
export function siteL2Refusal(origin: string, chainId: bigint, code: number = CODE.unknownChain): RpcFail | null {
  let c: ChainConfig
  try {
    c = chainById(Number(chainId))
  } catch {
    return null
  }
  if (!c.l2 || BigInt(c.id) !== chainId) return null
  noteChainRefused(origin, c)
  return new RpcFail(code, siteL2Why(c))
}

export interface ChainRefused {
  origin: string
  chain: string
  why: string
  at: number
}

// the refusals the side panel shows, in its memory only, as lib/quiet.ts keeps its own
let refused: ChainRefused[] = []
const watchers = new Set<() => void>()

export function watchChainRefusals(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}
const notify = () => {
  for (const f of watchers) f()
}

/** A site's request for an L2 was refused: the panel says so, once per site and chain. */
export function noteChainRefused(origin: string, c: ChainConfig, now = Date.now()) {
  refused = [...refused.filter((r) => !(r.origin === origin && r.chain === c.name)), { origin, chain: c.name, why: siteL2Why(c), at: now }]
  notify()
}

export const chainRefusals = (): ChainRefused[] => refused

/** The member has read it. */
export function dismissChainRefusal(r: ChainRefused) {
  refused = refused.filter((x) => x !== r)
  notify()
}

// The networks the site bar offers a site (screens/site-bar.tsx): the build's, each with its logo
// where the design copy has one (design/network-logos/<chain id>.svg, design/README.md, "Network
// logos"), and in a build of mainnets those the wallet doesn't serve yet but will, shown and not to
// be chosen.

/** Each network's logo, by its chain id. */
const LOGOS: Record<number, string> = Object.fromEntries(
  Object.entries(import.meta.glob<string>('../../../design/network-logos/*.svg', { eager: true, query: '?url', import: 'default' })).map(([path, url]) => [
    Number(path.slice(path.lastIndexOf('/') + 1, -'.svg'.length)),
    url,
  ]),
)

/** The logo of the network `chain`, or null for one the design copy has none for (a test network). */
export const networkLogo = (chain: number): string | null => LOGOS[chain] ?? null

/** Networks the wallet doesn't serve yet but will: Base. */
export const PLANNED: readonly { id: number; name: string }[] = [{ id: 8453, name: 'Base' }]

/** The play page's stand-in for a build of mainnets (src/play/states.ts): the networks the site bar
 * offers in place of the build's. Empty outside the play page. */
export const STAND_IN_NETWORKS: number[] = []

/** The networks a site may be connected on, the build's (or the play page's stand-in), and those
 * planned, which a build of mainnets shows beside them. */
export function connectNetworks(): { chains: number[]; planned: number[] } {
  const chains = STAND_IN_NETWORKS.length ? [...STAND_IN_NETWORKS] : enabledChains().map((c) => c.id)
  const mainnets = chains.length > 0 && chains.every((id) => !!CHAINS.find((c) => c.id === id)?.mainnet)
  return { chains, planned: mainnets ? PLANNED.map((p) => p.id).filter((id) => !chains.includes(id)) : [] }
}

/** A network's name: the app's, else a planned one's. */
export const networkName = (chain: number): string => CHAINS.find((c) => c.id === chain)?.name ?? PLANNED.find((p) => p.id === chain)?.name ?? `Network ${chain}`

// The flat wallet's networks (#273). A local development build runs on loopback Anvil (31337,
// 31338), as before. A development build with VITE_FLAT_NETWORKS=testnets runs on Sepolia,
// Arbitrum Sepolia and Base Sepolia instead, through a relayer only: no local chain and no direct
// sends. A wallet works on the one network chosen at its setup. Release builds have neither
// (main.tsx, wallet-route.ts, scripts/wallet-local.ts).
//
// On a test network every write and signature first checks, in one eth_call, the node's chain id
// and the code at each pinned address (flat-owner.ts, addresses): the CREATE2 deployer and the
// seven shared flat contracts at the manifest's addresses and runtime hashes
// (contracts/flat-owner.json), the two of the leanSPHINCS:160-v1 profile
// (contracts/flat-leansphincs-160.json), and Safe's canonical v1.4.1 contracts (solo.ts, SAFE_141_CODE).
// Their code is the same on all three networks (eth_getCode, 2026-12-15). Multicall3 isn't pinned:
// its code differs on Arbitrum Sepolia, and the wallet doesn't call it.
import { type Address, type Hex, getAddress } from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { chainById } from './chains'
import { LEAN160_PINS } from './flat-lean160'
import { MULTISEND } from './safe'
import { SAFE_141, SAFE_141_CODE } from './solo'

/** The test networks, Base Sepolia first: the one a setup preselects. */
export const FLAT_TESTNETS: readonly number[] = [84532, 421614, 11155111]
export const DEFAULT_FLAT_TESTNET = 84532

type Env = Partial<ImportMetaEnv>

/** Whether this build runs the flat wallet on the test networks: a development build only. */
export function flatTestnets(env: Env = import.meta.env): boolean {
  return !!env.DEV && env.VITE_FLAT_NETWORKS === 'testnets'
}

/** Whether this is a flat wallet's build: on the test networks (flatTestnets), or on local Anvil
 * (VITE_FLAT_RPC). Its relayer is the build's (lib/relayer.ts, relayerUrl), not Settings'. */
export function flatBuild(env: Env = import.meta.env): boolean {
  return flatTestnets(env) || !!env.VITE_FLAT_RPC
}

export const isFlatTestnet = (chain: number): boolean => FLAT_TESTNETS.includes(chain)

/** What the screens call the network: a test network's name, or the local chain. */
export const flatNetworkName = (chain: number): string =>
  isFlatTestnet(chain) ? chainById(chain).name : `Local Anvil · chain ${chain}`

/** Why `raw` can't be an endpoint of the test networks' wallet, or null: https without
 * credentials, or plain http on 127.0.0.1 (a local copy of a network, in development). */
export function endpointProblem(raw: string): string | null {
  let u: URL
  try {
    u = new URL(raw)
  } catch {
    return 'it is not a URL'
  }
  if (u.username || u.password) return 'it carries credentials'
  if (u.protocol === 'https:') return null
  if (u.protocol === 'http:' && u.hostname === '127.0.0.1') return null
  return 'it is not https'
}

/** The RPC overrides a development build may set, one per network (static, for Vite's build). */
const overrides = (): Record<number, string | undefined> => ({
  84532: import.meta.env.VITE_FLAT_RPC_84532,
  421614: import.meta.env.VITE_FLAT_RPC_421614,
  11155111: import.meta.env.VITE_FLAT_RPC_11155111,
})

/** The RPC the wallet reads `chain` through: VITE_FLAT_RPC_<chain id>, else chains.ts's public one. */
export function flatRpcUrl(chain: number, override: string | undefined = overrides()[chain]): string {
  if (!isFlatTestnet(chain)) throw new Error(`Chain ${chain} isn’t one of this wallet’s test networks.`)
  const url = override || chainById(chain).defaultRpc
  const problem = endpointProblem(url)
  if (problem) throw new Error(`The RPC for ${chainById(chain).name} can’t be used: ${problem}.`)
  return url
}

export interface Pin {
  name: string
  address: Address
  codeHash: Hex
}

/** The code a test network must have for the wallet to write or sign there. */
export const TESTNET_PINS: readonly Pin[] = [
  { name: 'CREATE2 deployer', address: getAddress(manifest.deployer), codeHash: manifest.deployerRuntimeKeccak256 as Hex },
  ...Object.entries(manifest.contracts).map(([name, c]) => ({ name, address: getAddress(c.address), codeHash: c.runtimeKeccak256 as Hex })),
  ...LEAN160_PINS,
  { name: 'SafeL2 1.4.1', address: SAFE_141.singletonL2, codeHash: SAFE_141_CODE.SafeL2 },
  { name: 'SafeProxyFactory 1.4.1', address: SAFE_141.factory, codeHash: SAFE_141_CODE.SafeProxyFactory },
  { name: 'CompatibilityFallbackHandler 1.4.1', address: SAFE_141.fallbackHandler, codeHash: SAFE_141_CODE.CompatibilityFallbackHandler },
  { name: 'MultiSendCallOnly 1.4.1', address: MULTISEND.address, codeHash: SAFE_141_CODE.MultiSendCallOnly },
]

/** Init code that returns CHAINID and then the EXTCODEHASH of each address, one word each: per
 * address PUSH20, EXTCODEHASH, PUSH2 offset, MSTORE; then RETURN. Nothing is written. */
export function codeHashProbe(addresses: readonly Address[]): Hex {
  const word = (n: number) => n.toString(16).padStart(4, '0')
  let code = '46600052'
  addresses.forEach((a, i) => {
    code += `73${a.slice(2).toLowerCase()}3f61${word(32 * (i + 1))}52`
  })
  return `0x${code}61${word(32 * (addresses.length + 1))}6000f3`
}

/** Why the node's answer to the probe doesn't match `chain` and the pins, or null. */
export function pinProblem(chain: number, data: Hex | undefined, pins: readonly Pin[] = TESTNET_PINS): string | null {
  const name = chainById(chain).name
  const raw = (data ?? '0x').slice(2)
  if (raw.length !== 64 * (pins.length + 1)) return `The RPC for ${name} answered the code check wrongly. The wallet won’t sign or send there.`
  const word = (i: number) => `0x${raw.slice(64 * i, 64 * i + 64)}`.toLowerCase()
  const id = BigInt(word(0))
  if (id !== BigInt(chain)) return `The RPC for ${name} is on chain ${id}. The wallet won’t sign or send there.`
  const wrong = pins.filter((p, i) => word(i + 1) !== p.codeHash.toLowerCase())
  if (!wrong.length) return null
  const first = wrong[0]
  return `${name} doesn’t have the expected ${first.name} at ${first.address}${wrong.length > 1 ? ` (and ${wrong.length - 1} more)` : ''}. The wallet won’t sign or send there.`
}

/** Checks `chain`'s id and pinned code at its latest block: one eth_call. Throws a clear refusal. */
export async function checkTestnetCode(client: { call(a: { data: Hex }): Promise<{ data?: Hex }> }, chain: number) {
  const { data } = await client.call({ data: codeHashProbe(TESTNET_PINS.map(p => p.address)) })
  const problem = pinProblem(chain, data)
  if (problem) throw new Error(problem)
}

// The chain: a client per chain at the member's RPC, Safe reads, and an owner contract's EIP-1271
// answer. The app sends no transactions itself: the relayer does (lib/relayer.ts).
// No log scans: free RPC tiers limit them (10 blocks on Alchemy's, 2.5 s on Arbitrum).

import manifest from '../../../contracts/flat-owner.json'
import { type Address, type PublicClient, createPublicClient, custom, getAddress, http, parseAbi, toHex } from 'viem'
import { type ChainConfig, chainById, chainOn, safeUrl } from './chains'
import { type Hex, setting } from './db'
import { flatRpcUrl, flatTestnets, isFlatTestnet } from './flat-networks'
import type { Core } from './keylog'
import { TEXTS as RPC_TEXTS, rpcReason } from './rpc-errors'
import { SAFE_ABI } from './safe'

/** EIP-1271, as every Winterlock owner answers it. */
const EIP1271_ABI = parseAbi(['function isValidSignature(bytes32 hash, bytes signature) view returns (bytes4)'])

export const MAGIC = '0x1626ba7e'

export interface Ctx {
  chain: ChainConfig
  rpcUrl: string
  client: PublicClient
}

/** The RPC the app reads `chainId` through: the one Settings names, else the chain's public
 * default. In the test networks' build, the build's for each of them (lib/flat-networks.ts,
 * flatRpcUrl), whatever Settings names, as the flat wallet reads its own network. */
export async function rpcUrlFor(db: IDBDatabase, chainId: number): Promise<string> {
  if (flatTestnets() && isFlatTestnet(chainId)) return flatRpcUrl(chainId)
  return (await setting<string>(db, `rpc:${chainId}`)) || chainById(chainId).defaultRpc
}

/** The play page's stand-in for a build of mainnets (src/play/states.ts): the networks the screens
 * cover in place of the build's, each by the chain it is read on (`chain`), the network it shows as
 * (`as`: its name and logo, lib/account-networks.ts, shownAs) and, for one the build doesn't use,
 * how it is read (`ctx`), which ctxFor gives in place of the build's RPC. In the flat wallet, its
 * one network, read through its own RPC (lib/account-networks.ts, flatNetwork). Empty elsewhere. */
export const NETWORKS_STAND_IN: { chain: number; as: number; ctx?: () => Promise<Ctx> }[] = []

const contexts = new Map<string, Ctx>()

/** The reads whose block a client pins, and where their block parameter sits (the two runs of a
 * transaction before signing too: lib/balance-changes.ts). */
const BLOCK_PARAM: { [method: string]: number } = { eth_call: 1, eth_getCode: 1, eth_getStorageAt: 2, eth_getBalance: 1, eth_getTransactionCount: 1, eth_simulateV1: 1, debug_traceCall: 1 }

/** A node's answer when it hasn't a block yet (geth, Erigon, Nethermind, Reth). */
const UNKNOWN_BLOCK = /header not found|block not found|unknown block|could not be found|no such block/i

/**
 * A client of `rpcUrl` that never reads older state than it has seen. A public RPC answers from
 * several nodes, one perhaps blocks behind another: a Safe the relayer has just created could show
 * on one read and be gone on the next. Here the head only moves forward: each read of the latest
 * state asks for the head first (reads made together share one ask) and reads the highest block any
 * node has reported, and a node that hasn't that block yet is asked again for a few seconds (as the
 * relayer's pinned views do, relayer/src/chain.ts).
 */
export function monotonicClient(rpcUrl: string, retryMs = 1_000, tries = 8): PublicClient {
  const inner = createPublicClient({ transport: http(rpcUrl, { retryCount: 2, timeout: 30_000 }) }) as PublicClient
  let seen = 0n
  let asking: Promise<bigint> | null = null
  const raise = (b: unknown) => {
    if (typeof b === 'string' && /^0x[0-9a-f]+$/i.test(b) && BigInt(b) > seen) seen = BigInt(b)
  }
  const head = () =>
    (asking ??= (async () => {
      try {
        raise(await inner.request({ method: 'eth_blockNumber' } as never))
        return seen
      } finally {
        asking = null
      }
    })())
  /** A read bound to a block, asked again while the node that answers hasn't that block yet. */
  const atBlock = async (method: string, params: unknown[]) => {
    for (let n = 1; ; n++) {
      try {
        return await inner.request({ method, params } as never)
      } catch (e) {
        if (n >= tries || !UNKNOWN_BLOCK.test(e instanceof Error ? e.message : String(e))) throw e
        await new Promise((ok) => setTimeout(ok, retryMs))
      }
    }
  }
  return createPublicClient({
    transport: custom(
      {
        request: async ({ method, params }: { method: string; params?: unknown }) => {
          if (method === 'eth_blockNumber') return toHex(await head())
          const i = BLOCK_PARAM[method]
          if (i === undefined || !Array.isArray(params)) {
            const r = (await inner.request({ method, params } as never)) as { blockNumber?: unknown } | null
            // a receipt's block is one some node has: the head is at least there
            if (method === 'eth_getTransactionReceipt') raise(r?.blockNumber)
            return r
          }
          const p = [...params]
          if (p[i] === undefined || p[i] === 'latest') p[i] = toHex(await head())
          else raise(p[i])
          return atBlock(method, p)
        },
      },
      // the inner client retries its own transport; retrying here too would multiply the two
      { retryCount: 0 },
    ),
  }) as PublicClient
}

/** A client for the chain at the member's RPC, checked to be that chain; on the play page, a
 * network its stand-in reads its own way (NETWORKS_STAND_IN). */
export async function ctxFor(db: IDBDatabase, chainId: number): Promise<Ctx> {
  const standIn = NETWORKS_STAND_IN.find((n) => n.chain === chainId)?.ctx
  if (standIn) return standIn()
  const chain = chainById(chainId)
  if (!chainOn(chain)) throw new Error(`${chain.name} is disabled in this build.`)
  const rpcUrl = await rpcUrlFor(db, chainId)
  const id = `${chainId} ${rpcUrl}`
  const have = contexts.get(id)
  if (have) return have
  const client = monotonicClient(rpcUrl)
  const got = await client.getChainId().catch((e) => {
    // the endpoint's own words to the developer log only (rpc-errors.ts)
    throw new Error(RPC_TEXTS.refused(rpcReason(e), safeUrl(rpcUrl)))
  })
  // the test networks' build sets the RPC (rpcUrlFor): Settings can't change it there
  if (got !== chainId) throw new Error(`The RPC at ${safeUrl(rpcUrl)} is chain ${got}, not ${chainById(chainId).name}${flatTestnets() ? '' : ': change it in Settings'}.`)
  const ctx = { chain, rpcUrl, client }
  contexts.set(id, ctx)
  return ctx
}

export function forgetContexts() {
  contexts.clear()
}

/** A URL's scheme and host only, wherever one appears in `text`. */
export function stripUrls(text: string): string {
  return text.replace(/\b(https?|wss?):\/\/([^/\s"'<>]+)[^\s"'<>]*/g, '$1://$2')
}

/** An error in one line, without URL paths (viem's messages name the RPC URL, which may hold a key). */
export function short(e: unknown): string {
  const m = (e as any)?.shortMessage ?? (e as Error)?.message ?? String(e)
  return stripUrls(String(m).split('\n')[0]).slice(0, 1000)
}

/** Refuse payments to a candidate member: the ERC-1167 proxy to the pinned implementation
 * followed by a 32-byte genesis key. This bytecode match alone does not establish a verified
 * deployment or registration. */
export async function isOwnerContract(ctx: Ctx, _core: Core, address: Address): Promise<boolean> {
  const code = await ctx.client.getCode({ address })
  return !!code && isMemberCode(code)
}

/** Whether `code` is a Winterlock signer's (a flat member's): the ERC-1167 proxy to the pinned
 * implementation, then a genesis key that isn't all zero. The contract has no member with that key:
 * FlatMember's constructor refuses it (FlatOwner._announce, InvalidKey), and FlatSafeOwner reads a
 * zero key as no genesis (_genesisMaterial), so such code accepts no vote. A label that picks how
 * its signatures are asked (confirmations.ts) and what a Safe's signer is called (flat-owner.ts,
 * ownerKind), never evidence of a registration. */
export function isMemberCode(code: string): boolean {
  const prefix = manifest.member.runtimePrefix.toLowerCase()
  const c = code.toLowerCase()
  return c.length === prefix.length + 64 && c.startsWith(prefix) && !/^0*$/.test(c.slice(prefix.length))
}

/** Why the Safe's own call (not its execTransaction) fails at the latest block, if it does: a
 * recipient that refuses ETH, a balance too small. Only a warning: a transaction queued before it
 * can change that. */
export async function safeCallFails(ctx: Ctx, safe: Address, call: { to: Address; value: bigint; data: Hex }): Promise<string | null> {
  try {
    await ctx.client.call({ account: safe, to: call.to, value: call.value, data: call.data })
    return null
  } catch (e) {
    return short(e)
  }
}

export async function isValidSignature(ctx: Ctx, owner: Address, hash: Hex, data: Uint8Array): Promise<boolean> {
  try {
    const r = await ctx.client.readContract({ address: owner, abi: EIP1271_ABI, functionName: 'isValidSignature', args: [hash, toHex(data)] })
    return r.toLowerCase() === MAGIC
  } catch {
    return false
  }
}

// --- Safe reads ---

export interface SafeState {
  nonce: number
  threshold: number
  owners: Address[]
  version: string
}

export async function safeState(ctx: Ctx, safe: Address, blockNumber?: bigint): Promise<SafeState> {
  const code = await ctx.client.getCode({ address: safe, blockNumber })
  if (!code || code === '0x') throw new Error(`There is no Safe at ${safe} on ${ctx.chain.name}.`)
  const [nonce, threshold, owners, version] = await Promise.all([
    ctx.client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'nonce', blockNumber }),
    ctx.client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'getThreshold', blockNumber }),
    ctx.client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'getOwners', blockNumber }),
    ctx.client.readContract({ address: safe, abi: SAFE_ABI, functionName: 'VERSION', blockNumber }).catch(() => '?'),
  ])
  return { nonce: Number(nonce), threshold: Number(threshold), owners: owners.map((o) => getAddress(o)), version }
}

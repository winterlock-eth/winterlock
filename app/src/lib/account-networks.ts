// The networks an account is on (#195: all networks to see, one network to act). Home adds up what
// the account holds on each, and the switcher shows each one's logo. The member's own Winterlock
// Wallet has one address on every network, so it is on each the build uses. A team Safe is on those
// where a Safe stands at its address, with signers: Home reads that on each network with its
// balances, in the same read (lib/held-tokens.ts, sortedHoldings), the Safe's getThreshold and
// getOwners in a call of their own as any contract the app doesn't know is read (readSafely), and
// keeps it, so the switcher shows its networks without a read. Each network holds a Safe of its own,
// with its own signers, threshold and queue, so a Safe is still acted on one network at a time; where
// its signers differ between networks, its Home says so (signersDiffer). What a team Safe's address
// holds where no Safe stands, read in the same read, Home lists apart and never counts (byStanding,
// #200).
//
// Kept in the settings store:
//   safeNetworks:<safe in lower case>   the networks a team Safe stands on, each with its threshold
//                                       and signers, as Home read them last

import { type Address, decodeFunctionResult, encodeFunctionData, getAddress, isAddressEqual, parseAbi } from 'viem'
import { type Ctx, NETWORKS_STAND_IN, ctxFor, monotonicClient } from './chain'
import { CHAINS, chainById, enabledChains, safeUrl } from './chains'
import { putSetting, setting } from './db'
import type { Read } from './held-tokens'
import { isSoloSafe } from './solo'

/** The play page's stand-in for a build of mainnets, kept where ctxFor reads it (lib/chain.ts). */
export { NETWORKS_STAND_IN }

/** The networks the build uses, in its order (lib/chains.ts), or the play page's stand-in; in the
 * flat wallet, its one network (flatNetwork). */
export const buildNetworks = (): number[] => (NETWORKS_STAND_IN.length ? NETWORKS_STAND_IN.map((n) => n.chain) : enabledChains().map((c) => c.id))

/** The flat wallet's one network for the screens (screens/wallet-shell.tsx): the build's networks
 * are `chain` alone (johba: a wallet's keys stay on its network), read through the wallet's own
 * RPC (`rpcUrl`: lib/flat-networks.ts, flatRpcUrl) in place of Settings' or the chain's default,
 * once its chain id is checked, as ctxFor checks it. Given through the play page's stand-in
 * (NETWORKS_STAND_IN), shown as itself. Returns the way to undo it. */
export function flatNetwork(chain: number, rpcUrl: string): () => void {
  let ctx: Promise<Ctx> | undefined
  const read = async (): Promise<Ctx> => {
    const client = monotonicClient(rpcUrl)
    const got = await client.getChainId()
    if (got !== chain) throw new Error(`The RPC at ${safeUrl(rpcUrl)} is chain ${got}, not ${chainById(chain).name}.`)
    return { chain: chainById(chain), rpcUrl, client }
  }
  const entry = {
    chain,
    as: chain,
    // a failed check is tried again on the next read
    ctx: () => (ctx ??= read().catch((e) => ((ctx = undefined), Promise.reject(e)))),
  }
  NETWORKS_STAND_IN.splice(0, NETWORKS_STAND_IN.length, entry)
  return () => {
    const at = NETWORKS_STAND_IN.indexOf(entry)
    if (at >= 0) NETWORKS_STAND_IN.splice(at, 1)
  }
}

/** The network `chain` shows as: itself, or the one the play page's stand-in shows it as. */
export const shownAs = (chain: number): number => NETWORKS_STAND_IN.find((n) => n.chain === chain)?.as ?? chain

/** A network's name as the screens show it (shownAs). */
export const shownName = (chain: number): string => CHAINS.find((c) => c.id === shownAs(chain))?.name ?? `Network ${chain}`

/** Networks' names as one phrase, in their order: "Ethereum", "Ethereum and Arbitrum One",
 * "Ethereum, Arbitrum One and Base"; `last`: the word before the last name, "or" in a
 * sentence that says none of them has something. */
export function namesOf(chains: number[], last: 'and' | 'or' = 'and'): string {
  const names = chains.map(shownName)
  return names.length < 2 ? (names[0] ?? '') : `${names.slice(0, -1).join(', ')} ${last} ${names[names.length - 1]}`
}

/** The stack beside an address, first on top (design/components.css, 27 and 49; the account bar's
 * since 18 Dec, every such stack since Max's Q301): Ethereum, then Base, then Arbitrum One (Max,
 * 18 Dec: "show Ethereum as the top network, then base, then arbitrum"), each test network as the
 * network it tests. */
const BAR_STACK: readonly (readonly number[])[] = [
  [1, 11155111],
  [8453, 84532],
  [42161, 421614],
]

/** `chains` in the account bar's order (BAR_STACK), as each shows (shownAs); any other after them,
 * in the order given. Only the stacks of logos beside an address (ui.tsx, NetworkMarks'
 * `firstOnTop`): the networks named in words keep the build's order. */
export function barOrder(chains: number[]): number[] {
  const rank = (c: number) => {
    const at = BAR_STACK.findIndex((f) => f.includes(shownAs(c)))
    return at < 0 ? BAR_STACK.length : at
  }
  return [...chains].sort((a, b) => rank(a) - rank(b))
}

/** The way to read `chain`: lib/chain.ts's ctxFor, which gives the play page's stand-in's too. */
export function readCtx(db: IDBDatabase, chain: number): Promise<Ctx> {
  return ctxFor(db, chain)
}

/** The networks `account` is on, in the build's order: the member's own wallet (`owner`'s), every
 * network the build uses; a team Safe, those where the member has it in the list (`listed`) and
 * those it was read standing on (`stands`, keptSafeNetworks). */
export function accountNetworks(account: Address, owner: Address | null, listed: number[], stands: number[] = []): number[] {
  if (owner && isSoloSafe(account, owner)) return buildNetworks()
  return buildNetworks().filter((c) => listed.includes(c) || stands.includes(c))
}

/** The networks `account` is on as Receive names them and Send's list reads them, with no read of
 * its own: accountNetworks, a team Safe's from where Home last read it standing (keptSafeNetworks),
 * so it is never named on a network it wasn't seen on. `listed`: the networks the member has it in
 * the list, the one at hand first, which stands alone where nothing else does. */
export async function networksOf(db: IDBDatabase, account: Address, owner: Address | null, listed: number[]): Promise<number[]> {
  const solo = !!owner && isSoloSafe(account, owner)
  const stands = solo ? [] : (await keptSafeNetworks(db, account)).map((s) => s.chain)
  const on = accountNetworks(account, owner, listed, stands)
  return on.length ? on : listed.slice(0, 1)
}

/** A team Safe on one network: its threshold and its signers, as read there. */
export interface SafeOn {
  chain: number
  threshold: number
  owners: Address[]
}

const SAFE_ABI = parseAbi(['function getThreshold() view returns (uint256)', 'function getOwners() view returns (address[])'])

/** A Safe's view, as a read (lib/held-tokens.ts, Read). */
function safeRead<T>(ctx: Ctx, safe: Address, functionName: 'getThreshold' | 'getOwners'): Read<T> {
  return {
    target: safe,
    callData: encodeFunctionData({ abi: SAFE_ABI, functionName }),
    decode: (data) => decodeFunctionResult({ abi: SAFE_ABI, functionName, data }) as T,
    alone: () => ctx.client.readContract({ address: safe, abi: SAFE_ABI, functionName }) as Promise<T>,
  }
}

/** The reads that tell whether a Safe stands at `safe` on ctx's network, and with which signers:
 * its getThreshold and getOwners, made with Home's balances there (lib/held-tokens.ts,
 * sortedHoldings' `also`). An address with no code, or a contract that isn't a Safe, answers
 * neither. */
export const safeReads = (ctx: Ctx, safe: Address): Read<unknown>[] => [safeRead<bigint>(ctx, safe, 'getThreshold'), safeRead<readonly Address[]>(ctx, safe, 'getOwners')]

/** What safeReads gave on `chain`: the Safe there, or null where none stands (no threshold, or no
 * signers). */
export function safeOn(chain: number, results: unknown[]): SafeOn | null {
  const [threshold, owners] = results
  if (typeof threshold !== 'bigint' || threshold < 1n || !Array.isArray(owners) || !owners.length) return null
  return { chain, threshold: Number(threshold), owners: owners.map((o: Address) => getAddress(o)) }
}

/** Home's reads on its other networks (#195, #200), each with the Safe read standing there (`on`;
 * null where a network didn't answer), by where Home shows them. `on`: the networks the account is
 * on, listed with its tokens and counted in Home's total: every one for the Winterlock Wallet
 * (`wallet`), which can be created at its address on any network, so what it holds there it can
 * move; for a team Safe, those where a Safe stands at its address. `apart`: a team Safe's others
 * where its address holds something (`holds`), which nothing can move until a Safe is set up
 * there: listed apart, never counted, and no way to act there. */
export function byStanding<T extends { on: SafeOn | null }>(read: (T | null)[], wallet: boolean, holds: (r: T) => boolean): { on: T[]; apart: T[] } {
  const answered = read.flatMap((r) => (r ? [r] : []))
  return { on: answered.filter((r) => wallet || r.on), apart: wallet ? [] : answered.filter((r) => !r.on && holds(r)) }
}

/** Whether a Safe's signers or threshold differ between the networks it is on (`on`): each
 * network's Safe is its own contract, and a change made on one isn't made on the others. */
export function signersDiffer(on: SafeOn[]): boolean {
  const same = (a: SafeOn, b: SafeOn) => a.threshold === b.threshold && a.owners.length === b.owners.length && a.owners.every((o) => b.owners.some((p) => isAddressEqual(o, p)))
  return on.some((s) => !same(s, on[0]))
}

const keyOf = (safe: string) => `safeNetworks:${safe.toLowerCase()}`
const watchers = new Set<() => void>()

/** Calls `f` each time Home keeps new networks for a Safe (keepSafeNetworks), so the switcher shows
 * them at once; returns the way to stop. */
export function watchSafeNetworks(f: () => void): () => void {
  watchers.add(f)
  return () => watchers.delete(f)
}

/** The networks a team Safe was read standing on (keepSafeNetworks), in the build's order; none
 * where nothing is kept or it can't be read. */
export async function keptSafeNetworks(db: IDBDatabase, safe: string): Promise<SafeOn[]> {
  const kept = (await setting<SafeOn[]>(db, keyOf(safe)).catch(() => undefined)) ?? []
  const build = buildNetworks()
  return kept.filter((s) => build.includes(s.chain)).sort((a, b) => build.indexOf(a.chain) - build.indexOf(b.chain))
}

/** Keeps what Home read of a team Safe on the networks `read`: where it stands (`on`), and on none
 * of the others; a network not read this time (its endpoint didn't answer) keeps what was kept.
 * Nothing is written where that is as kept. */
export async function keepSafeNetworks(db: IDBDatabase, safe: string, read: number[], on: SafeOn[]): Promise<void> {
  const before = (await setting<SafeOn[]>(db, keyOf(safe)).catch(() => undefined)) ?? []
  const build = buildNetworks()
  const after = [...before.filter((s) => !read.includes(s.chain)), ...on].sort((a, b) => build.indexOf(a.chain) - build.indexOf(b.chain))
  if (JSON.stringify(before) === JSON.stringify(after)) return
  await putSetting(db, keyOf(safe), after)
  for (const f of watchers) f()
}

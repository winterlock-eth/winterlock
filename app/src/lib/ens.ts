// ENS names for addresses, read over the chain's own RPC (the member's endpoint, chain.ts) and only
// on a chain where ENS is deployed. The read is one eth_call to ENS's Universal Resolver, its
// reverse(address, 60): the address's primary name, which the resolver returns only when the name
// resolves back to the address (it reverts with ReverseAddressMismatch otherwise). An answer that
// needs an offchain lookup (EIP-3668) is not followed: the request is a plain eth_call, never
// viem's call action, so no gateway is asked, and the address shows without a name.
// A name shows only when it is in its normalized form (ENSIP-15, viem/ens's normalize): the resolver
// checks that the name resolves back, not its form, and a label with capitals, spaces or characters
// normalization refuses can be the primary name of any address. Normalization doesn't rule out every
// look-alike: the screens name the source, and a name is chosen by whoever controls the address.
//
// The other way, for Send: a name typed into "To" (ensAddress), looked up on Ethereum's ENS for
// Ethereum, Arbitrum One and OP Mainnet alike, over the member's Ethereum RPC, following the
// gateway of a name kept offchain while that outside service is on (services.ts). See ensAddress.

import { type Address, BaseError, type CcipRequestParameters, ContractFunctionRevertedError, type Hex, HttpRequestError, createPublicClient, custom, decodeErrorResult, decodeFunctionResult, encodeFunctionData, getAddress, isHex, parseAbi, toHex, zeroAddress } from 'viem'
import { NETWORKS_STAND_IN, shownAs } from './account-networks'
import { type Ctx, ctxFor } from './chain'
import { chainEnabled } from './chains'
import { printable } from './dapp'
import { hasCode, isDelegation } from './recipient-wallets'
import { ENS_GATEWAYS_ID, serviceOn } from './services'

/** ENS's Universal Resolver on the chains where ENS is deployed (the same address on mainnet and
 * Sepolia). The names of an L2's addresses aren't read on Ethereum mainnet; a name typed into
 * Send is looked up on Ethereum's for every network (ensAddress). */
export const ENS_RESOLVER: Record<number, Address> = {
  1: '0xeEeEEEeE14D718C2B47D9923Deab1335E144EeEe',
  11155111: '0xeEeEEEeE14D718C2B47D9923Deab1335E144EeEe',
}

const REVERSE = parseAbi(['function reverse(bytes lookupAddress, uint256 coinType) view returns (string primary, address resolver, address reverseResolver)'])

const names = new Map<string, Promise<string | null>>()

/** The address's ENS name on `ctx`'s chain, or null: none, no ENS there, or no answer. One read per
 * address while the app runs. */
export function ensName(ctx: Pick<Ctx, 'client' | 'chain' | 'rpcUrl'>, address: Address): Promise<string | null> {
  const resolver = ENS_RESOLVER[ctx.chain.id]
  if (!resolver) return Promise.resolve(null)
  const key = `${ctx.chain.id} ${ctx.rpcUrl} ${address.toLowerCase()}`
  let p = names.get(key)
  if (!p) {
    p = lookUp(ctx, resolver, getAddress(address)).then((n) => {
      // no answer: asked again next time
      if (n === undefined) names.delete(key)
      return n ?? null
    })
    names.set(key, p)
  }
  return p
}

/** The name, null for none (a revert included), undefined when the RPC didn't answer. */
async function lookUp(ctx: Pick<Ctx, 'client'>, resolver: Address, address: Address): Promise<string | null | undefined> {
  const data = encodeFunctionData({ abi: REVERSE, functionName: 'reverse', args: [address, 60n] })
  let out: Hex
  try {
    out = (await ctx.client.request({ method: 'eth_call', params: [{ to: resolver, data }, 'latest'] } as never)) as Hex
  } catch (e) {
    // a revert is an answer: no name (or one that needs an offchain lookup, not followed)
    return /revert|execution|OffchainLookup|0x556f1830/i.test(String((e as Error)?.message ?? e)) ? null : undefined
  }
  try {
    const [name] = decodeFunctionResult({ abi: REVERSE, functionName: 'reverse', data: out })
    if (!name) return null
    // loaded on first use: its tables stay out of the main bundle
    const { normalize } = await import('viem/ens')
    return normalize(name) === name ? printable(name, 100) : null
  } catch {
    return null
  }
}

/** Forgets the names read (for tests). */
export function forgetNames() {
  names.clear()
}

// --- A name typed into Send ---
//
// The name is normalized first (ENSIP-15) and refused if it won't normalize. It is then looked up
// through the Universal Resolver on Ethereum (ENSIP-10), over the member's Ethereum RPC, whichever
// network the Safe sends on: names live on Ethereum's ENS, including those an L2 keeps, such as
// *.base.eth, which Ethereum's ENS resolves through a gateway. The records asked, in order:
//   1. the network's own address: ENSIP-11's coin type 0x80000000 | chainId on an L2, ENSIP-1's
//      addr(node) (coin type 60) on Ethereum;
//   2. the default EVM address (ENSIP-19, coin type 0x80000000), which ENSIP-19 has a resolver
//      return for any EVM network whose own address isn't set: asked here too, as most resolvers
//      don't do it yet;
//   3. on an L2, the Ethereum address, taken only where it is an ordinary account: no code on
//      Ethereum and none on the L2 (an EIP-7702 delegation is a key's account, on every network).
//      ENSIP-19 tells clients not to use the Ethereum address as a default for other networks: a
//      contract account on Ethereum may not exist at that address on the L2, and what is sent there
//      is lost; a key's account is the same on every network. A contract fails as 'contract'.
// A record that isn't set moves on to the next; any other answer ends the lookup: a failure never
// moves on. The default address, sent to on an L2, is checked for a contract on Ethereum with no
// code on that L2 (noCode, #201), which the screen warns of.
// A name kept offchain (EIP-3668, CCIP-read), such as *.cb.id and *.base.eth, makes the resolver
// name a gateway. The Universal Resolver's batch of lookups is made here (viem's local batch
// gateway), not at a gateway of ENS's, so only the name's own gateway is asked: by GET or POST, it
// gets the resolver's call, which holds the name and the coin type asked, from this browser's IP
// address; its answer goes back through the RPC to the resolver, which checks it. The outside
// service ENS_GATEWAYS_ID (services.ts) switches this off: such a name then fails as 'offchain' and
// no gateway is asked.
// A second-level .eth name (label.eth) is refused once its registration has expired (#260): its
// records keep answering until someone registers it again. Its expiry is read from the .eth
// registrar alongside the first record (lapsed).

/** The networks Send takes a typed name on: each main network, none of the test networks. A
 * network's own address is asked by its chain ID (coinTypeOf), so a new main network is one entry
 * here. */
export const NAME_CHAINS: readonly number[] = [1, 42161, 10]

/** Whether Send takes an ENS name on `chainId`: one of NAME_CHAINS, with Ethereum in the build too,
 * as Ethereum's RPC answers every lookup; on the play page's stand-in of a build of mainnets
 * (lib/chain.ts, NETWORKS_STAND_IN), a network it shows as one of NAME_CHAINS. */
export const namesOn = (chainId: number): boolean => (NETWORKS_STAND_IN.length ? NAME_CHAINS.includes(shownAs(chainId)) : NAME_CHAINS.includes(chainId) && chainEnabled(chainId) && chainEnabled(1))

/** The network a name is looked up for, sending on `chainId`: that network, or the one the play
 * page's stand-in shows it as. */
export const nameChainOf = (chainId: number): number => shownAs(chainId)

/** Where the address came from: the name's record for the network sent on, its default EVM
 * address, or (on an L2) its Ethereum address, an ordinary account's. */
export type NameSource = 'network' | 'default' | 'ethereum'

/** Why a typed name gives no address: it isn't a name (ENSIP-15 refuses it); no such name; no
 * address for the network; only an Ethereum address, which is a contract (`chain`: on Ethereum, 1,
 * or on the network sent on); kept offchain while gateways are off; its gateway didn't answer (or
 * answered what its resolver refused); a second-level .eth name whose registration has expired; an
 * RPC didn't answer (`chain`: Ethereum's for the lookup or the expiry, the network's for its code). */
export type NameFailure = 'invalid' | 'no-name' | 'no-address' | 'contract' | 'offchain' | 'gateway' | 'expired' | 'no-answer'

export type TypedName =
  | {
      ok: true
      /** the name in its normalized form, which the screen shows */
      name: string
      address: Address
      from: NameSource
      /** the default address holds a contract on Ethereum but has no code on the network sent on
       * (#201); false for any other address, or on Ethereum */
      noCode: boolean
      /** the host of the gateway that gave the address, for a name kept offchain */
      via?: string
    }
  | { ok: false; name: string | null; why: NameFailure; chain?: number }

/** What a lookup follows: the gateways of names kept offchain. */
export interface NameWays {
  gateways: boolean
}

/** ENSIP-19's default EVM coin type. */
export const DEFAULT_COIN = 0x80000000n

/** The coin type of the network's own address: 60 for Ethereum (ENSIP-1's addr(node)), ENSIP-11's
 * 0x80000000 | chainId for another EVM network. */
export const coinTypeOf = (chainId: number): bigint => (chainId === 1 ? 60n : DEFAULT_COIN | BigInt(chainId))

const ADDR = parseAbi(['function addr(bytes32 node) view returns (address)', 'function addr(bytes32 node, uint256 coinType) view returns (bytes)'])

/** The Universal Resolver's resolveWithGateways and the errors it reverts with. */
const RESOLVE = parseAbi([
  'function resolveWithGateways(bytes name, bytes data, string[] gateways) view returns (bytes, address)',
  'error ResolverNotFound(bytes name)',
  'error ResolverNotContract(bytes name, address resolver)',
  'error UnsupportedResolverProfile(bytes4 selector)',
  'error ResolverError(bytes errorData)',
  'error HttpError(uint16 status, string message)',
  'error InvalidBatchGatewayResponse()',
  'error DNSEncodingFailed(string ens)',
  'error DNSDecodingFailed(bytes dns)',
  'error OffchainLookup(address sender, string[] urls, bytes callData, bytes4 callbackFunction, bytes extraData)',
])

const HTTP_ERROR = parseAbi(['error HttpError(uint16 status, string message)'])

/** The .eth registrar on Ethereum (ENS's BaseRegistrarImplementation, the owner of the eth node in
 * ENS's registry), whose nameExpires(uint256(labelhash)) is a second-level .eth name's expiry. */
export const ETH_REGISTRAR: Address = '0x57f1887a8BF19b14fC0dF6Fd9B2acc9Af147eA85'

const EXPIRES = parseAbi(['function nameExpires(uint256 id) view returns (uint256)'])

/** viem's local batch gateway: the Universal Resolver's batch of offchain lookups is made in this
 * browser, each lookup at the gateway its resolver names. */
const LOCAL_BATCH = 'x-batch-gateway:true'

const GATEWAY_MS = 10_000

type NameCtx = Pick<Ctx, 'client' | 'rpcUrl'>
type Failed = { why: NameFailure; chain?: number }
/** One record's gateway, if it took one: whether one was asked, and the host that answered. */
type Gateway = { asked: boolean; host?: string }

const lookups = new Map<string, Promise<TypedName>>()

/** The address a name typed into Send gives for sending on `chainId` (namesOn), looked up over
 * the member's Ethereum RPC, through a gateway while that outside service is on. One lookup per
 * name and network while the app runs; a failure is looked up again next time. */
export async function ensAddress(db: IDBDatabase, typed: string, chainId: number): Promise<TypedName> {
  if (!namesOn(chainId)) throw new Error(`Send takes no ENS name on chain ${chainId} in this build.`)
  const ways = { gateways: await serviceOn(db, ENS_GATEWAYS_ID) }
  // the play page's stand-in reads Ethereum on the network it shows as Ethereum, or else on the
  // network sent on: its chain keeps ENS's resolver
  const eth = NETWORKS_STAND_IN.length ? (NETWORKS_STAND_IN.find((n) => n.as === 1)?.chain ?? chainId) : 1
  return addressOfName({ eth: () => ctxFor(db, eth), on: () => ctxFor(db, chainId) }, typed, nameChainOf(chainId), ways)
}

/** ensAddress, given Ethereum's client and the network's. */
export async function addressOfName(
  ctxs: { eth: () => Promise<NameCtx>; on: () => Promise<Pick<Ctx, 'client'>> },
  typed: string,
  chainId: number,
  ways: NameWays = { gateways: true },
): Promise<TypedName> {
  const name = await normalized(typed)
  if (!name) return { ok: false, name: null, why: 'invalid' }
  let eth: NameCtx
  try {
    eth = await ctxs.eth()
  } catch {
    return { ok: false, name, why: 'no-answer', chain: 1 }
  }
  const key = `${chainId} ${eth.rpcUrl} ${ways.gateways} ${name}`
  let p = lookups.get(key)
  if (!p) {
    p = lookUpName(eth, ctxs.on, name, chainId, ways)
    lookups.set(key, p)
    const drop = () => lookups.get(key) === p && lookups.delete(key)
    p.then((r) => r.ok || drop(), drop)
  }
  return p
}

/** The name in its normalized form (ENSIP-15), or null where it won't normalize. */
async function normalized(typed: string): Promise<string | null> {
  const t = typed.trim()
  if (!t) return null
  // loaded on first use: its tables stay out of the main bundle
  const { normalize } = await import('viem/ens')
  try {
    return normalize(t)
  } catch {
    return null
  }
}

/** Code that makes an address a contract: any but an EIP-7702 delegation's, a key's account. */
const isContract = (code: Hex | undefined) => hasCode(code) && !isDelegation(code)

async function lookUpName(eth: NameCtx, on: () => Promise<Pick<Ctx, 'client'>>, name: string, chainId: number, ways: NameWays): Promise<TypedName> {
  const { labelhash, namehash, packetToBytes } = await import('viem/ens')
  // read alongside the first record, so the two share the client's read of the head
  const lapse = lapsed(eth.client, name, labelhash)
  const gateway: Gateway = { asked: false }
  // the member's Ethereum client, which follows a gateway only where `ways` says so
  const client = createPublicClient({
    transport: custom({ request: (r: { method: string; params?: unknown }) => eth.client.request(r as never) }, { retryCount: 0 }),
    ccipRead: ways.gateways ? { request: (p: CcipRequestParameters) => gatewayRequest(p, gateway) } : false,
  })
  const dns = toHex(packetToBytes(name))
  const node = namehash(name)
  const steps: [bigint, NameSource][] = [
    [coinTypeOf(chainId), 'network'],
    [DEFAULT_COIN, 'default'],
  ]
  if (chainId !== 1) steps.push([60n, 'ethereum'])
  /** The code at `address` on Ethereum, or on the network sent on; undefined where its RPC didn't answer. */
  const codeOn = async (chain: number, address: Address): Promise<Hex | undefined | Failed> => {
    try {
      return chain === 1 ? await eth.client.getCode({ address }) : await (await on()).client.getCode({ address })
    } catch {
      return { why: 'no-answer', chain }
    }
  }
  for (const [coin, from] of steps) {
    gateway.asked = false
    gateway.host = undefined
    const got = await addrRecord(client, dns, node, coin, gateway)
    // no such name says all there is; else an expired name, or one whose expiry wasn't read, ends here
    if (got === null || typeof got !== 'object' || got.why !== 'no-name') {
      const late = await lapse
      if (late) return { ok: false, name, ...late }
    }
    if (got === null) continue
    if (typeof got === 'object') return { ok: false, name, ...got }
    const found = { ok: true as const, name, address: got, from, noCode: false, ...(gateway.host ? { via: gateway.host } : {}) }
    if (from === 'network' || chainId === 1) return found
    const l1 = await codeOn(1, got)
    if (typeof l1 === 'object') return { ok: false, name, ...l1 }
    if (from === 'ethereum' && isContract(l1)) return { ok: false, name, why: 'contract', chain: 1 }
    // the default address: a contract on Ethereum that isn't on this network? (#201)
    if (from === 'default' && !isContract(l1)) return found
    const here = await codeOn(chainId, got)
    if (typeof here === 'object') return { ok: false, name, ...here }
    if (from === 'ethereum') return isContract(here) ? { ok: false, name, why: 'contract', chain: chainId } : found
    return { ...found, noCode: !hasCode(here) }
  }
  return { ok: false, name, why: 'no-address' }
}

/**
 * For a second-level .eth name (label.eth), whether its registration has expired (#260): 'expired'
 * once the registrar's nameExpires has passed, by this device's clock; 'no-answer' where it wasn't
 * read, never a pass; null for a name still registered, and for any other name: a subname, or a
 * name under another TLD, isn't checked. A name in its 90 days' grace period counts as expired: its
 * records still answer, but its owner hasn't renewed it. An expiry of 0, a label the registrar never
 * registered, has passed too; such a name has no resolver, and its lookup says "no such name" first.
 */
async function lapsed(client: Pick<Ctx['client'], 'readContract'>, name: string, labelhash: (label: string) => Hex): Promise<Failed | null> {
  const labels = name.split('.')
  if (labels.length !== 2 || labels[1] !== 'eth') return null
  try {
    const expires = await client.readContract({ address: ETH_REGISTRAR, abi: EXPIRES, functionName: 'nameExpires', args: [BigInt(labelhash(labels[0]))] })
    return expires * 1000n <= BigInt(Date.now()) ? { why: 'expired' } : null
  } catch {
    return { why: 'no-answer', chain: 1 }
  }
}

/** The name's address for `coin`: null where it isn't set (or its resolver keeps no such record). */
async function addrRecord(client: Pick<Ctx['client'], 'readContract'>, dns: Hex, node: Hex, coin: bigint, gateway: Gateway): Promise<Address | null | Failed> {
  const data = coin === 60n ? encodeFunctionData({ abi: ADDR, functionName: 'addr', args: [node] }) : encodeFunctionData({ abi: ADDR, functionName: 'addr', args: [node, coin] })
  let out: Hex
  try {
    ;[out] = await client.readContract({ address: ENS_RESOLVER[1], abi: RESOLVE, functionName: 'resolveWithGateways', args: [dns, data, [LOCAL_BATCH]] })
  } catch (e) {
    return refusal(e, gateway.asked)
  }
  if (out === '0x') return null
  let bytes: Hex
  try {
    bytes = coin === 60n ? decodeFunctionResult({ abi: ADDR, functionName: 'addr', args: [node], data: out }) : decodeFunctionResult({ abi: ADDR, functionName: 'addr', args: [node, coin], data: out })
  } catch {
    return { why: 'no-address' }
  }
  if (bytes === '0x') return null
  // not an EVM address: a record set wrong is no address, never a reason to ask the next one
  if (bytes.length !== 42) return { why: 'no-address' }
  const address = getAddress(bytes)
  return address === zeroAddress ? null : address
}

/** What the Universal Resolver's revert, or the RPC's failure, means for a lookup: null for a
 * record that isn't there. */
function refusal(e: unknown, viaGateway: boolean): Failed | null {
  const reverted = e instanceof BaseError ? e.walk((x) => x instanceof ContractFunctionRevertedError) : null
  if (!(reverted instanceof ContractFunctionRevertedError)) return { why: 'no-answer', chain: 1 }
  const err = reverted.data
  switch (err?.errorName) {
    case 'ResolverNotFound':
    case 'ResolverNotContract':
      return { why: 'no-name' }
    case 'UnsupportedResolverProfile':
      return null
    case 'OffchainLookup':
      return { why: 'offchain' }
    case 'DNSEncodingFailed':
      return { why: 'invalid' }
    case 'HttpError':
      return keepsNone(Number(err.args?.[0])) ? null : { why: 'gateway' }
    case 'ResolverError': {
      const status = httpStatus(err.args?.[0] as Hex)
      if (status !== null) return keepsNone(status) ? null : { why: 'gateway' }
      return { why: viaGateway ? 'gateway' : 'no-address' }
    }
    default:
      return { why: viaGateway ? 'gateway' : 'no-address' }
  }
}

/** A gateway's HTTP status in a resolver's error, if it is one. */
function httpStatus(data: Hex): number | null {
  try {
    const d = decodeErrorResult({ abi: HTTP_ERROR, data })
    return Number(d.args[0])
  } catch {
    return null
  }
}

/** A gateway's 4xx says it keeps no such record (cb.id's answers 400 for a coin type it doesn't
 * keep); 408 and 429 ask to come back later, which is no answer. */
const keepsNone = (status: number) => status >= 400 && status < 500 && status !== 408 && status !== 429

/** An offchain lookup's request to the gateways a name's resolver names (EIP-3668), in turn until
 * one answers: https only, without cookies, referrer or redirects, 10 seconds each. Notes in
 * `gateway` that one was asked, and the host that answered. */
async function gatewayRequest({ data, sender, urls }: CcipRequestParameters, gateway: Gateway): Promise<Hex> {
  gateway.asked = true
  let error = new HttpRequestError({ url: 'https://', details: 'The resolver names no https gateway.' })
  for (const template of urls) {
    const url = template.replace('{sender}', sender.toLowerCase()).replace('{data}', data)
    if (!url.startsWith('https://')) continue
    const post = !template.includes('{data}')
    try {
      const r = await fetch(url, {
        method: post ? 'POST' : 'GET',
        ...(post ? { body: JSON.stringify({ data, sender }), headers: { 'Content-Type': 'application/json' } } : {}),
        credentials: 'omit',
        referrerPolicy: 'no-referrer',
        redirect: 'error',
        cache: 'no-store',
        signal: AbortSignal.timeout(GATEWAY_MS),
      })
      if (!r.ok) {
        error = new HttpRequestError({ url, status: r.status })
        continue
      }
      const body: unknown = r.headers.get('Content-Type')?.startsWith('application/json') ? (await r.json())?.data : await r.text()
      if (isHex(body)) {
        gateway.host = new URL(url).host
        return body
      }
      error = new HttpRequestError({ url, details: 'The gateway answered no hex.' })
    } catch (e) {
      error = new HttpRequestError({ url, details: String((e as Error)?.message ?? e) })
    }
  }
  throw error
}

/** Forgets the typed names looked up (for tests). */
export function forgetTypedNames() {
  lookups.clear()
}

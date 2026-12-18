// ENS on Ethereum, for the tests and the play page: the Universal Resolver's forward lookups
// (resolveWithGateways, what lib/ens.ts's ensAddress asks), answered from a table of names, each
// onchain or kept offchain (EIP-3668) behind a gateway the stand-in answers too. A name kept
// offchain reverts with OffchainLookup and the batch of one lookup that viem makes in the browser
// (its local batch gateway); the gateway gets the resolver's resolve(name, data); the answer comes
// back through the RPC to the resolver's callback, which returns it (a real resolver checks the
// gateway's signature first) or, where the gateway failed, reverts with ResolverError. And the .eth
// registrar's nameExpires (lib/ens.ts, ETH_REGISTRAR), for the table's second-level .eth names.

import { type Address, type Hex, decodeAbiParameters, decodeFunctionData, decodeFunctionResult, encodeAbiParameters, encodeErrorResult, encodeFunctionData, encodeFunctionResult, getAddress, keccak256, parseAbi, slice, toBytes, toFunctionSelector, toHex } from 'viem'
import { labelhash, packetToBytes } from 'viem/ens'
import { ENS_RESOLVER } from '../src/lib/ens'
import { type Endpoint, RpcError, json, revert } from './chain-stand-in'

/** A name in the stand-in. */
export interface EnsEntry {
  /** its addresses by coin type, in decimal: '60' (Ethereum's), '2147483648' (the default), ... */
  records?: Record<string, Hex>
  /** kept offchain: the gateways its resolver names (ENS_GATEWAY where none is given) */
  offchain?: boolean
  urls?: string[]
  /** the gateway's HTTP status for a coin type, in place of its answer; 'down' doesn't answer */
  gateway?: Record<string, number | 'down'>
  /** its resolver keeps no addresses at all */
  unsupported?: boolean
  /** the lookup never answers */
  slow?: boolean
  /** Ethereum's RPC fails the lookup, as a node over its limit does */
  rpcFails?: boolean
  /** a second-level .eth name's expiry in seconds (the registrar's nameExpires): NOT_EXPIRING where
   * none is given; a label not in the table has 0, never registered */
  expires?: number
  /** Ethereum's RPC fails the registrar's read */
  expiryFails?: boolean
}

/** The expiry of the table's .eth names where none is given: 1 January 2100. */
export const NOT_EXPIRING = 4_102_444_800

/** The gateway of the stand-in's names kept offchain, where an entry names none. */
export const ENS_GATEWAY = 'https://gateway.example/{sender}/{data}.json'

/** The resolvers the Universal Resolver finds: one onchain, one that sends to a gateway. */
export const ONCHAIN_RESOLVER: Address = getAddress(`0x${keccak256(toBytes('ens stand-in: onchain resolver')).slice(26)}`)
export const OFFCHAIN_RESOLVER: Address = getAddress(`0x${keccak256(toBytes('ens stand-in: offchain resolver')).slice(26)}`)

export const ADDR_ABI = parseAbi(['function addr(bytes32 node) view returns (address)', 'function addr(bytes32 node, uint256 coinType) view returns (bytes)'])
const UR_ABI = parseAbi([
  'function resolveWithGateways(bytes name, bytes data, string[] gateways) view returns (bytes, address)',
  'error ResolverNotFound(bytes name)',
  'error UnsupportedResolverProfile(bytes4 selector)',
  'error ResolverError(bytes errorData)',
  'error OffchainLookup(address sender, string[] urls, bytes callData, bytes4 callbackFunction, bytes extraData)',
])
const BATCH = parseAbi(['function query((address sender, string[] urls, bytes data)[] queries) view returns (bool[] failures, bytes[] responses)'])
export const EXTENDED_ABI = parseAbi(['function resolve(bytes name, bytes data) view returns (bytes)'])
const CALLBACK = toFunctionSelector('function resolveCallback(bytes response, bytes extraData)')
const REGISTRAR_ABI = parseAbi(['function nameExpires(uint256 id) view returns (uint256)'])

/** The coin type an addr() call asks, in decimal: '60' for addr(node). */
export const coinOf = (data: Hex): string => {
  const { args } = decodeFunctionData({ abi: ADDR_ABI, data })
  return String(args.length === 1 ? 60n : args[1])
}

/** A resolver's answer to addr(): the record, or none (the zero address for 60, empty bytes else). */
export function addrAnswer(e: EnsEntry, data: Hex): Hex {
  const coin = coinOf(data)
  const rec = e.records?.[coin]
  if (coin === '60') return encodeAbiParameters([{ type: 'address' }], [rec ?? '0x0000000000000000000000000000000000000000'])
  return encodeAbiParameters([{ type: 'bytes' }], [rec ?? '0x'])
}

const escape = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, '\\$&')

/**
 * The stand-in over `names`: `call`, the Universal Resolver's answer to an eth_call's data (a
 * revert throws, as the chain stand-in's contracts do); `registrar`, the .eth registrar's;
 * `gateway`, the Endpoint of its names' gateways. `asked` lists each record asked, as "name coin";
 * `expiries` each expiry read, by its name; `fetched` each gateway request.
 */
export function ensStandIn(names: Record<string, EnsEntry>) {
  const byDns = new Map(Object.entries(names).map(([n, e]) => [toHex(packetToBytes(n)), { name: n, ...e }]))
  const asked: string[] = []
  const expiries: string[] = []
  const byLabel = new Map(Object.entries(names).flatMap(([n, e]) => (/^[^.]+\.eth$/.test(n) ? [[BigInt(labelhash(n.slice(0, -4))), { name: n, ...e }] as const] : [])))
  const fetched: { url: string; init?: RequestInit }[] = []
  const urlsOf = (e: EnsEntry) => e.urls ?? [ENS_GATEWAY]
  const templates = [...new Set([...byDns.values()].filter((e) => e.offchain).flatMap(urlsOf))]
  /** The pattern of a GET gateway's URLs, its {data} caught; a POST gateway's is its URL. */
  const pattern = (t: string) => new RegExp(`^${escape(t).replace(escape('{sender}'), '0x[0-9a-f]{40}').replace(escape('{data}'), '(0x[0-9a-f]*)')}$`)
  /** The resolver's call a gateway got, from its URL or its body. */
  const callIn = (url: string, init?: RequestInit): Hex => {
    const t = templates.find((x) => pattern(x).test(url))!
    return t.includes('{data}') ? (pattern(t).exec(url)![1] as Hex) : JSON.parse(String(init?.body)).data
  }

  async function call(data: Hex): Promise<Hex> {
    if (data.startsWith(CALLBACK)) {
      // the gateway's answer, back through the RPC: the resolver returns it, or its failure
      const [response] = decodeAbiParameters([{ type: 'bytes' }, { type: 'bytes' }], slice(data, 4))
      const [failures, responses] = decodeFunctionResult({ abi: BATCH, functionName: 'query', data: response })
      if (failures[0]) throw revert(encodeErrorResult({ abi: UR_ABI, errorName: 'ResolverError', args: [responses[0]] }))
      return encodeAbiParameters([{ type: 'bytes' }, { type: 'address' }], [responses[0], OFFCHAIN_RESOLVER])
    }
    const { args } = decodeFunctionData({ abi: UR_ABI, data })
    const [dns, inner, gateways] = args as [Hex, Hex, string[]]
    const e = byDns.get(dns)
    asked.push(`${e?.name ?? '?'} ${coinOf(inner)}`)
    if (!e) throw revert(encodeErrorResult({ abi: UR_ABI, errorName: 'ResolverNotFound', args: [dns] }))
    if (e.slow) return new Promise<Hex>(() => {})
    if (e.rpcFails) throw new RpcError(-32005, 'limit exceeded')
    if (e.unsupported) throw revert(encodeErrorResult({ abi: UR_ABI, errorName: 'UnsupportedResolverProfile', args: [slice(inner, 0, 4)] }))
    if (e.offchain) {
      const resolve = encodeFunctionData({ abi: EXTENDED_ABI, functionName: 'resolve', args: [dns, inner] })
      const batch = encodeFunctionData({ abi: BATCH, functionName: 'query', args: [[{ sender: OFFCHAIN_RESOLVER, urls: urlsOf(e), data: resolve }]] })
      throw revert(encodeErrorResult({ abi: UR_ABI, errorName: 'OffchainLookup', args: [ENS_RESOLVER[1], gateways, batch, CALLBACK, '0x'] }))
    }
    return encodeAbiParameters([{ type: 'bytes' }, { type: 'address' }], [addrAnswer(e, inner), ONCHAIN_RESOLVER])
  }

  async function registrar(data: Hex): Promise<Hex> {
    const { args } = decodeFunctionData({ abi: REGISTRAR_ABI, data })
    const e = byLabel.get(args[0])
    expiries.push(e?.name ?? '?')
    if (e?.expiryFails) throw new RpcError(-32005, 'limit exceeded')
    const expires = e ? (e.expires ?? NOT_EXPIRING) : 0
    return encodeFunctionResult({ abi: REGISTRAR_ABI, functionName: 'nameExpires', result: BigInt(expires) })
  }

  const gateway: Endpoint = {
    handles: (url) => templates.some((t) => pattern(t).test(url)),
    handle: async (url, init) => {
      fetched.push({ url, init })
      const { args } = decodeFunctionData({ abi: EXTENDED_ABI, data: callIn(url, init) })
      const e = byDns.get(args[0])!
      const status = e.gateway?.[coinOf(args[1])]
      if (status === 'down') throw new TypeError('Failed to fetch')
      if (status) return json({ error: { message: 'no such record' } }, status)
      return json({ data: addrAnswer(e, args[1]) })
    },
  }
  return { call, registrar, gateway, asked, expiries, fetched }
}

// A name typed into Send (lib/ens.ts, addressOfName): normalized first and refused where it won't
// normalize; looked up on Ethereum's ENS through the Universal Resolver for every network; the
// network's own address first (coin type 60 on Ethereum, 0x80000000 | chainId on an L2), then the
// default EVM address, and the Ethereum address on an L2 only where switched on; the flag for a
// contract on Ethereum with no code on the network; each failure; a name kept offchain, at its
// gateway or refused while gateways are off; and one lookup per name and network.
// The RPC is a stand-in for ENS: the Universal Resolver answering from a table of names, an
// offchain name's lookup going through viem's local batch gateway to a stubbed fetch.

import { type Address, type Hex, createPublicClient, custom, decodeAbiParameters, decodeFunctionData, decodeFunctionResult, encodeAbiParameters, encodeErrorResult, encodeFunctionData, getAddress, keccak256, parseAbi, slice, toBytes, toFunctionSelector, toHex } from 'viem'
import { packetToBytes } from 'viem/ens'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import type { Ctx } from '../src/lib/chain'
import { CHAINS } from '../src/lib/chains'
import { DEFAULT_COIN, ENS_RESOLVER, NAME_CHAINS, NAME_WAYS, type NameWays, addressOfName, coinTypeOf, ensAddress, forgetTypedNames, namesOn } from '../src/lib/ens'
import { ENS_GATEWAYS } from '../src/lib/services'
import { freshDb } from './helpers'

const UR = ENS_RESOLVER[1]
const addr = (s: string): Address => getAddress(`0x${keccak256(toBytes(`ens test: ${s}`)).slice(26)}`)
const RESOLVER = addr('onchain resolver')
const OFFCHAIN = addr('offchain resolver')
const GATEWAY = 'https://gateway.example/{sender}/{data}.json'
const [ALICE, BOB, CAROL, SAFE] = [addr('alice'), addr('bob'), addr('carol'), addr('a Safe on Ethereum')]
const ARB = 42161
const OP = 10
const ARB_COIN = String(0x80000000 + ARB)
const OP_COIN = String(0x80000000 + OP)
const DEFAULT = String(DEFAULT_COIN)

const ADDR = parseAbi(['function addr(bytes32 node) view returns (address)', 'function addr(bytes32 node, uint256 coinType) view returns (bytes)'])
const UR_ABI = parseAbi([
  'function resolveWithGateways(bytes name, bytes data, string[] gateways) view returns (bytes, address)',
  'error ResolverNotFound(bytes name)',
  'error UnsupportedResolverProfile(bytes4 selector)',
  'error ResolverError(bytes errorData)',
  'error OffchainLookup(address sender, string[] urls, bytes callData, bytes4 callbackFunction, bytes extraData)',
])
const BATCH = parseAbi(['function query((address sender, string[] urls, bytes data)[] queries) view returns (bool[] failures, bytes[] responses)'])
const EXTENDED = parseAbi(['function resolve(bytes name, bytes data) view returns (bytes)'])
const CALLBACK = toFunctionSelector('function resolveCallback(bytes response, bytes extraData)')

/** A name in the stand-in: its records by coin type, onchain or behind a gateway. */
interface Entry {
  records?: Record<string, Hex>
  offchain?: boolean
  /** the gateways its resolver names (GATEWAY by default) */
  urls?: string[]
  /** the gateway's HTTP status for a coin type, in place of an answer; 'down' throws */
  gateway?: Record<string, number | 'down'>
  /** the resolver keeps no addresses at all */
  unsupported?: boolean
}

const reverted = (data: Hex) => Object.assign(new Error('execution reverted'), { code: 3, data })
const coinOf = (data: Hex): string => {
  const { args } = decodeFunctionData({ abi: ADDR, data })
  return String(args.length === 1 ? 60n : args[1])
}
/** The resolver's answer to addr(): the record, or none (the zero address for 60, empty bytes else). */
function answer(e: Entry, data: Hex): Hex {
  const coin = coinOf(data)
  const rec = e.records?.[coin]
  if (coin === '60') return encodeAbiParameters([{ type: 'address' }], [rec ?? '0x0000000000000000000000000000000000000000'])
  return encodeAbiParameters([{ type: 'bytes' }], [rec ?? '0x'])
}

/**
 * ENS on Ethereum: the Universal Resolver over `names`, the code at each address on Ethereum and on
 * the networks in `code`, and the gateway, a stubbed fetch. `asked` lists each record asked, as
 * "name coin"; `fetched` each gateway request.
 */
function fakeEns(names: Record<string, Entry>, code: Record<number, Record<Address, Hex>> = {}) {
  const byDns = new Map(Object.entries(names).map(([n, e]) => [toHex(packetToBytes(n)), { name: n, ...e }]))
  const asked: string[] = []
  const codeAsked: string[] = []
  const fetched: { url: string; init: RequestInit }[] = []
  const state = { down: false, codeDown: new Set<number>() }
  const rpc = (chain: number) => async ({ method, params }: { method: string; params?: any }) => {
    if (method === 'eth_chainId') return toHex(chain)
    if (method === 'eth_getCode') {
      if (state.codeDown.has(chain)) throw new Error('fetch failed')
      codeAsked.push(`${chain} ${getAddress(params[0])}`)
      return code[chain]?.[getAddress(params[0])] ?? '0x'
    }
    expect(chain).toBe(1)
    expect(method).toBe('eth_call')
    if (state.down) throw new Error('fetch failed')
    const { to, data } = params[0] as { to: Address; data: Hex }
    expect(getAddress(to)).toBe(UR)
    if (data.startsWith(CALLBACK)) {
      // the gateway's answer, back through the RPC: the resolver returns it, or its failure
      const [response] = decodeAbiParameters([{ type: 'bytes' }, { type: 'bytes' }], slice(data, 4))
      const [failures, responses] = decodeFunctionResult({ abi: BATCH, functionName: 'query', data: response })
      if (failures[0]) throw reverted(encodeErrorResult({ abi: UR_ABI, errorName: 'ResolverError', args: [responses[0]] }))
      return encodeAbiParameters([{ type: 'bytes' }, { type: 'address' }], [responses[0], OFFCHAIN])
    }
    const { functionName, args } = decodeFunctionData({ abi: UR_ABI, data })
    expect(functionName).toBe('resolveWithGateways')
    const [dns, inner, gateways] = args as [Hex, Hex, string[]]
    // the batch is made in this browser, never at a gateway of ENS's
    expect(gateways).toEqual(['x-batch-gateway:true'])
    const e = byDns.get(dns)
    asked.push(`${e?.name ?? '?'} ${coinOf(inner)}`)
    if (!e) throw reverted(encodeErrorResult({ abi: UR_ABI, errorName: 'ResolverNotFound', args: [dns] }))
    if (e.unsupported) throw reverted(encodeErrorResult({ abi: UR_ABI, errorName: 'UnsupportedResolverProfile', args: [slice(inner, 0, 4)] }))
    if (e.offchain) {
      const call = encodeFunctionData({ abi: EXTENDED, functionName: 'resolve', args: [dns, inner] })
      const batch = encodeFunctionData({ abi: BATCH, functionName: 'query', args: [[{ sender: OFFCHAIN, urls: e.urls ?? [GATEWAY], data: call }]] })
      throw reverted(encodeErrorResult({ abi: UR_ABI, errorName: 'OffchainLookup', args: [UR, gateways, batch, CALLBACK, '0x'] }))
    }
    return encodeAbiParameters([{ type: 'bytes' }, { type: 'address' }], [answer(e, inner), RESOLVER])
  }
  vi.stubGlobal('fetch', async (url: string, init: RequestInit) => {
    fetched.push({ url, init })
    const m = /^https:\/\/gateway\.example\/(0x[0-9a-f]{40})\/(0x[0-9a-f]+)\.json$/.exec(url)
    if (!m) throw new Error(`no gateway at ${url}`)
    expect(getAddress(m[1])).toBe(OFFCHAIN)
    const { args } = decodeFunctionData({ abi: EXTENDED, data: m[2] as Hex })
    const e = byDns.get(args[0])!
    const status = e.gateway?.[coinOf(args[1])]
    if (status === 'down') throw new TypeError('Failed to fetch')
    if (status) return new Response(JSON.stringify({ error: 'no' }), { status, headers: { 'Content-Type': 'application/json' } })
    return new Response(JSON.stringify({ data: answer(e, args[1]) }), { headers: { 'Content-Type': 'application/json' } })
  })
  const client = (chain: number) => createPublicClient({ transport: custom({ request: rpc(chain) }, { retryCount: 0 }) }) as Ctx['client']
  const ctxs = { eth: async () => ({ rpcUrl: 'https://eth.example', client: client(1) }), on: async () => ({ client: client(ARB) }) }
  const look = (typed: string, chain = ARB, ways: NameWays = { gateways: true, ethereumOnL2: false }) =>
    addressOfName({ ...ctxs, on: async () => ({ client: client(chain) }) }, typed, chain, ways)
  return { asked, codeAsked, fetched, state, ctxs, look }
}

beforeEach(() => forgetTypedNames())
afterEach(() => vi.unstubAllGlobals())

describe('a name typed into Send', () => {
  it('sends on the main networks only, Ethereum, Arbitrum One and OP Mainnet; the switches as decided: gateways followed, no Ethereum address on an L2', async () => {
    expect(NAME_CHAINS).toEqual([1, ARB, OP])
    // every main network: what Settings and the privacy page say (“on a main network”)
    expect([...NAME_CHAINS].sort()).toEqual(CHAINS.filter((c) => c.mainnet).map((c) => c.id).sort())
    expect(ENS_GATEWAYS).toBe(true)
    expect(NAME_WAYS).toEqual({ gateways: true, ethereumOnL2: false })
    // the tests' build has the test networks only: Send takes no name, and asks nothing
    expect([1, ARB, OP, 11155111].map(namesOn)).toEqual([false, false, false, false])
    const { db } = await freshDb()
    await expect(ensAddress(db, 'alice.eth', 11155111)).rejects.toThrow(/no ENS name on chain 11155111/)
  })

  it('is normalized first: the normalized form is what the lookup asks and the screen shows; a name that won’t normalize is refused before anything is asked', async () => {
    const ens = fakeEns({ 'alice.eth': { records: { [ARB_COIN]: ALICE } } })
    expect(await ens.look('  Alice.ETH ')).toEqual({ ok: true, name: 'alice.eth', address: ALICE, from: 'network', noCode: false })
    for (const bad of ['', '   ', 'ali ce.eth', 'alice..eth', 'al_ice.eth', 'alice.eth‮']) {
      expect(await ens.look(bad), bad).toEqual({ ok: false, name: null, why: 'invalid' })
    }
    expect(ens.asked).toEqual(['alice.eth 2147525809'])
  })

  it('asks the network’s own address first, by its coin type: 60 (addr(node)) on Ethereum, 0x80000000 | chainId on Arbitrum One and OP Mainnet', async () => {
    expect([1, ARB, OP, 8453].map((c) => coinTypeOf(c).toString(16))).toEqual(['3c', '8000a4b1', '8000000a', '80002105'])
    const ens = fakeEns({ 'alice.eth': { records: { '60': ALICE, [ARB_COIN]: BOB, [OP_COIN]: CAROL, [DEFAULT]: SAFE } } })
    expect(await ens.look('alice.eth', 1)).toMatchObject({ ok: true, address: ALICE, from: 'network' })
    expect(await ens.look('alice.eth', ARB)).toMatchObject({ ok: true, address: BOB, from: 'network' })
    expect(await ens.look('alice.eth', OP)).toMatchObject({ ok: true, address: CAROL, from: 'network' })
    // one record each: the default isn't asked where the network's is set
    expect(ens.asked).toEqual(['alice.eth 60', `alice.eth ${ARB_COIN}`, `alice.eth ${OP_COIN}`])
    // an address set for the network is the network's: its code isn't asked
    expect(ens.codeAsked).toEqual([])
  })

  it('then the default EVM address (ENSIP-19), on Ethereum too; on an L2 never the Ethereum address unless switched on', async () => {
    const ens = fakeEns({
      'dflt.eth': { records: { '60': ALICE, [DEFAULT]: BOB } },
      'l1only.eth': { records: { '60': ALICE } },
      'dfltonly.eth': { records: { [DEFAULT]: BOB } },
    })
    expect(await ens.look('dflt.eth', ARB)).toMatchObject({ ok: true, address: BOB, from: 'default', noCode: false })
    expect(await ens.look('dfltonly.eth', 1)).toMatchObject({ ok: true, address: BOB, from: 'default', noCode: false })
    // ENSIP-19: the Ethereum address is no default for another network
    expect(await ens.look('l1only.eth', OP)).toEqual({ ok: false, name: 'l1only.eth', why: 'no-address' })
    expect(ens.asked).toEqual([`dflt.eth ${ARB_COIN}`, `dflt.eth ${DEFAULT}`, 'dfltonly.eth 60', `dfltonly.eth ${DEFAULT}`, `l1only.eth ${OP_COIN}`, `l1only.eth ${DEFAULT}`])
    // switched on, it comes last, said as the Ethereum address
    const on = { gateways: true, ethereumOnL2: true }
    expect(await ens.look('l1only.eth', OP, on)).toMatchObject({ ok: true, address: ALICE, from: 'ethereum', noCode: false })
    expect(ens.asked.slice(6)).toEqual([`l1only.eth ${OP_COIN}`, `l1only.eth ${DEFAULT}`, 'l1only.eth 60'])
    // a resolver that keeps no addresses at all: nothing is set
    const none = fakeEns({ 'text.eth': { unsupported: true } })
    expect(await none.look('text.eth', ARB, on)).toEqual({ ok: false, name: 'text.eth', why: 'no-address' })
  })

  it('flags an address not set for the network that holds a contract on Ethereum but has no code there (#201)', async () => {
    const SAFE_CODE = '0x6080604052' as Hex
    const DELEGATED = `0xef0100${'11'.repeat(20)}` as Hex
    const ens = fakeEns(
      {
        'safe.eth': { records: { [DEFAULT]: SAFE } },
        'both.eth': { records: { [DEFAULT]: CAROL } },
        'key.eth': { records: { [DEFAULT]: ALICE } },
        'delegated.eth': { records: { [DEFAULT]: BOB } },
        'l1safe.eth': { records: { '60': SAFE } },
        'own.eth': { records: { [ARB_COIN]: SAFE } },
      },
      { 1: { [SAFE]: SAFE_CODE, [CAROL]: SAFE_CODE, [BOB]: DELEGATED }, [ARB]: { [CAROL]: SAFE_CODE } },
    )
    expect(await ens.look('safe.eth')).toMatchObject({ address: SAFE, from: 'default', noCode: true })
    expect(await ens.look('both.eth')).toMatchObject({ address: CAROL, noCode: false })
    expect(await ens.look('key.eth')).toMatchObject({ address: ALICE, noCode: false })
    // an EIP-7702 delegation is a key's account, on every network
    expect(await ens.look('delegated.eth')).toMatchObject({ address: BOB, noCode: false })
    // the Ethereum address, where switched on
    expect(await ens.look('l1safe.eth', OP, { gateways: true, ethereumOnL2: true })).toMatchObject({ address: SAFE, from: 'ethereum', noCode: true })
    // the network's own address, and any address on Ethereum: no code asked
    expect(await ens.look('own.eth')).toMatchObject({ address: SAFE, from: 'network', noCode: false })
    expect(await ens.look('safe.eth', 1)).toMatchObject({ address: SAFE, from: 'default', noCode: false })
    expect(ens.codeAsked).toEqual([`1 ${SAFE}`, `${ARB} ${SAFE}`, `1 ${CAROL}`, `${ARB} ${CAROL}`, `1 ${ALICE}`, `1 ${BOB}`, `1 ${SAFE}`, `${OP} ${SAFE}`])
  })

  it('fails, never moving on, with: no such name; no address for the network; a record set wrong; Ethereum’s RPC or the network’s not answering', async () => {
    const ens = fakeEns(
      {
        'empty.eth': {},
        'wrong.eth': { records: { [ARB_COIN]: `0x${'ab'.repeat(32)}`, [DEFAULT]: ALICE } },
        'safe.eth': { records: { [DEFAULT]: SAFE } },
      },
      { 1: { [SAFE]: '0x60' } },
    )
    expect(await ens.look('nobody.eth')).toEqual({ ok: false, name: 'nobody.eth', why: 'no-name' })
    expect(await ens.look('empty.eth')).toEqual({ ok: false, name: 'empty.eth', why: 'no-address' })
    // 32 bytes where an address goes: not taken, and the default isn't asked instead
    expect(await ens.look('wrong.eth')).toEqual({ ok: false, name: 'wrong.eth', why: 'no-address' })
    expect(ens.asked.filter((a) => a.startsWith('wrong'))).toEqual([`wrong.eth ${ARB_COIN}`])
    // the network's RPC, for the code: which one is said
    ens.state.codeDown.add(ARB)
    expect(await ens.look('safe.eth')).toEqual({ ok: false, name: 'safe.eth', why: 'no-answer', chain: ARB })
    ens.state.codeDown.add(1)
    expect(await ens.look('safe.eth')).toEqual({ ok: false, name: 'safe.eth', why: 'no-answer', chain: 1 })
    ens.state.down = true
    expect(await ens.look('alice.eth')).toEqual({ ok: false, name: 'alice.eth', why: 'no-answer', chain: 1 })
    // Ethereum's client can't be had: its RPC refused, or is another chain
    const refused = await addressOfName({ eth: () => Promise.reject(new Error('refused')), on: ens.ctxs.on }, 'alice.eth', ARB)
    expect(refused).toEqual({ ok: false, name: 'alice.eth', why: 'no-answer', chain: 1 })
  })

  it('a name kept offchain: its gateway gets the name and the coin type, by https, without cookies, referrer or redirects; its answer goes back through the RPC', async () => {
    const ens = fakeEns({ 'jesse.base.eth': { offchain: true, records: { [DEFAULT]: ALICE } } })
    expect(await ens.look('jesse.base.eth')).toMatchObject({ ok: true, name: 'jesse.base.eth', address: ALICE, from: 'default' })
    // one request for the network's record, one for the default
    expect(ens.fetched).toHaveLength(2)
    for (const [i, coin] of [ARB_COIN, DEFAULT].entries()) {
      const { url, init } = ens.fetched[i]
      expect(new URL(url).host).toBe('gateway.example')
      expect(init).toMatchObject({ method: 'GET', credentials: 'omit', referrerPolicy: 'no-referrer', redirect: 'error', cache: 'no-store' })
      // what it learns: the resolver's call, holding the name and the coin type asked
      const { args } = decodeFunctionData({ abi: EXTENDED, data: url.split('/')[4].replace('.json', '') as Hex })
      expect(args[0]).toBe(toHex(packetToBytes('jesse.base.eth')))
      expect(coinOf(args[1])).toBe(coin)
    }
    // a gateway that takes a POST gets the same in its body
    const post = fakeEns({ 'x.cb.id': { offchain: true, urls: ['https://gateway.example/post'], records: { [ARB_COIN]: BOB } } })
    vi.stubGlobal('fetch', async (url: string, init: RequestInit) => {
      post.fetched.push({ url, init })
      const { data } = JSON.parse(String(init.body))
      const { args } = decodeFunctionData({ abi: EXTENDED, data })
      return new Response(JSON.stringify({ data: answer({ records: { [ARB_COIN]: BOB } }, args[1]) }), { headers: { 'Content-Type': 'application/json' } })
    })
    expect(await post.look('x.cb.id')).toMatchObject({ ok: true, address: BOB, from: 'network' })
    expect(post.fetched[0].init).toMatchObject({ method: 'POST', credentials: 'omit' })
    expect(JSON.parse(String(post.fetched[0].init.body)).sender.toLowerCase()).toBe(OFFCHAIN.toLowerCase())
  })

  it('a gateway’s 4xx is a record it doesn’t keep (cb.id answers 400 for coin types other than 60); a 5xx, 429, no answer or a gateway that isn’t https is the gateway failing', async () => {
    const ens = fakeEns({
      'brian.cb.id': { offchain: true, records: { '60': ALICE }, gateway: { [ARB_COIN]: 400, [DEFAULT]: 400 } },
      'busy.cb.id': { offchain: true, records: { [DEFAULT]: ALICE }, gateway: { [ARB_COIN]: 429 } },
      'broken.cb.id': { offchain: true, records: { [DEFAULT]: ALICE }, gateway: { [ARB_COIN]: 500 } },
      'gone.cb.id': { offchain: true, records: { [DEFAULT]: ALICE }, gateway: { [ARB_COIN]: 'down' } },
      'plain.cb.id': { offchain: true, urls: ['http://gateway.example/{sender}/{data}.json'], records: { [ARB_COIN]: ALICE } },
    })
    expect(await ens.look('brian.cb.id', 1)).toMatchObject({ ok: true, address: ALICE, from: 'network' })
    expect(await ens.look('brian.cb.id', ARB)).toEqual({ ok: false, name: 'brian.cb.id', why: 'no-address' })
    expect(await ens.look('brian.cb.id', OP, { gateways: true, ethereumOnL2: true })).toMatchObject({ ok: true, address: ALICE, from: 'ethereum' })
    for (const n of ['busy.cb.id', 'broken.cb.id', 'gone.cb.id', 'plain.cb.id']) {
      expect(await ens.look(n), n).toEqual({ ok: false, name: n, why: 'gateway' })
    }
    // the http gateway was never asked
    expect(ens.fetched.some((f) => f.url.startsWith('http:'))).toBe(false)
  })

  it('with gateways switched off, a name kept offchain fails as such and no gateway is asked; an onchain name still resolves', async () => {
    const ens = fakeEns({ 'jesse.base.eth': { offchain: true, records: { [ARB_COIN]: ALICE } }, 'alice.eth': { records: { [ARB_COIN]: ALICE } } })
    const off = { gateways: false, ethereumOnL2: false }
    expect(await ens.look('jesse.base.eth', ARB, off)).toEqual({ ok: false, name: 'jesse.base.eth', why: 'offchain' })
    expect(await ens.look('alice.eth', ARB, off)).toMatchObject({ ok: true, address: ALICE })
    expect(ens.fetched).toEqual([])
  })

  it('looks a name up once per network while the app runs; another network, or another Ethereum RPC, asks again; a failure is asked again', async () => {
    const ens = fakeEns({ 'alice.eth': { records: { [DEFAULT]: ALICE } }, 'later.eth': {} })
    const [a, b] = await Promise.all([ens.look('alice.eth'), ens.look('Alice.eth')])
    expect(a).toEqual(b)
    await ens.look('alice.eth')
    expect(ens.asked).toEqual([`alice.eth ${ARB_COIN}`, `alice.eth ${DEFAULT}`])
    await ens.look('alice.eth', OP)
    expect(ens.asked).toHaveLength(4)
    const other = await addressOfName({ eth: async () => ({ ...(await ens.ctxs.eth()), rpcUrl: 'https://other.example' }), on: ens.ctxs.on }, 'alice.eth', ARB)
    expect(other).toEqual(a)
    expect(ens.asked).toHaveLength(6)
    // no address yet: asked again, and found once set
    expect(await ens.look('later.eth', 1)).toMatchObject({ ok: false, why: 'no-address' })
    expect(await ens.look('later.eth', 1)).toMatchObject({ ok: false, why: 'no-address' })
    expect(ens.asked.filter((x) => x.startsWith('later'))).toHaveLength(4)
    // an RPC that didn't answer: asked again once it does
    ens.state.down = true
    forgetTypedNames()
    expect(await ens.look('alice.eth')).toMatchObject({ ok: false, why: 'no-answer' })
    ens.state.down = false
    expect(await ens.look('alice.eth')).toMatchObject({ ok: true, address: ALICE })
  })
})

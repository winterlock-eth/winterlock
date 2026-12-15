// A name typed into Send (lib/ens.ts, addressOfName): normalized first and refused where it won't
// normalize; looked up on Ethereum's ENS through the Universal Resolver for every network; the
// network's own address first (coin type 60 on Ethereum, 0x80000000 | chainId on an L2), then the
// default EVM address, then on an L2 the Ethereum address of an ordinary account only, a contract
// refused; the flag for a default address that is a contract on Ethereum with no code on the
// network; each failure; a name kept offchain, at its gateway or refused while gateways are off; and
// one lookup per name and network; a second-level .eth name whose registration has expired
// refused, its expiry read alongside the first record. The RPC is ENS's stand-in (ens-stand-in.ts)
// behind a custom transport, an offchain name's lookup going through viem's local batch gateway to
// a stubbed fetch.

import { createServer } from 'node:http'
import type { AddressInfo } from 'node:net'
import { type Address, type Hex, createPublicClient, custom, decodeFunctionData, getAddress, keccak256, toBytes, toHex } from 'viem'
import { packetToBytes } from 'viem/ens'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { type Ctx, NETWORKS_STAND_IN, monotonicClient } from '../src/lib/chain'
import { CHAINS } from '../src/lib/chains'
import { DEFAULT_COIN, ENS_RESOLVER, ETH_REGISTRAR, NAME_CHAINS, addressOfName, coinTypeOf, ensAddress, forgetTypedNames, nameChainOf, namesOn } from '../src/lib/ens'
import { ENS_GATEWAYS_ID, serviceOn } from '../src/lib/services'
import { type EnsEntry, EXTENDED_ABI, OFFCHAIN_RESOLVER, coinOf, ensStandIn } from './ens-stand-in'
import { freshDb } from './helpers'

const addr = (s: string): Address => getAddress(`0x${keccak256(toBytes(`ens test: ${s}`)).slice(26)}`)
const [ALICE, BOB, CAROL, SAFE] = [addr('alice'), addr('bob'), addr('carol'), addr('a Safe on Ethereum')]
const ARB = 42161
const BASE = 8453
const ARB_COIN = String(0x80000000 + ARB)
const BASE_COIN = String(0x80000000 + BASE)
const DEFAULT = String(DEFAULT_COIN)
const CONTRACT = '0x6080604052' as Hex
const DELEGATED = `0xef0100${'11'.repeat(20)}` as Hex

/**
 * ENS on Ethereum over `names`, the code at each address on Ethereum (1) and on the networks in
 * `code`, and the gateway, a stubbed fetch. `asked` lists each record asked, as "name coin";
 * `expiries` each expiry read from the .eth registrar, by its name; `codeAsked` each code read, as
 * "chain address"; `fetched` each gateway request.
 */
function fakeEns(names: Record<string, EnsEntry>, code: Record<number, Record<Address, Hex>> = {}) {
  const ens = ensStandIn(names)
  const codeAsked: string[] = []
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
    if (getAddress(params[0].to) === ETH_REGISTRAR) return ens.registrar(params[0].data)
    expect(getAddress(params[0].to)).toBe(ENS_RESOLVER[1])
    return ens.call(params[0].data)
  }
  vi.stubGlobal('fetch', async (url: string, init: RequestInit) => {
    if (!ens.gateway.handles(url)) throw new TypeError(`no gateway at ${url}`)
    return ens.gateway.handle(url, init)
  })
  const client = (chain: number) => createPublicClient({ transport: custom({ request: rpc(chain) }, { retryCount: 0 }) }) as Ctx['client']
  const ctxs = { eth: async () => ({ rpcUrl: 'https://eth.example', client: client(1) }), on: async () => ({ client: client(ARB) }) }
  const look = (typed: string, chain = ARB, gateways = true) => addressOfName({ ...ctxs, on: async () => ({ client: client(chain) }) }, typed, chain, { gateways })
  return { asked: ens.asked, expiries: ens.expiries, fetched: ens.fetched, codeAsked, state, ctxs, look }
}

beforeEach(() => forgetTypedNames())
afterEach(() => {
  vi.unstubAllGlobals()
  NETWORKS_STAND_IN.length = 0
})

describe('a name typed into Send', () => {
  it('sends on every main network, Ethereum, Arbitrum One and BASE Mainnet, none of the test networks; gateways are an outside service, on until switched off', async () => {
    expect(NAME_CHAINS).toEqual([1, ARB, BASE])
    // every main network: what Settings and the privacy page say (“on a main network”)
    expect([...NAME_CHAINS].sort()).toEqual(CHAINS.filter((c) => c.mainnet).map((c) => c.id).sort())
    // the tests' build has the test networks only: Send takes no name, and asks nothing
    expect([1, ARB, BASE, 11155111].map(namesOn)).toEqual([false, false, false, false])
    const { db } = await freshDb()
    await expect(ensAddress(db, 'alice.eth', 11155111)).rejects.toThrow(/no ENS name on chain 11155111/)
    expect(await serviceOn(db, ENS_GATEWAYS_ID)).toBe(true)
    // the play page's stand-in: Send on this build's network shown as Arbitrum One takes names as on
    // Arbitrum One, and on a network shown as a test network none
    NETWORKS_STAND_IN.push({ chain: 11155111, as: ARB })
    expect([namesOn(11155111), nameChainOf(11155111)]).toEqual([true, ARB])
    NETWORKS_STAND_IN.splice(0, 1, { chain: 11155111, as: 11155111 })
    expect([namesOn(11155111), nameChainOf(11155111)]).toEqual([false, 11155111])
  })

  it('is normalized first: the normalized form is what the lookup asks and the screen shows; a name that won’t normalize is refused before anything is asked', async () => {
    const ens = fakeEns({ 'alice.eth': { records: { [ARB_COIN]: ALICE } } })
    expect(await ens.look('  Alice.ETH ')).toEqual({ ok: true, name: 'alice.eth', address: ALICE, from: 'network', noCode: false })
    for (const bad of ['', '   ', 'ali ce.eth', 'alice..eth', 'al_ice.eth', 'alice.eth‮']) {
      expect(await ens.look(bad), bad).toEqual({ ok: false, name: null, why: 'invalid' })
    }
    expect(ens.asked).toEqual(['alice.eth 2147525809'])
  })

  it('asks the network’s own address first, by its coin type: 60 (addr(node)) on Ethereum, 0x80000000 | chainId on Arbitrum One and BASE Mainnet', async () => {
    expect([1, ARB, BASE].map((c) => coinTypeOf(c).toString(16))).toEqual(['3c', '8000a4b1', '80002105'])
    const ens = fakeEns({ 'alice.eth': { records: { '60': ALICE, [ARB_COIN]: BOB, [BASE_COIN]: CAROL, [DEFAULT]: SAFE } } })
    expect(await ens.look('alice.eth', 1)).toMatchObject({ ok: true, address: ALICE, from: 'network' })
    expect(await ens.look('alice.eth', ARB)).toMatchObject({ ok: true, address: BOB, from: 'network' })
    expect(await ens.look('alice.eth', BASE)).toMatchObject({ ok: true, address: CAROL, from: 'network' })
    // one record each: the default isn't asked where the network's is set
    expect(ens.asked).toEqual(['alice.eth 60', `alice.eth ${ARB_COIN}`, `alice.eth ${BASE_COIN}`])
    // an address set for the network is the network's: its code isn't asked
    expect(ens.codeAsked).toEqual([])
  })

  it('then the default EVM address (ENSIP-19), on Ethereum too; then on an L2 the Ethereum address, an ordinary account’s only', async () => {
    const ens = fakeEns(
      {
        'dflt.eth': { records: { '60': ALICE, [DEFAULT]: BOB } },
        'dfltonly.eth': { records: { [DEFAULT]: BOB } },
        'l1only.eth': { records: { '60': ALICE } },
        'delegated.eth': { records: { '60': CAROL } },
        'safe.eth': { records: { '60': SAFE } },
        'l2safe.eth': { records: { '60': BOB } },
        'none.eth': {},
      },
      { 1: { [SAFE]: CONTRACT, [CAROL]: DELEGATED }, [BASE]: { [BOB]: CONTRACT, [CAROL]: DELEGATED } },
    )
    expect(await ens.look('dflt.eth', ARB)).toMatchObject({ ok: true, address: BOB, from: 'default', noCode: false })
    expect(await ens.look('dfltonly.eth', 1)).toMatchObject({ ok: true, address: BOB, from: 'default', noCode: false })
    // Ethereum's only, a key's account: taken, said as the Ethereum address
    expect(await ens.look('l1only.eth', BASE)).toMatchObject({ ok: true, address: ALICE, from: 'ethereum', noCode: false })
    expect(ens.asked.slice(-3)).toEqual([`l1only.eth ${BASE_COIN}`, `l1only.eth ${DEFAULT}`, 'l1only.eth 60'])
    // its code read on Ethereum and on the network
    expect(ens.codeAsked.slice(-2)).toEqual([`1 ${ALICE}`, `${BASE} ${ALICE}`])
    // an EIP-7702 delegation, on either, is a key's account
    expect(await ens.look('delegated.eth', BASE)).toMatchObject({ ok: true, address: CAROL, from: 'ethereum' })
    // a contract on Ethereum, or on the network: refused, saying where
    expect(await ens.look('safe.eth', ARB)).toEqual({ ok: false, name: 'safe.eth', why: 'contract', chain: 1 })
    expect(await ens.look('l2safe.eth', BASE)).toEqual({ ok: false, name: 'l2safe.eth', why: 'contract', chain: BASE })
    // on Ethereum the Ethereum address is the network's own
    expect(await ens.look('safe.eth', 1)).toMatchObject({ ok: true, address: SAFE, from: 'network' })
    expect(await ens.look('none.eth', BASE)).toEqual({ ok: false, name: 'none.eth', why: 'no-address' })
    // a resolver that keeps no addresses at all: nothing is set
    const none = fakeEns({ 'text.eth': { unsupported: true } })
    expect(await none.look('text.eth', ARB)).toEqual({ ok: false, name: 'text.eth', why: 'no-address' })
  })

  it('flags a default address that holds a contract on Ethereum but has no code on the network (#201)', async () => {
    const ens = fakeEns(
      {
        'safe.eth': { records: { [DEFAULT]: SAFE } },
        'both.eth': { records: { [DEFAULT]: CAROL } },
        'key.eth': { records: { [DEFAULT]: ALICE } },
        'delegated.eth': { records: { [DEFAULT]: BOB } },
        'own.eth': { records: { [ARB_COIN]: SAFE } },
      },
      { 1: { [SAFE]: CONTRACT, [CAROL]: CONTRACT, [BOB]: DELEGATED }, [ARB]: { [CAROL]: CONTRACT } },
    )
    expect(await ens.look('safe.eth')).toMatchObject({ address: SAFE, from: 'default', noCode: true })
    expect(await ens.look('both.eth')).toMatchObject({ address: CAROL, noCode: false })
    expect(await ens.look('key.eth')).toMatchObject({ address: ALICE, noCode: false })
    expect(await ens.look('delegated.eth')).toMatchObject({ address: BOB, noCode: false })
    // the network's own address, and any address on Ethereum: no code asked
    expect(await ens.look('own.eth')).toMatchObject({ address: SAFE, from: 'network', noCode: false })
    expect(await ens.look('safe.eth', 1)).toMatchObject({ address: SAFE, from: 'default', noCode: false })
    expect(ens.codeAsked).toEqual([`1 ${SAFE}`, `${ARB} ${SAFE}`, `1 ${CAROL}`, `${ARB} ${CAROL}`, `1 ${ALICE}`, `1 ${BOB}`])
  })

  it('fails, never moving on, with: no such name; no address for the network; a record set wrong; Ethereum’s RPC or the network’s not answering', async () => {
    const ens = fakeEns({
      'wrong.eth': { records: { [ARB_COIN]: `0x${'ab'.repeat(32)}`, [DEFAULT]: ALICE } },
      'key.eth': { records: { '60': ALICE } },
      'busy.eth': { rpcFails: true },
    })
    expect(await ens.look('nobody.eth')).toEqual({ ok: false, name: 'nobody.eth', why: 'no-name' })
    // 32 bytes where an address goes: not taken, and the default isn't asked instead
    expect(await ens.look('wrong.eth')).toEqual({ ok: false, name: 'wrong.eth', why: 'no-address' })
    expect(ens.asked.filter((a) => a.startsWith('wrong'))).toEqual([`wrong.eth ${ARB_COIN}`])
    // a node over its limit: no answer
    expect(await ens.look('busy.eth')).toEqual({ ok: false, name: 'busy.eth', why: 'no-answer', chain: 1 })
    // the network's RPC, for the code: which one is said
    ens.state.codeDown.add(ARB)
    expect(await ens.look('key.eth')).toEqual({ ok: false, name: 'key.eth', why: 'no-answer', chain: ARB })
    ens.state.codeDown.add(1)
    expect(await ens.look('key.eth')).toEqual({ ok: false, name: 'key.eth', why: 'no-answer', chain: 1 })
    ens.state.down = true
    expect(await ens.look('alice.eth')).toEqual({ ok: false, name: 'alice.eth', why: 'no-answer', chain: 1 })
    // Ethereum's client can't be had: its RPC refused, or is another chain
    const refused = await addressOfName({ eth: () => Promise.reject(new Error('refused')), on: ens.ctxs.on }, 'alice.eth', ARB)
    expect(refused).toEqual({ ok: false, name: 'alice.eth', why: 'no-answer', chain: 1 })
  })

  it('a lookup that hasn’t answered yet stays open: nothing settles it', async () => {
    const ens = fakeEns({ 'slow.eth': { slow: true } })
    const got = await Promise.race([ens.look('slow.eth'), new Promise((r) => setTimeout(() => r('still reading'), 50))])
    expect(got).toBe('still reading')
  })

  it('a name kept offchain: its gateway gets the name and the coin type, by https, without cookies, referrer or redirects; its answer goes back through the RPC; the screen learns its host', async () => {
    const ens = fakeEns({ 'jesse.base.eth': { offchain: true, records: { [DEFAULT]: ALICE } } })
    expect(await ens.look('jesse.base.eth')).toEqual({ ok: true, name: 'jesse.base.eth', address: ALICE, from: 'default', noCode: false, via: 'gateway.example' })
    // one request for the network's record, one for the default
    expect(ens.fetched).toHaveLength(2)
    for (const [i, coin] of [ARB_COIN, DEFAULT].entries()) {
      const { url, init } = ens.fetched[i]
      expect(new URL(url).host).toBe('gateway.example')
      expect(init).toMatchObject({ method: 'GET', credentials: 'omit', referrerPolicy: 'no-referrer', redirect: 'error', cache: 'no-store' })
      // what it learns: the resolver's call, holding the name and the coin type asked
      expect(url.split('/')[3]).toBe(OFFCHAIN_RESOLVER.toLowerCase())
      const { args } = decodeFunctionData({ abi: EXTENDED_ABI, data: url.split('/')[4].replace('.json', '') as Hex })
      expect(args[0]).toBe(toHex(packetToBytes('jesse.base.eth')))
      expect(coinOf(args[1])).toBe(coin)
    }
    // a gateway that takes a POST gets the same in its body
    const post = fakeEns({ 'x.cb.id': { offchain: true, urls: ['https://post.example/lookup'], records: { [ARB_COIN]: BOB } } })
    expect(await post.look('x.cb.id')).toMatchObject({ ok: true, address: BOB, from: 'network', via: 'post.example' })
    expect(post.fetched[0].init).toMatchObject({ method: 'POST', credentials: 'omit' })
    const body = JSON.parse(String(post.fetched[0].init!.body))
    expect(body.sender.toLowerCase()).toBe(OFFCHAIN_RESOLVER.toLowerCase())
    expect(decodeFunctionData({ abi: EXTENDED_ABI, data: body.data }).args[0]).toBe(toHex(packetToBytes('x.cb.id')))
  })

  it('a gateway’s 4xx is a record it doesn’t keep (cb.id answers 400 for coin types other than 60); a 5xx, 429, no answer or a gateway that isn’t https is the gateway failing', async () => {
    const ens = fakeEns({
      'brian.cb.id': { offchain: true, records: { '60': ALICE }, gateway: { [ARB_COIN]: 400, [DEFAULT]: 400 } },
      'busy.cb.id': { offchain: true, records: { [DEFAULT]: ALICE }, gateway: { [ARB_COIN]: 429 } },
      'broken.cb.id': { offchain: true, records: { [DEFAULT]: ALICE }, gateway: { [ARB_COIN]: 500 } },
      'gone.cb.id': { offchain: true, records: { [DEFAULT]: ALICE }, gateway: { [ARB_COIN]: 'down' } },
      'plain.cb.id': { offchain: true, urls: ['http://gateway.example/{sender}/{data}.json'], records: { [ARB_COIN]: ALICE } },
    })
    expect(await ens.look('brian.cb.id', 1)).toMatchObject({ ok: true, address: ALICE, from: 'network', via: 'gateway.example' })
    // on an L2: the network's and the default answered 400, the Ethereum address taken
    expect(await ens.look('brian.cb.id', ARB)).toMatchObject({ ok: true, address: ALICE, from: 'ethereum', via: 'gateway.example' })
    for (const n of ['busy.cb.id', 'broken.cb.id', 'gone.cb.id', 'plain.cb.id']) {
      expect(await ens.look(n), n).toEqual({ ok: false, name: n, why: 'gateway' })
    }
    // the http gateway was never asked
    expect(ens.fetched.some((f) => f.url.startsWith('http:'))).toBe(false)
  })

  it('with gateways switched off, a name kept offchain fails as such and no gateway is asked; an onchain name still resolves', async () => {
    const ens = fakeEns({ 'jesse.base.eth': { offchain: true, records: { [ARB_COIN]: ALICE } }, 'alice.eth': { records: { [ARB_COIN]: ALICE } } })
    expect(await ens.look('jesse.base.eth', ARB, false)).toEqual({ ok: false, name: 'jesse.base.eth', why: 'offchain' })
    expect(await ens.look('alice.eth', ARB, false)).toMatchObject({ ok: true, address: ALICE })
    expect(ens.fetched).toEqual([])
    // switched on again: looked up anew, at its gateway
    expect(await ens.look('jesse.base.eth', ARB, true)).toMatchObject({ ok: true, address: ALICE })
  })

  it('looks a name up once per network while the app runs; another network, or another Ethereum RPC, asks again; a failure is asked again', async () => {
    const ens = fakeEns({ 'alice.eth': { records: { [DEFAULT]: ALICE } }, 'later.eth': {} })
    const [a, b] = await Promise.all([ens.look('alice.eth'), ens.look('Alice.eth')])
    expect(a).toEqual(b)
    await ens.look('alice.eth')
    expect(ens.asked).toEqual([`alice.eth ${ARB_COIN}`, `alice.eth ${DEFAULT}`])
    await ens.look('alice.eth', BASE)
    expect(ens.asked).toHaveLength(4)
    const other = await addressOfName({ eth: async () => ({ ...(await ens.ctxs.eth()), rpcUrl: 'https://other.example' }), on: ens.ctxs.on }, 'alice.eth', ARB)
    expect(other).toEqual(a)
    expect(ens.asked).toHaveLength(6)
    // no address yet: asked again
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

// A second-level .eth name's expiry (#260), the .eth registrar's nameExpires on Ethereum: its
// records keep answering after it expires, until someone registers it again.
describe('an expired .eth name typed into Send', () => {
  const DAY = 86_400
  const now = () => Math.floor(Date.now() / 1000)

  it('is refused once its expiry has passed, its 90 days’ grace period included, whatever its records say', async () => {
    const ens = fakeEns({
      'grace.eth': { records: { [ARB_COIN]: ALICE }, expires: now() - DAY },
      'gone.eth': { records: { '60': BOB, [DEFAULT]: BOB }, expires: 1_600_000_000 },
      'bare.eth': { expires: now() - DAY },
      'held.eth': { records: { [DEFAULT]: CAROL }, expires: now() + DAY },
    })
    expect(await ens.look('grace.eth')).toEqual({ ok: false, name: 'grace.eth', why: 'expired' })
    expect(await ens.look('Gone.eth', 1)).toEqual({ ok: false, name: 'gone.eth', why: 'expired' })
    // no address set either: the expiry is what it says
    expect(await ens.look('bare.eth', BASE)).toEqual({ ok: false, name: 'bare.eth', why: 'expired' })
    // a day before its expiry it resolves as any name
    expect(await ens.look('held.eth')).toEqual({ ok: true, name: 'held.eth', address: CAROL, from: 'default', noCode: false })
    // one expiry read per lookup, by the name's label; an expired name stops at its first record
    expect(ens.expiries).toEqual(['grace.eth', 'gone.eth', 'bare.eth', 'held.eth'])
    expect(ens.asked.filter((a) => !a.startsWith('held'))).toEqual([`grace.eth ${ARB_COIN}`, 'gone.eth 60', `bare.eth ${BASE_COIN}`])
    // a failure: asked again next time
    await ens.look('grace.eth')
    expect(ens.expiries.filter((n) => n === 'grace.eth')).toHaveLength(2)
  })

  it('no such name says so first: a label the registrar never registered has no expiry (0) and no resolver', async () => {
    const ens = fakeEns({})
    expect(await ens.look('nobody.eth')).toEqual({ ok: false, name: 'nobody.eth', why: 'no-name' })
    expect(ens.expiries).toEqual(['?'])
  })

  it('leaves a subname, and a name under another TLD, unchecked: no expiry is read', async () => {
    const ens = fakeEns({
      'grace.eth': { expires: now() - DAY },
      'pay.grace.eth': { records: { [ARB_COIN]: ALICE } },
      'alice.xyz': { records: { [ARB_COIN]: BOB } },
      'jesse.base.eth': { offchain: true, records: { [DEFAULT]: CAROL } },
    })
    expect(await ens.look('pay.grace.eth')).toMatchObject({ ok: true, address: ALICE })
    expect(await ens.look('alice.xyz')).toMatchObject({ ok: true, address: BOB })
    expect(await ens.look('jesse.base.eth')).toMatchObject({ ok: true, address: CAROL, via: 'gateway.example' })
    expect(ens.expiries).toEqual([])
  })

  it('an expiry that can’t be read is Ethereum’s node not answering, never a pass; asked again next time', async () => {
    const ens = fakeEns({ 'alice.eth': { records: { [ARB_COIN]: ALICE }, expiryFails: true } })
    expect(await ens.look('alice.eth')).toEqual({ ok: false, name: 'alice.eth', why: 'no-answer', chain: 1 })
    expect(await ens.look('alice.eth', 1)).toEqual({ ok: false, name: 'alice.eth', why: 'no-answer', chain: 1 })
    expect(ens.expiries).toEqual(['alice.eth', 'alice.eth'])
  })

  it('is read alongside the first record: over the app’s client the two calls share one read of the head, three requests where a subname takes two', async () => {
    const ens = ensStandIn({ 'alice.eth': { records: { '60': ALICE } }, 'pay.alice.eth': { records: { '60': BOB } } })
    const seen: string[] = []
    let open = 0
    let most = 0
    const server = createServer((req, res) => {
      let body = ''
      req.on('data', (c) => (body += c))
      req.on('end', async () => {
        const { id, method, params } = JSON.parse(body)
        const reply = (r: object) => res.end(JSON.stringify({ jsonrpc: '2.0', id, ...r }))
        if (method === 'eth_blockNumber') {
          seen.push(method)
          return reply({ result: '0x10' })
        }
        const registrar = getAddress(params[0].to) === ETH_REGISTRAR
        seen.push(`${method} ${registrar ? 'registrar' : 'resolver'}`)
        most = Math.max(most, ++open)
        // each call answers after a while, so calls made together are open at once
        await new Promise((ok) => setTimeout(ok, 30))
        open--
        reply({ result: await (registrar ? ens.registrar : ens.call)(params[0].data) })
      })
    })
    await new Promise<void>((ok) => server.listen(0, '127.0.0.1', ok))
    const url = `http://127.0.0.1:${(server.address() as AddressInfo).port}`
    try {
      const eth = { rpcUrl: url, client: monotonicClient(url) }
      const on = async () => ({ client: eth.client })
      expect(await addressOfName({ eth: async () => eth, on }, 'alice.eth', 1)).toMatchObject({ ok: true, address: ALICE })
      expect(seen[0]).toBe('eth_blockNumber')
      expect(seen.slice(1).sort()).toEqual(['eth_call registrar', 'eth_call resolver'])
      expect(most).toBe(2)
      seen.length = 0
      most = 0
      expect(await addressOfName({ eth: async () => eth, on }, 'pay.alice.eth', 1)).toMatchObject({ ok: true, address: BOB })
      expect(seen).toEqual(['eth_blockNumber', 'eth_call resolver'])
    } finally {
      server.close()
    }
  })
})

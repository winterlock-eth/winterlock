// The outside services this browser talks to (services.ts): each named with what it learns;
// a switch only where the member may turn one off, read from the settings.

import { readFileSync } from 'node:fs'
import { describe, expect, it } from 'vitest'
import { queueHosts, queuesAt } from '../src/lib/queues'
import { CHAINS, chainById } from '../src/lib/chains'
import { CONNECTED_SITES, SAFE_SERVICE_ID, SERVICES, ServiceOff, needService, serviceOn, setServiceOn } from '../src/lib/services'
import { freshDb } from './helpers'

describe('outside services', () => {
  it('names each service once, with what it gets and when, and the rest; one that can’t be switched off says so', () => {
    expect(new Set(SERVICES.map((s) => s.id)).size).toBe(SERVICES.length)
    for (const s of SERVICES) {
      expect(s.name && s.gets && s.more.length, s.id).toBeTruthy()
      if (!s.switchable) expect(s.instead, s.id).toBeTruthy()
      else expect(s.whenOff && s.getsOff, s.id).toBeTruthy()
    }
    // The service settings catalog also supports offline tests of optional integrations.
    expect(SERVICES.map((s) => s.id)).toEqual(['rpc', 'relayer', 'safe-service', 'walletconnect', 'selector-names', 'prices', 'ens-gateways'])
  })

  it('the privacy page names each outside service with what it gets, and what never leaves', () => {
    const page = readFileSync(new URL('../../extension/privacy/index.html', import.meta.url), 'utf8')
    const leaves = page.slice(page.indexOf('id="h-leaves"'), page.indexOf('id="h-not"'))
    const names = [...leaves.matchAll(/<li><b>([^<]*)<\/b>/g)].map((m) => m[1].replace(/'/g, '’').replace(/\.$/, ''))
    // in the page's own order, by the names Settings gives them: every service in the list, and no other
    expect([...names].sort()).toEqual(SERVICES.map((s) => s.name).sort())
    // every network's default RPC host (mainnets and test networks) is named on the page and in Settings' RPC list
    const rpcMore = SERVICES.find((s) => s.id === 'rpc')!.more.join(' ')
    for (const c of CHAINS) {
      const host = new URL(c.defaultRpc).host
      expect(leaves).toContain(host)
      expect(rpcMore).toContain(host)
    }
    // custom endpoints under Networks in Settings apply to main networks; test-network builds show the build's endpoint as fixed
    expect(leaves).toContain('On Ethereum, Arbitrum One and Base, to use a node of your own, set its endpoint under <b>Networks</b> in Settings; test-network builds show the build’s endpoint under <b>Networks</b> and can’t change it.')
    expect(rpcMore).toContain('On main networks, by default it is a public node')
    expect(rpcMore).toContain('Test-network builds show the build’s endpoint under Networks and can’t change it.')
    // the wallet sends sites no requests, so they stand under a heading of their own
    expect(page).toContain(`<h3 id="h-sites">${CONNECTED_SITES.name}</h3>`)
    expect(page).toContain('Your keys, your recovery words and your password stay on your devices.')
    expect(leaves).toContain('Each sees your IP address when it is asked.')
    // Check takes any address, not only your own Safes' and signer's (screens/check.tsx)
    expect(leaves).toContain('The node gets the addresses of your Safes and your signer, any other address or Safe you check, and')
    expect(leaves).toContain('or checks their signers, the address of any other Safe you check, and your signer’s address')
    expect(page).not.toMatch(/this build|on your computer|127\.0\.0\.1/i)
    expect(page).toContain('decodes audio locally without saving a recording')
  })

  it('keeps the names of the optional service settings and connected sites consistent', () => {
    expect([...SERVICES, CONNECTED_SITES].map((s) => s.name)).toEqual(['Ethereum node (RPC)', 'The relayer', 'Safe’s Transaction Service', 'WalletConnect’s relay', '4byte.directory', 'DefiLlama’s price API', 'ENS gateways for offchain names', 'Sites you connect'])
  })

  it('Safe’s service is on until switched off; the RPC can’t be switched off; an unnamed service is an error', async () => {
    const { db } = await freshDb()
    expect(await serviceOn(db, SAFE_SERVICE_ID)).toBe(true)
    await setServiceOn(db, SAFE_SERVICE_ID, false)
    expect(await serviceOn(db, SAFE_SERVICE_ID)).toBe(false)
    await expect(needService(db, SAFE_SERVICE_ID)).rejects.toBeInstanceOf(ServiceOff)
    await setServiceOn(db, SAFE_SERVICE_ID, true)
    await expect(needService(db, SAFE_SERVICE_ID)).resolves.toBeUndefined()
    expect(await serviceOn(db, 'rpc')).toBe(true)
    await expect(setServiceOn(db, 'rpc', false)).rejects.toThrow(/can’t be switched off/)
    await expect(serviceOn(db, 'analytics')).rejects.toThrow(/no outside service analytics/)
  })

  it('the queues leave Safe’s service out while it is off', async () => {
    const q = await queuesAt('http://127.0.0.1:9', 11155111, false)
    expect(q.service).toBeNull()
    expect((await queuesAt('http://127.0.0.1:9', 11155111, true)).service).not.toBeNull()
  })

  it('Settings says where proposals and confirmations go, as the queues do: Safe’s service where it is on and runs; not a word of it while off (#85)', () => {
    const relayer = 'https://relayer.example'
    const [sepolia, arb, base] = [11155111, 421614, 84532].map(chainById)
    // on, and run on every chain: two queues, no chains named
    let q = queueHosts([sepolia], relayer, true)
    expect(q.two).toBe(true)
    expect(q.text).toBe(
      'Proposals and confirmations go to two queues: first the relayer’s, at relayer.example/queue/…, which must record each signature before this browser gives it out; then a copy to Safe’s Transaction Service, at api.safe.global, for co-signers who use Safe’s app. Before it signs, this browser reads both and the chain for signatures it doesn’t know of.',
    )
    expect(q.codes).toEqual(['relayer.example/queue/…', 'api.safe.global'])
    // still being read: on, as it is until switched off
    expect(queueHosts([sepolia], relayer, undefined).two).toBe(true)
    // on, with the L2 test networks too: Safe runs one on Base Sepolia, none on Arbitrum Sepolia
    q = queueHosts([sepolia, arb, base], relayer, true)
    expect(q.two).toBe(true)
    expect(q.text).toContain('then a copy to Safe’s Transaction Service, at api.safe.global (on Sepolia and Base Sepolia), for co-signers')
    expect(q.text).toMatch(/ On Arbitrum Sepolia, Safe runs no Transaction Service: there the relayer’s queue is the only one\.$/)
    // on, but run on none of the chains: one queue, and why
    q = queueHosts([arb], relayer, true)
    expect(q.two).toBe(false)
    expect(q.text).toMatch(/^Proposals and confirmations go to one queue, the relayer’s, at relayer\.example\/queue\/…/)
    expect(q.text).toMatch(/ Safe runs no Transaction Service on Arbitrum Sepolia\.$/)
    expect(q.codes).toEqual(['relayer.example/queue/…'])
    // switched off: one queue, on every chain, and Safe's service isn't mentioned
    for (const chains of [[sepolia], [sepolia, arb, base], [arb], CHAINS]) {
      q = queueHosts(chains, relayer, false)
      expect(q.two).toBe(false)
      expect(q.text).not.toMatch(/Safe’s|safe\.global|Transaction Service/)
    }
  })

})

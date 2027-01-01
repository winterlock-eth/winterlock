// The Safe check (src/lib/safe-check.ts): the exposure check's library run on this browser's RPC
// endpoint and Safe's Transaction Service, and its report as the screens get it: each signer's
// kind, what is known of an ordinary key's signing, the verdict and the way forward. The chain and
// Safe's service are stand-ins behind fetch, read through the app's own client. No network.

import { FakeChain, SAFE_RUNTIME } from '../../exposure/test/fake'
import { IDBFactory } from 'fake-indexeddb'
import { type Address, isAddressEqual, toHex } from 'viem'
import { afterEach, beforeEach, describe, expect, it, vi } from 'vitest'
import { chainById } from '../src/lib/chains'
import { openDb, putSetting } from '../src/lib/db'
import { safeTx } from '../src/lib/safe'
import { SafeCheckError, checkSafeSigners } from '../src/lib/safe-check'
import { SAFE_SERVICE_ID, setServiceOn } from '../src/lib/services'
import { SAFE_141 } from '../src/lib/solo'
import { CHAIN as PLAY_CHAIN, OWNER, PROPOSER, PROPOSER_SENT, SAFE as TEAM, THIRD_OWNER, network, settings, standIns } from '../src/play/world'
import { ChainStandIn, SOME_CODE, safeTxHashOf, stubNetwork } from './chain-stand-in'
import { rand, randAddress } from './helpers'
import { QueueStandIn, listing } from './queue-stand-in'


let chain: ChainStandIn
let service: QueueStandIn
let db: IDBDatabase

beforeEach(async () => {
  chain = new ChainStandIn()
  service = new QueueStandIn({ kind: 'service', base: chainById(chain.id).service!, chain })
  stubNetwork(chain, service)
  db = await openDb(new IDBFactory())
  await putSetting(db, `rpc:${chain.id}`, chain.rpcUrl)
})

afterEach(() => vi.unstubAllGlobals())

// Use the same real standard owner and verifier code as the exposure tests.
function standard(): Address {
  const fixture = new FakeChain()
  const verifier = randAddress()
  const address = fixture.standard(randAddress(), { key: toHex(rand(32)), verifier })
  for (const at of [address, verifier]) chain.setCode(at, fixture.get(at).code!)
  return address
}

/** An ordinary key that has sent `sent` transactions. */
function key(sent = 0): Address {
  const address = randAddress()
  if (sent) chain.intercept((method, params) => (method === 'eth_getTransactionCount' && isAddressEqual(params[0], address) ? toHex(sent) : undefined))
  return address
}

/** A Safe of these signers: Safe v1.4.1's proxy on its L2 singleton. */
function safe(owners: Address[], threshold: number, modules: Address[] = []): Address {
  const s = chain.addSafe({ owners, threshold, modules })
  chain.setStorage(s.address, 0n, SAFE_141.singletonL2)
  return s.address
}

/** A transaction of `safe` executed with `signer`'s ECDSA signature, as Safe's service lists it. */
function signedAtService(safe: Address, signer: Address) {
  const tx = safeTx({ to: randAddress(), value: 1n, nonce: 0n })
  service.put(listing(safe, tx, safeTxHashOf(chain.id, safe, tx), { isExecuted: true, isSuccessful: true, confirmations: [{ owner: signer, signature: `0x${'11'.repeat(65)}`, signatureType: 'EOA' }] }))
}

const check = (s: Address, you?: Address) => checkSafeSigners(chain.id, s, { db, you })
const plainKey = (address: Address, signed: unknown) => ({ address, kind: 'key', quantumSafe: false, signed, delegated: false, published: false })

it('keeps unresolved action approvals visible alongside the owner verdict', async () => {
  const r = await check(safe([standard()], 1))
  expect(r.verdict.kind).toBe('protected')
  expect(r.actions?.map(a => a.action)).toEqual(['payment', 'configuration', 'message', 'user-operation'])
  expect(r.actions?.[0]).toMatchObject({ label: 'Unknown', unresolved: ['digest-needed'] })
  expect(r.actions?.[2]).toMatchObject({ state: 'unknown', unresolved: ['unknown-handler'] })
  chain.setCode(SAFE_141.fallbackHandler, SAFE_RUNTIME.handler141)
  const verified = await check(safe([key(1)], 1))
  expect(verified.actions?.[2].approval).toBe('classical-possible')
  expect(verified.actions?.[3].label).toBe('Unavailable')
})

describe('verdict and way forward', () => {
  it('2 of 3, two ordinary keys and a standard owner: not protected; replace the key known to have signed, or ask 3 of 3', async () => {
    const w = standard()
    const fresh = key()
    const used = key(3)
    const s = safe([w, fresh, used], 2)
    const r = await check(s)
    expect(r.chain).toBe(chain.id)
    expect(r.safe).toBe(s)
    expect(r.threshold).toBe(2)
    expect(r.signers).toEqual([{ address: w, kind: 'hash-based', quantumSafe: true }, plainKey(fresh, { state: 'not-known' }), plainKey(used, { state: 'sent', transactions: 3 })])
    expect(r.verdict).toEqual({ kind: 'not-protected' })
    // the key known to have signed comes first, and is the clear choice
    expect(r.wayForward).toEqual({ replace: { count: 1, candidates: [used, fresh], choice: [used] }, raiseThreshold: { to: 3 } })
    expect(r.serviceHistory).toEqual({ state: 'read', complete: true })
    expect(r.modules).toBe(0)
  })

  it('2 of 3, one ordinary key and two standard owners: protected', async () => {
    const r = await check(safe([standard(), key(5), standard()], 2))
    expect(r.signers.map((s) => [s.kind, s.quantumSafe])).toEqual([
      ['hash-based', true],
      ['key', false],
      ['hash-based', true],
    ])
    expect(r.verdict).toEqual({ kind: 'protected' })
    expect(r.wayForward).toBeNull()
    // the key has sent a transaction: Safe's service isn't asked
    expect(r.serviceHistory).toEqual({ state: 'not-needed' })
    expect(service.reads).toEqual([])
  })

  it('1 of 1, an ordinary key: not protected; replacing it is the only way', async () => {
    const k = key()
    const r = await check(safe([k], 1))
    expect(r.signers).toEqual([plainKey(k, { state: 'not-known' })])
    expect(r.verdict).toEqual({ kind: 'not-protected' })
    expect(r.wayForward).toEqual({ replace: { count: 1, candidates: [k], choice: [k] }, raiseThreshold: null })
  })

  it('3 of 3 with one standard owner: protected, since it must sign', async () => {
    const r = await check(safe([key(1), key(1), standard()], 3))
    expect(r.verdict).toEqual({ kind: 'protected' })
    expect(r.wayForward).toBeNull()
  })

  it('a contract the check doesn’t recognise could make up the threshold: it can’t tell; the key is the one to replace', async () => {
    const c = randAddress()
    chain.setCode(c, SOME_CODE)
    const k = key(1)
    const r = await check(safe([c, k, standard()], 2))
    expect(r.signers[0]).toEqual({ address: c, kind: 'contract', quantumSafe: null })
    expect(r.verdict).toEqual({ kind: 'cannot-tell', reasons: ['unknown-owners'] })
    expect(r.wayForward).toEqual({ replace: { count: 1, candidates: [k, c], choice: [k] }, raiseThreshold: { to: 3 } })
  })

  it('a module enabled: it can’t tell, whatever the signers', async () => {
    const r = await check(safe([standard(), key(1), standard()], 2, [randAddress()]))
    expect(r.verdict).toEqual({ kind: 'cannot-tell', reasons: ['modules'] })
    expect(r.modules).toBe(1)
    expect(r.wayForward).toBeNull()
  })
})

describe('your own Winterlock signer, not created on this chain yet', () => {
  it('a predicted address cannot establish protection for a 2 of 2', async () => {
    const you = randAddress()
    const used = key(3)
    const s = safe([used, you], 2)
    // read as the library reads it, an address with no code is a key
    expect((await check(s)).verdict).toEqual({ kind: 'not-protected' })
    const r = await check(s, you)
    expect(r.signers).toEqual([plainKey(used, { state: 'sent', transactions: 3 }), { address: you, kind: 'undeployed', quantumSafe: null }])
    expect(r.verdict).toEqual({ kind: 'cannot-tell', reasons: ['unknown-owners'] })
    expect(r.wayForward).toEqual({ replace: { count: 1, candidates: [used], choice: [used] }, raiseThreshold: null })
    // no other key depends on Safe's service
    expect(r.serviceHistory).toEqual({ state: 'not-needed' })
  })

  it('two ordinary keys can still sign without a predicted signer', async () => {
    const you = randAddress()
    const used = key(1)
    const fresh = key()
    const r = await check(safe([you, used, fresh], 2), you)
    expect(r.signers[0]).toEqual({ address: you, kind: 'undeployed', quantumSafe: null })
    expect(r.verdict).toEqual({ kind: 'not-protected' })
    expect(r.wayForward).toEqual({ replace: { count: 2, candidates: [used, fresh], choice: [used, fresh] }, raiseThreshold: null })
    expect(r.serviceHistory).toEqual({ state: 'read', complete: true })
  })

  it('does not offer to replace a sole unverified signer with itself', async () => {
    const you = randAddress()
    const result = await check(safe([you], 1), you)
    expect(result.verdict).toEqual({ kind: 'cannot-tell', reasons: ['unknown-owners'] })
    expect(result.wayForward).toBeNull()
  })

  it('does not hide signing evidence at a predicted address', async () => {
    const active = key(1)
    const signed = key()
    const address = safe([active, signed], 2)
    signedAtService(address, signed)
    for (const you of [active, signed]) {
      const result = await check(address, you)
      expect(result.signers).toEqual([plainKey(active, { state: 'sent', transactions: 1 }), plainKey(signed, { state: 'at-service', signatures: 1 })])
      expect(result.verdict).toEqual({ kind: 'not-protected' })
    }
  })

  it('another signer without code stays a key to the check; your signer once created is read from the chain', async () => {
    const you = standard()
    const other = key()
    const r = await check(safe([you, other], 2), you)
    expect(r.signers).toEqual([{ address: you, kind: 'hash-based', quantumSafe: true }, plainKey(other, { state: 'not-known' })])
    expect(r.verdict).toEqual({ kind: 'protected' })
    // a Safe that doesn't list you: nothing changes
    const k = key()
    expect((await check(safe([k], 1), randAddress())).signers).toEqual([plainKey(k, { state: 'not-known' })])
  })
})

describe('another Safe as a signer', () => {
  it('its own keys known to have signed reach its threshold: the library’s class, exposed, carried', async () => {
    chain.setCode(SAFE_141.fallbackHandler, SAFE_RUNTIME.handler141)
    const exposed = safe([key(2)], 1)
    const quiet = safe([key()], 1)
    const r = await check(safe([exposed, quiet, standard()], 2))
    expect(r.signers.slice(0, 2)).toEqual([
      { address: exposed, kind: 'safe', quantumSafe: false, class: 'exposed' },
      { address: quiet, kind: 'safe', quantumSafe: false, class: 'not-known' },
    ])
  })
})

describe('an ordinary key’s signing', () => {
  it('known to have signed: by a transaction it sent, and by a signature Safe’s service holds', async () => {
    const sent = key(2)
    const signed = key()
    const s = safe([sent, signed, standard()], 2)
    signedAtService(s, signed)
    const r = await check(s)
    expect(r.signers.slice(0, 2)).toEqual([plainKey(sent, { state: 'sent', transactions: 2 }), plainKey(signed, { state: 'at-service', signatures: 1 })])
    // both are known to have signed: either could go, so no choice is made
    expect(r.wayForward?.replace).toEqual({ count: 1, candidates: [sent, signed], choice: null })
  })

  it('not known to have signed: none found, with Safe’s service read to the end', async () => {
    const other = key()
    const quiet = key()
    const s = safe([standard(), other, quiet], 2)
    signedAtService(s, other)
    const r = await check(s)
    expect(r.signers[1]).toEqual(plainKey(other, { state: 'at-service', signatures: 1 }))
    expect(r.signers[2]).toEqual(plainKey(quiet, { state: 'not-known' }))
    expect(r.serviceHistory).toEqual({ state: 'read', complete: true })
    expect(service.reads.map((p) => p.split('?')[0])).toEqual([`/v1/safes/${s}/`, `/v2/safes/${s}/multisig-transactions/`, `/v1/safes/${s}/messages/`])
  })

  it('Safe’s service not answering: the history isn’t read, and no key is said not to have signed', async () => {
    const fresh = key()
    const s = safe([standard(), fresh, key(2)], 2)
    service.down = true
    let r = await check(s)
    expect(r.signers[1]).toEqual(plainKey(fresh, { state: 'not-read' }))
    expect(r.signers[2]).toMatchObject({ signed: { state: 'sent', transactions: 2 } })
    expect(r.serviceHistory).toEqual({ state: 'not-read', why: 'failed' })
    // the verdict doesn't wait on it: both keys count, signed or not
    expect(r.verdict).toEqual({ kind: 'not-protected' })
    service.down = false
    service.failReads = 429
    r = await check(s)
    expect(r.serviceHistory).toEqual({ state: 'not-read', why: 'rate-limited' })
    expect(r.signers[1]).toMatchObject({ signed: { state: 'not-read' } })
  })

  it('Safe’s service switched off: not asked, and the history isn’t read', async () => {
    const fresh = key()
    const s = safe([standard(), fresh, key()], 2)
    await setServiceOn(db, SAFE_SERVICE_ID, false)
    const r = await check(s)
    expect(r.signers[1]).toEqual(plainKey(fresh, { state: 'not-read' }))
    expect(r.serviceHistory).toEqual({ state: 'not-read', why: 'off' })
    expect(service.reads).toEqual([])
  })
})

describe('no answer', () => {
  it('the RPC endpoint not answering: an error with its reason, not its words', async () => {
    const s = safe([key()], 1)
    chain.down = true
    const e = await check(s).catch((x) => x)
    expect(e).toBeInstanceOf(SafeCheckError)
    expect(e).toMatchObject({ code: 'rpc', reason: 'unreachable' })
    expect(e.message).not.toContain(chain.rpcUrl)
  })

  it('nothing at the address, or a network the check doesn’t know Safe’s contracts on', async () => {
    await expect(check(randAddress())).rejects.toMatchObject({ code: 'no-contract' })
    // Arbitrum Sepolia: the app knows it, the check doesn't
    await expect(checkSafeSigners(421614, safe([key()], 1), { db })).rejects.toMatchObject({ code: 'unsupported-network' })
  })
})

describe('the flat wallet’s network', () => {
  afterEach(() => void vi.unstubAllEnvs())

  it('reads the Safe through the wallet’s own RPC (VITE_FLAT_RPC_<chain id>, chain.ts’s rpcUrlFor), not the member’s setting', async () => {
    const s = safe([key()], 1)
    // the member's setting names an endpoint that is down; the wallet's own answers, as the chain
    const own = 'https://flat-rpc.example'
    stubNetwork(chain, service, { handles: (u) => u.replace(/\/$/, '') === own, handle: (_u, init) => chain.handle(chain.rpcUrl, init) })
    vi.stubEnv('VITE_FLAT_NETWORKS', 'testnets')
    vi.stubEnv(`VITE_FLAT_RPC_${chain.id}`, own)
    await putSetting(db, `rpc:${chain.id}`, 'http://127.0.0.1:9/')
    const r = await check(s)
    expect(r.safe).toBe(s)
    expect(r.threshold).toBe(1)
  })
})

describe('the play page’s team Safe', () => {
  it('2 of 3: an unclassified contract, the proposer who has signed, the third owner not known to have', async () => {
    const w = standIns()
    network(w)
    const playDb = await openDb(new IDBFactory())
    await settings(playDb, w)
    const r = await checkSafeSigners(PLAY_CHAIN, TEAM, { db: playDb })
    expect(r.threshold).toBe(2)
    expect(r.signers).toEqual([
      { address: OWNER, kind: 'contract', quantumSafe: null },
      plainKey(PROPOSER.address, { state: 'sent', transactions: PROPOSER_SENT }),
      plainKey(THIRD_OWNER, { state: 'not-known' }),
    ])
    expect(r.verdict).toEqual({ kind: 'not-protected' })
    expect(r.wayForward).toEqual({ replace: { count: 2, candidates: [PROPOSER.address, THIRD_OWNER, OWNER], choice: [PROPOSER.address, THIRD_OWNER] }, raiseThreshold: null })
    expect(r.serviceHistory).toEqual({ state: 'read', complete: true })
  })
})

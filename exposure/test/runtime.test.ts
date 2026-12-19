import { getAddress, keccak256, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import { authorizationInventory, checkSafe } from '../src/lib'
import { DEPLOYMENTS, DEPLOYMENT_REVISION } from '../src/lib/deployments'
import { FakeChain, HANDLER_130, HANDLER_141, SAFE_100, SAFE_130, SAFE_150, SAFE_L2_141, SAFE_RUNTIME, SOME_CODE, addr } from './fake'

function fixture(chainId = 1) {
  const chain = new FakeChain(chainId)
  const owner = chain.standard(addr('member'), { key: toHex(1, { size: 32 }), verifier: addr('verifier') })
  const options = { owners: [owner], threshold: 1, fallbackHandler: HANDLER_141 }
  const address = chain.safe(addr('safe'), options)
  const read = () => checkSafe(address, { client: chain.client(), chainId, service: null, blockNumber: 637n })
  return { chain, address, options, read }
}

describe('runtime evidence', () => {
  it('pins unique deployments and the full set of supported pilot roles', () => {
    const keys = new Set<string>()
    for (const d of DEPLOYMENTS) {
      expect(getAddress(d.address)).toBe(d.address)
      expect(d.hash).toMatch(/^0x[0-9a-f]{64}$/)
      expect(d.asset).toContain('/v' + d.version + '/')
      for (const id of d.chains) {
        const key = id + '/' + d.address
        expect(keys.has(key)).toBe(false)
        keys.add(key)
      }
    }
    for (const id of [1, 100]) {
      for (const version of ['1.4.1', '1.5.0']) {
        const names = DEPLOYMENTS.filter(d => d.chains.includes(id) && d.version === version).map(d => d.name)
        expect(names).toEqual(expect.arrayContaining(['Safe', 'SafeL2', 'SafeProxyFactory', 'CompatibilityFallbackHandler']))
        if (version === '1.5.0') expect(names).toEqual(expect.arrayContaining(['TokenCallbackHandler', 'ExtensibleFallbackHandler']))
      }
    }
  })

  it.each([1, 100])('matches full runtime bytes at the requested block on chain %i', async id => {
    const { chain, address, read, options } = fixture(id)
    const r = await read()
    expect(r.runtimes).toMatchObject({
      revision: DEPLOYMENT_REVISION,
      proxy: { address, status: 'matched', version: '1.4.1' },
      singleton: { status: 'matched', name: 'SafeL2', observedHash: keccak256(SAFE_RUNTIME.singletonL2141) },
      fallbackHandler: { status: 'matched', address: HANDLER_141, name: 'CompatibilityFallbackHandler', version: '1.4.1' },
    })
    for (const target of [address, SAFE_L2_141, HANDLER_141]) {
      expect(chain.requests).toContainEqual({ method: 'eth_getCode', params: [target, toHex(637)] })
    }
    chain.safe(address, { ...options, code: SAFE_RUNTIME.proxy150, singleton: SAFE_150 })
    expect((await read()).runtimes).toMatchObject({
      proxy: { status: 'matched', version: '1.5.0' },
      singleton: { status: 'matched', version: '1.5.0' },
      fallbackHandler: { status: 'matched', version: '1.4.1' },
    })
  })

  it.each([1, 100])('models 1.3.0 only after verifying proxy and singleton on chain %i', async id => {
    const { chain, address, read, options } = fixture(id)
    const modules = Array.from({ length: 12 }, (_, i) => addr('module' + i))
    const safe = {
      ...options, code: SAFE_RUNTIME.proxy130, singleton: SAFE_130, fallbackHandler: HANDLER_130,
      modules, legacyCursor: true, guard: addr('guard'), moduleGuard: addr('ignored'),
    }
    chain.safe(address, safe)
    expect(authorizationInventory(await read())).toMatchObject({
      version: '1.3.0', ownerThreshold: { threshold: 1 },
      runtimes: {
        proxy: { status: 'matched', version: '1.3.0' },
        singleton: { status: 'matched', version: '1.3.0' },
        fallbackHandler: { status: 'matched', version: '1.3.0' },
      },
      transactionGuard: { status: 'assigned' }, moduleGuard: { status: 'unsupported' },
      modules: { complete: true, addresses: modules },
    })
    chain.safe(address, { ...safe, code: SOME_CODE })
    expect(authorizationInventory(await read()).ownerThreshold).toBeNull()
    chain.safe(address, safe)
    chain.set(SAFE_130, { code: SAFE_RUNTIME.singleton150 })
    expect(authorizationInventory(await read()).ownerThreshold).toBeNull()
  })

  it.each(['canonical', 'eip155'])('checks 1.3.0 L2 singleton and handler on the %s deployment', async variant => {
    const { chain, address, read, options } = fixture(100)
    const release = DEPLOYMENTS.filter(d => d.version === '1.3.0' && d.variant === variant && d.chains.includes(100))
    const singleton = release.find(d => d.name === 'GnosisSafeL2')!.address
    const fallbackHandler = release.find(d => d.name === 'CompatibilityFallbackHandler')!.address
    chain.set(singleton, { code: SAFE_RUNTIME.singletonL2130 })
    chain.set(fallbackHandler, { code: SAFE_RUNTIME.handler130 })
    chain.safe(address, { ...options, code: SAFE_RUNTIME.proxy130, singleton, fallbackHandler })
    const inventory = authorizationInventory(await read())
    expect(inventory.runtimes.singleton).toMatchObject({ status: 'matched', name: 'GnosisSafeL2' })
    expect(inventory.runtimes.fallbackHandler).toMatchObject({ status: 'matched', version: '1.3.0' })
    expect(inventory.actions[2].routes[0].state).toBe('modeled')
  })

  it.each(['mismatch', 'no-code', 'unread'])('withholds the verdict when the singleton has status %s', async status => {
    const { chain, read } = fixture()
    if (status === 'unread') chain.failing.add(SAFE_L2_141.toLowerCase())
    else chain.set(SAFE_L2_141, { code: status === 'mismatch' ? SAFE_RUNTIME.singleton150 : '0x' })
    const r = await read()
    expect(r.runtimes.singleton).toMatchObject({ status, expectedHash: keccak256(SAFE_RUNTIME.singletonL2141) })
    expect(r.runtimes.singleton?.version).toBeUndefined()
    expect(r.version).toBeNull()
    expect(r.verdict.kind).toBe('cannot-tell')
    expect(authorizationInventory(r)).toMatchObject({ ownerThreshold: null, moduleGuard: { status: 'unknown' } })
  })

  it('leaves legacy authorization unsupported even when the owner checker recognizes the code', async () => {
    const { chain, address, options, read } = fixture()
    chain.safe(address, { ...options, v100: true })
    expect(authorizationInventory(await read())).toMatchObject({ version: '1.0.0', ownerThreshold: null, transactionGuard: { status: 'unknown' } })
  })

  it('rejects a matching deployment on an unlisted network', async () => {
    const { read, chain, address, options } = fixture(11155111)
    chain.safe(address, { ...options, singleton: SAFE_100 })
    expect((await read()).runtimes.singleton).toMatchObject({ status: 'unlisted', expectedHash: null })
  })

  it('requires the right role, address and chain even with identical bytes', async () => {
    const { chain, address, options, read } = fixture()
    chain.safe(address, { ...options, singleton: HANDLER_141, fallbackHandler: SAFE_L2_141 })
    const result = await read()
    expect(result.runtimes.singleton?.status).toBe('unlisted')
    expect(result.runtimes.fallbackHandler?.status).toBe('unlisted')
    const copy = chain.set(addr('copy'), { code: SAFE_RUNTIME.handler141 })
    chain.safe(address, { ...options, fallbackHandler: copy })
    expect((await read()).runtimes.fallbackHandler?.status).toBe('unlisted')
  })

  it('keeps a failed handler separate from owner exposure and does not infer a handler from its name', async () => {
    const { chain, read } = fixture()
    chain.set(HANDLER_141, { code: SOME_CODE })
    const r = await read()
    expect(r.runtimes.fallbackHandler).toMatchObject({ status: 'mismatch', observedHash: keccak256(SOME_CODE) })
    expect(r.runtimes.fallbackHandler?.name).toBeUndefined()
    expect(r.verdict.kind).toBe('protected')
    expect(authorizationInventory(r).execution).toBe('unassessed')
    chain.failing.add(HANDLER_141.toLowerCase())
    expect((await read()).runtimes.fallbackHandler?.status).toBe('unread')
  })

  it('reuses reads within a snapshot and never across scans', async () => {
    const { chain, address, options, read } = fixture()
    const child = chain.safe(addr('child'), options)
    chain.safe(address, { ...options, owners: [child] })
    await read()
    for (const target of [SAFE_L2_141, HANDLER_141]) {
      expect(chain.requests.filter(q => q.method === 'eth_getCode' && q.params[0] === target)).toHaveLength(1)
    }
    chain.set(SAFE_L2_141, { code: SOME_CODE })
    expect((await read()).runtimes.singleton?.status).toBe('mismatch')
  })
})

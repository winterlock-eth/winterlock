import { getAddress, toHex, type Hex } from 'viem'
import { describe, expect, it } from 'vitest'
import { assessActions, checkSafe, safeMessageHash, walletActions, type ActionQuery } from '../src/lib'
import { SAFE_4337 } from '../src/lib/safe4337'
import { addr, CALLBACK_111, FakeChain, HANDLER_130, HANDLER_141, SAFE_130, SAFE_150, SAFE_RUNTIME, SOME_CODE } from './fake'
import codes from './vectors/safe4337.json'

const safe = addr('team')
const key = addr('alice')
const pq = addr('contract')
const guard = addr('guard')
const moduleGuard = addr('module guard')
const handler150 = getAddress('0x3efcbb83a4a7afcb4f68d501e2c2203a38be77f4')
const hash = toHex(77, { size: 32 })
const transaction = { hash, action: 'payment' as const, sender: addr('relayer') }
const query = { transaction, messageDigest: hash }

function fixture(version = '1.4.1') {
  const c = new FakeChain(1)
  c.key(key, 1)
  c.standard(pq, { key: toHex(1, { size: 32 }), verifier: addr('verifier') })
  c.set(handler150, { code: SAFE_RUNTIME.handler150 })
  const setup = version === '1.5.0'
    ? { code: SAFE_RUNTIME.proxy150, singleton: SAFE_150, fallbackHandler: handler150 }
    : version === '1.3.0'
      ? { code: SAFE_RUNTIME.proxy130, singleton: SAFE_130, fallbackHandler: HANDLER_130 }
      : { fallbackHandler: HANDLER_141 }
  const read = async (overrides: Partial<Parameters<FakeChain['safe']>[1]> = {}, actionQuery?: ActionQuery) => {
    c.safe(safe, { ...setup, owners: [key], threshold: 1, ...overrides })
    return checkSafe(safe, { client: c.client(), chainId: 1, service: null, blockNumber: 637n, actionQuery })
  }
  return { c, read }
}

for (const version of ['1.3.0', '1.4.1', '1.5.0']) describe('Safe ' + version, () => {
  for (const guards of [{}, { guard }, { moduleGuard }, { guard, moduleGuard }]) {
    it('separates transaction, message and module guard coverage ' + JSON.stringify(guards), async () => {
      const { read } = fixture(version)
      const r = await read({ ...guards, modules: [addr('unknown')] })
      const [pay, config, msg, op] = assessActions(r)
      for (const tx of [pay, config]) {
        expect(tx.state).toBe(guards.guard ? 'unknown' : 'modeled')
        expect(tx.routes[0].reason).toBe(guards.guard ? 'transaction-guard' : 'fresh-threshold')
        expect(tx.routes[2].guard).toBe(version === '1.5.0' ? guards.moduleGuard : undefined)
        expect(tx.routes[2].reason).toBe('module-permissions')
      }
      expect(msg).toMatchObject({ state: 'modeled', approval: 'classical-possible' })
      expect(op.state).toBe('unavailable')
      expect(walletActions(r)[0].unresolved).toContain('module-permissions')
    })
  }
  it('keeps unavailable, unrecognized and verified message handlers distinct', async () => {
    const { c, read } = fixture(version)
    const missing = await read({ fallbackHandler: undefined, owners: [pq] })
    expect(walletActions(missing)[2]).toMatchObject({ state: 'unavailable', approval: 'not-applicable' })
    const unknown = await read({ fallbackHandler: c.set(addr('unknown'), { code: SOME_CODE }), owners: [pq] })
    expect(walletActions(unknown)[2]).toMatchObject({ state: 'unknown', approval: 'unknown' })
    const fresh = await read({ owners: [pq] })
    expect(assessActions(fresh)[2].routes[0].approval).toBe('pq-required')
    expect(walletActions(fresh)[2].approval).toBe('unknown')
    const exact = await read({ owners: [pq] }, query)
    expect(walletActions(exact)[2]).toMatchObject({ state: 'modeled', approval: 'pq-required', withoutClassical: 'yes' })
  })

  it('counts an enabled module as a route to a message, as it is to a transaction', async () => {
    const { read } = fixture(version)
    const none = await read({ owners: [pq] }, query)
    expect(assessActions(none)[2].routes.at(-1)).toMatchObject({ method: 'module', state: 'unavailable', reason: 'no-modules' })
    expect(walletActions(none)[2]).toMatchObject({ state: 'modeled', approval: 'pq-required', withoutClassical: 'yes', unresolved: [] })
    // A module can have the Safe record the message, which the handler accepts with an empty signature.
    const enabled = await read({ owners: [pq], modules: [addr('unknown')] }, query)
    expect(assessActions(enabled)[2].routes[0].approval).toBe('pq-required')
    expect(assessActions(enabled)[2].routes.at(-1)).toMatchObject({ method: 'module', state: 'unknown', reason: 'module-permissions' })
    expect(walletActions(enabled)[2]).toMatchObject({ state: 'modeled', approval: 'unknown', withoutClassical: 'yes', unresolved: ['module-permissions'] })
    expect(walletActions(enabled)[2].label).toBe('Unknown')
    // A module guard is not read, so it leaves the route open: unknown, and named on Safe 1.5.0 only.
    const guarded = await read({ owners: [pq], modules: [addr('unknown')], moduleGuard }, query)
    expect(assessActions(guarded)[2].routes.at(-1)).toMatchObject({ method: 'module', state: 'unknown', reason: 'module-permissions' })
    expect(assessActions(guarded)[2].routes.at(-1)!.guard).toBe(version === '1.5.0' ? moduleGuard : undefined)
    expect(walletActions(guarded)[2].approval).toBe('unknown')
    // The guard alone opens nothing.
    const guardOnly = await read({ owners: [pq], moduleGuard }, query)
    expect(walletActions(guardOnly)[2]).toMatchObject({ approval: 'pq-required', unresolved: [] })
    const partial = await read({ owners: [pq], modules: [key, key] }, query)
    expect(walletActions(partial)[2]).toMatchObject({ approval: 'unknown', unresolved: ['modules-incomplete'] })
    // What is recorded already, or a classical key that can sign, still decides.
    const wrapped = safeMessageHash(1, safe, hash)
    const recorded = await read({ owners: [pq], modules: [addr('unknown')], signed: h => h === wrapped }, query)
    expect(walletActions(recorded)[2].approval).toBe('already-approved')
    const classical = await read({ modules: [addr('unknown')] }, query)
    expect(walletActions(classical)[2].approval).toBe('classical-possible')
  })

  it('gives the same message result without a digest, with or without a module', async () => {
    const { read } = fixture(version)
    for (const owners of [[pq], [key]]) {
      const plain = walletActions(await read({ owners }))[2]
      const withModule = walletActions(await read({ owners, modules: [addr('unknown')] }))[2]
      const { state, approval, withoutClassical, label } = plain
      expect(withModule).toMatchObject({ state, approval, withoutClassical, label })
      expect(plain.unresolved).toEqual(['digest-needed'])
      expect(withModule.unresolved).toEqual(['digest-needed', 'module-permissions'])
    }
    // No handler: a module has nothing to answer through either.
    const missing = await read({ fallbackHandler: undefined, owners: [pq], modules: [addr('unknown')] }, query)
    expect(walletActions(missing)[2]).toMatchObject({ state: 'unavailable', approval: 'not-applicable' })
  })

  it('distinguishes a caller from a stored vote when a second owner must still sign', async () => {
    const { read } = fixture(version)
    const both = { owners: [key, pq], threshold: 2 }
    const caller = await read(both, { transaction: { ...transaction, sender: key } })
    expect(walletActions(caller)[0]).toMatchObject({ approval: 'pq-required', withoutClassical: 'unknown' })
    const recorded = await read({ ...both, approved: owner => owner === key }, query)
    expect(walletActions(recorded)[0]).toMatchObject({ approval: 'pq-required', withoutClassical: 'yes' })
    const other = await read({ ...both, approved: owner => owner === pq }, query)
    expect(walletActions(other)[0]).toMatchObject({ approval: 'classical-possible', withoutClassical: 'no' })
    const unspecified = await read(both, { transaction: { action: 'payment', hash } })
    expect(walletActions(unspecified)[0].unresolved).toContain('sender-unspecified')
  })

  it('uses the wrapped message digest and the correct ERC-1271 caller', async () => {
    const { c, read } = fixture(version)
    const wrapped = safeMessageHash(1, safe, hash)
    expect(wrapped).not.toBe(hash)
    const r = await read({ owners: [pq], signed: h => h === wrapped }, query)
    expect(r.approvalState?.message?.sender).toBe(version === '1.3.0' ? HANDLER_130 : version === '1.4.1' ? HANDLER_141 : null)
    expect(assessActions(r)[2].approval).toBe('already-approved')
    expect(assessActions(r)[0].approval).toBe('pq-required')
    expect(c.requests.filter(q => q.method === 'eth_call').every(q => q.params.at(-1) === toHex(637))).toBe(true)
    const m = await read({ owners: [pq], approved: (_, h) => h === wrapped }, query)
    expect(m.approvalState?.message?.approved).toEqual([pq])
    expect(m.approvalState?.transaction?.approved).toEqual([])
  })

  it('keeps sender and stored approvals scoped to a single owner position and action', async () => {
    const { read } = fixture(version)
    const tx = { ...transaction, sender: key }
    const r = await read({ owners: [key, pq], threshold: 2, approved: (owner, h) => owner === key && h === hash }, { transaction: tx })
    expect(r.approvalState?.transaction).toMatchObject({ approved: [key], senderOwner: key, credited: [key], remaining: 1 })
    expect(assessActions(r)[0].approval).toBe('pq-required')
    expect(assessActions(r)[1].approval).toBe('unknown')
    const sent = await read({}, { transaction: tx })
    expect(assessActions(sent)[0].routes[1].approval).toBe('sender-dependent')
    const other = await read({}, { transaction })
    expect(other.approvalState?.transaction?.senderOwner).toBeNull()
    const saved = await read({ owners: [pq], approved: (_, h) => h === hash }, query)
    expect(walletActions(saved)[0].approval).toBe('already-approved')
    expect(walletActions(saved)[1].approval).toBe('unknown')
    const unread = await read({ owners: [pq], approved: () => { throw Error('provider') }, signed: () => { throw Error('provider') } }, query)
    expect(walletActions(unread)[0].unresolved).toContain('approval-unread')
    expect(walletActions(unread)[2].approval).toBe('unknown')
    expect(unread.approvalState?.message?.signed).toBeNull()
  })

  for (const pin of SAFE_4337) it('checks handler, enablement, guard and EntryPoint for module ' + pin.version, async () => {
    const { c, read } = fixture(version)
    const code = codes[pin.version as keyof typeof codes]
    const fallbackHandler = c.set(pin.address, { code: code.module as Hex })
    const modules = [fallbackHandler]
    c.set(pin.entryPoint, { code: code.entry as Hex })
    const disabled = await read({ fallbackHandler, signed: () => true }, query)
    if (version === '1.3.0') {
      const enabled = await read({ modules, fallbackHandler, signed: () => true }, query)
      expect(enabled.approvalState?.message).toBeNull()
      for (const action of assessActions(enabled).slice(2)) expect(action.state).toBe('unknown')
      return
    }
    expect(assessActions(disabled)[3].state).toBe('unavailable')
    expect(disabled.approvalState?.message?.sender).toBe(fallbackHandler)
    expect(assessActions(disabled)[2].approval).toBe('already-approved')
    expect(assessActions(await read({ modules }))[3].state).toBe('unavailable')
    const enabled = await read({ modules, fallbackHandler, guard })
    expect(assessActions(enabled)[3]).toMatchObject({ state: 'modeled', approval: 'classical-possible' })
    const guarded = await read({ modules, fallbackHandler, moduleGuard })
    expect(assessActions(guarded)[3].state).toBe(version === '1.5.0' ? 'unknown' : 'modeled')
    c.set(pin.entryPoint, { code: SOME_CODE })
    expect(assessActions(await read({ modules, fallbackHandler }))[3].routes[0].reason).toBe('entrypoint-unverified')
    c.set(pin.address, { code: SOME_CODE })
    expect(assessActions(await read({ modules, fallbackHandler }))[3].state).toBe('unknown')
  })
})

it('credits the 1.3.0 handler only as the caller for a wrapped message', async () => {
  const { read } = fixture('1.3.0')
  const r = await read({ owners: [HANDLER_130] }, query)
  expect(r.approvalState?.message).toMatchObject({ senderOwner: HANDLER_130, credited: [HANDLER_130] })
  expect(r.approvalState?.transaction?.credited).toEqual([])
})

it('distinguishes callback-only and unverified handlers on a 1.3.0 Safe', async () => {
  const { c, read } = fixture('1.3.0')
  const options = { fallbackHandler: CALLBACK_111, signed: () => true }
  const callback = await read(options, query)
  expect(callback.approvalState?.message).toBeNull()
  expect(assessActions(callback)[2].routes[0]).toMatchObject({ state: 'unavailable', reason: 'callback-only' })
  expect(assessActions(callback)[3].state).toBe('unavailable')
  expect(assessActions(callback)[0].state).toBe('modeled')
  c.set(CALLBACK_111, { code: SOME_CODE })
  expect(assessActions(await read(options, query))[2].state).toBe('unknown')
  const mixed = await read({ ...options, fallbackHandler: HANDLER_141 }, query)
  expect(mixed.approvalState?.message).toBeNull()
  expect(assessActions(mixed)[2].state).toBe('unknown')
})

it('preserves unsupported versions and partial module discovery', async () => {
  const { read } = fixture()
  expect(walletActions(await read({ v100: true })).every(a => a.state === 'unknown')).toBe(true)
  const r = await read({ owners: [pq], modules: [key, key] }, query)
  expect(walletActions(r)[0]).toMatchObject({ approval: 'unknown', unresolved: ['modules-incomplete'] })
  expect(walletActions(await read({ owners: [pq], threshold: 0 }))[0].state).toBe('unavailable')
})

it('matches getMessageHash(bytes) on both releases and both pinned 4337 handlers', () => {
  // Captured on Anvil at chain ID 31337 using the runtime fixtures and digest 0x…004d.
  expect(safeMessageHash(31337, safe, hash)).toBe('0xc98ce82a75eb42c1e42ab1c7f8e6c286906f8afe48d912ad31c5ba12b7d758d7')
})

it('does not apply configuration approvals to payments or ordinary approval state to a child', async () => {
  const { c, read } = fixture()
  const child = c.safe(addr('child'), { owners: [pq], threshold: 1, fallbackHandler: HANDLER_141 })
  const r = await read({ owners: [child], approved: () => true }, { transaction: { ...transaction, action: 'configuration' } })
  expect(walletActions(r)[1].approval).toBe('already-approved')
  expect(walletActions(r)[0].approval).toBe('unknown')
  expect(walletActions(r)[0].unresolved).toContain('nested-approvals')
  const owner = r.owners[0].facts
  expect(owner.kind === 'safe' && owner.report.approvalState).toBeUndefined()
})

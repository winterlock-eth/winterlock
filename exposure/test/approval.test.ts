import { concatHex, decodeFunctionData, encodeFunctionResult, getAddress, keccak256, sliceHex, toHex, zeroAddress, zeroHash, type Address, type Hex } from 'viem'
import { describe, expect, it } from 'vitest'
import manifest from '../../contracts/flat-owner.json'
import { approvalTrace, authorizationInventory, checkSafe, type CheckOptions } from '../src/lib'
import { FLAT_ABI } from '../src/lib/flat'
import { CALLBACK_111, FakeChain, HANDLER_130, HANDLER_141, SAFE_130, SAFE_150, SAFE_RUNTIME, SOME_CODE, addr } from './fake'
import codes from './vectors/flat-runtime.json'

const root = addr('team')
const branch = addr('branch')
const alice = addr('alice')
const bob = addr('bob')
const handler150 = getAddress('0x3efcbb83a4a7afcb4f68d501e2c2203a38be77f4')
const profile150 = { code: SAFE_RUNTIME.proxy150, singleton: SAFE_150, fallbackHandler: handler150 }
const profile130 = { code: SAFE_RUNTIME.proxy130, singleton: SAFE_130, fallbackHandler: HANDLER_130 }
const profile141 = { fallbackHandler: HANDLER_141 }
function fixture() {
  const c = new FakeChain(1)
  c.key(alice, 2)
  c.key(bob, 4)
  c.set(handler150, { code: SAFE_RUNTIME.handler150 })
  const read = (o: Partial<CheckOptions> = {}) => checkSafe(root, { client: c.client(), chainId: 1, service: null, ...o })
  return { c, read }
}

describe('fresh nested approval routes', () => {
  it.each([
    [profile130, profile130, '0x20c13b0b', 'supported'],
    [profile130, profile141, '0x20c13b0b', 'supported'],
    [profile130, profile150, '0x20c13b0b', 'incompatible'],
    [profile141, profile130, '0x20c13b0b', 'supported'],
    [profile150, profile130, '0x1626ba7e', 'supported'],
    [profile141, profile141, '0x20c13b0b', 'supported'],
    [profile141, profile150, '0x20c13b0b', 'incompatible'],
    [profile150, profile141, '0x1626ba7e', 'supported'],
    [profile150, profile150, '0x1626ba7e', 'supported'],
  ] as const)('checks the parent call against the child handler %#', async (parent, child, selector, status) => {
    const { c, read } = fixture()
    c.safe(root, { ...parent, owners: [alice, branch], threshold: 2 })
    c.safe(branch, { ...child, owners: [alice, bob], threshold: 1 })
    const r = await read()
    const trace = approvalTrace(r)
    expect(trace.routes[1]).toMatchObject({ selector, status, path: [branch] })
    if (status === 'supported') {
      expect(trace.routes[1].nested?.contractPayload).toBe(child === profile130 ? 'original-bytes'
        : child === profile141 ? 'safe-message-data' : 'safe-message-hash')
      expect(trace.routes[2]).toMatchObject({ path: [branch, alice], purpose: 'message' })
      expect(trace.shared).toMatchObject([{ kind: 'credential', paths: [[alice], [branch, alice]] }])
      expect(trace.singleCredentialQuorums).toEqual(['secp256k1/' + alice.toLowerCase()])
    } else {
      expect(trace.singleCredentialQuorums).toEqual([])
      // the child can still approve through its own transactions: its own verdict stands
      expect(r.owners[1].class).toBe('exposed')
      expect(authorizationInventory(r).ownerThreshold?.classicalAlone).toBe('yes')
    }
    expect(trace.independence).toBe('unproven')
  })

  it('checks the next selector after 1.3.0 forwards a 1.5.0 request', async () => {
    const { c, read } = fixture()
    const leaf = addr('leaf')
    c.safe(root, { ...profile150, owners: [branch], threshold: 1 })
    c.safe(branch, { ...profile130, owners: [leaf], threshold: 1 })
    c.safe(leaf, { ...profile150, owners: [alice], threshold: 1 })
    const trace = approvalTrace(await read())
    expect(trace.routes).toMatchObject([
      { selector: '0x1626ba7e', status: 'supported', nested: { contractPayload: 'original-bytes' } },
      { selector: '0x20c13b0b', status: 'incompatible', reason: 'handler-requires-bytes32' },
    ])
    expect(trace.singleCredentialQuorums).toEqual([])
  })

  it('does not count 1.3.0 children with a callback-only or untested handler pairing', async () => {
    const { c, read } = fixture()
    c.safe(root, { ...profile130, owners: [branch], threshold: 1 })
    for (const fallbackHandler of [CALLBACK_111, HANDLER_141]) {
      c.safe(branch, { ...profile130, fallbackHandler, owners: [alice], threshold: 1 })
      const trace = approvalTrace(await read())
      expect(trace.routes[0].reason).toBe(fallbackHandler === CALLBACK_111 ? 'callback-only' : 'unsupported-handler-pair')
      expect(trace.singleCredentialQuorums).toEqual([])
    }
  })

  it('a repeated signer cannot meet a second threshold alone', async () => {
    const { c, read } = fixture()
    c.safe(root, { owners: [alice, branch], threshold: 2 })
    c.safe(branch, { ...profile141, owners: [alice, bob], threshold: 2 })
    const trace = approvalTrace(await read())
    expect(trace.shared).toHaveLength(1)
    expect(trace.singleCredentialQuorums).toEqual([])
  })

  it('counts no signature route for a child with missing or unverified handler, whose exposed owner still exposes it', async () => {
    const { c, read } = fixture()
    c.safe(root, { owners: [branch], threshold: 1 })
    c.safe(branch, { owners: [alice], threshold: 1 })
    expect(approvalTrace(await read()).routes[0].reason).toBe('missing-handler')
    c.safe(branch, { ...profile141, owners: [alice], threshold: 1 })
    c.set(HANDLER_141, { code: SOME_CODE })
    const r = await read()
    expect(approvalTrace(r).routes[0].reason).toBe('unverified-handler')
    expect(approvalTrace(r).singleCredentialQuorums).toEqual([])
    expect(r.verdict.kind).toBe('exposed')
  })

  it('retains the unresolved edge for cycles, depth and scan limits', async () => {
    const { c, read } = fixture()
    c.safe(root, { ...profile141, owners: [branch], threshold: 1 })
    c.safe(branch, { ...profile141, owners: [root], threshold: 1 })
    for (const [options, reason] of [[{}, 'cycle'], [{ maxDepth: 0 }, 'depth'], [{ maxSafes: 1 }, 'safes-cap']] as const) {
      const t = approvalTrace(await read(options))
      expect(t.routes.at(-1)?.reason).toBe(reason)
      expect(t.singleCredentialQuorums).toEqual([])
    }
  })
})

describe('shared dependencies', () => {
  it('recognizes the same passkey in a shared signer and a dedicated signer without certifying their verifiers', async () => {
    const { c, read } = fixture()
    const shared = c.sharedSigner([root])
    const pk = c.passkey(addr('credential'), 5n, 6n)
    c.safe(root, { owners: [shared, pk], threshold: 2 })
    const t = approvalTrace(await read())
    expect(t.shared).toMatchObject([{ kind: 'credential', paths: [[shared], [pk]] }])
    expect(t.singleCredentialQuorums).toEqual([])
    c.sharedSigner([])
    expect(approvalTrace(await read()).shared).toEqual([])
  })

  it('separates shared delegation code from shared keys', async () => {
    const { c, read } = fixture()
    const delegate = addr('delegate')
    for (const a of [alice, bob]) c.set(a, { code: concatHex(['0xef0100', delegate]) })
    c.safe(root, { owners: [alice, bob], threshold: 2 })
    const t = approvalTrace(await read())
    expect(t.shared).toMatchObject([{ kind: 'delegate', id: delegate }])
    expect(t.singleCredentialQuorums).toEqual([])
  })

  it('separates shared verifier code, repeated credentials and unsupported verifiers', async () => {
    const { c, read } = fixture()
    const verifier = addr('verifier')
    const key = toHex(1, { size: 32 })
    c.standard(alice, { verifier, key })
    c.standard(bob, { verifier, key: toHex(2, { size: 32 }) })
    c.safe(root, { owners: [alice, bob], threshold: 2 })
    expect(approvalTrace(await read()).shared.map(d => d.kind)).toEqual(['verifier'])
    c.standard(bob, { verifier, key })
    expect(approvalTrace(await read()).singleCredentialQuorums).toEqual(['leanSphincs-f/' + keccak256(key)])
    c.set(verifier, { code: SOME_CODE })
    const unsupported = approvalTrace(await read())
    expect(unsupported.routes[0].reason).toBe('unsupported-verifier')
    expect(unsupported.singleCredentialQuorums).toEqual([])
  })
})

const member = getAddress(manifest.member.example.address)
const implementation = getAddress(manifest.contracts.FlatSafeOwner.address)
const profile = manifest.profiles.leanSphincsF
const verifier = getAddress(profile.dependency)
const material = toHex(37, { size: 32 })
function flat(c: FakeChain, rights: number, scope: Address, enabled = true, id = profile.id) {
  c.set(implementation, { code: codes.FlatSafeOwner as Hex })
  c.set(verifier, { code: codes.LeanSphincsFVerifier as Hex })
  c.set(member, {
    code: concatHex([manifest.member.runtimePrefix as Hex, manifest.member.example.material as Hex]),
    call(data) {
      const { functionName, args } = decodeFunctionData({ abi: FLAT_ABI, data })
      if (functionName === 'active') return encodeFunctionResult({ abi: FLAT_ABI, functionName, result: enabled })
      const manager = args[0] === 0n
      const found = manager || args[0] === 55n
      const key = { profile: id as Hex, material: manager ? toHex(99, { size: 32 }) : material,
        start: 0n, height: 0, rights: manager ? 3 : rights, scope: manager ? zeroAddress : scope }
      return encodeFunctionResult({ abi: FLAT_ABI, functionName, result: { key, stamp: found ? toHex(1, { size: 32 }) : zeroHash, era: 2n, epoch: 0n } })
    },
  })
}

describe('Winterlock flat members', () => {
  it('uses the active scoped row, distinguishes the manager and normalizes stateless key layout', async () => {
    const { c, read } = fixture()
    flat(c, 8, root)
    const key = concatHex([sliceHex(material, 16), sliceHex(material, 0, 16)])
    c.standard(alice, { key, verifier: addr('standard verifier') })
    c.safe(root, { owners: [member, alice], threshold: 2 })
    expect(approvalTrace(await read()).shared).toEqual([])
    const r = await read({ flatRows: [55n] })
    const t = approvalTrace(r)
    expect(t.shared).toMatchObject([{ kind: 'credential', paths: [[member], [alice]] }])
    expect(t.routes[0].dependencies.filter(d => d.kind === 'manager')).toHaveLength(1)
    expect(t.routes[0].flat).toMatchObject({ matched: true, complete: false })
    expect(t.routes[0].status).toBe('conditional')
    expect(t.singleCredentialQuorums).toEqual([])
    expect(r.owners[0].class).toBe('unknown')
    expect(JSON.stringify(t)).not.toContain(material)
    flat(c, 8, branch)
    expect(approvalTrace(await read({ flatRows: [55n] })).shared).toEqual([])
    await expect(read({ flatRows: [1n << 128n] })).rejects.toThrow('Invalid flat row hints')
  })

  it('requires message rights inside a nested Safe', async () => {
    const { c, read } = fixture()
    c.safe(root, { owners: [branch], threshold: 1 })
    c.safe(branch, { ...profile141, owners: [member], threshold: 1 })
    for (const rights of [8, 16]) {
      flat(c, rights, branch)
      const route = approvalTrace(await read({ flatRows: [55n] })).routes[1]
      expect(route.dependencies.some(d => d.kind === 'credential')).toBe(rights === 16)
    }
  })

  it('rejects unknown profiles, inactive rows, wrong verifier code, copied members and implementation substitutions', async () => {
    const { c, read } = fixture()
    c.safe(root, { owners: [member], threshold: 1 })
    const row = async () => approvalTrace(await read({ flatRows: [55n] })).routes[0].flat?.rows.at(-1)?.status
    flat(c, 8, root, true, zeroHash)
    expect(await row()).toBe('unsupported-profile')
    flat(c, 8, root, false)
    expect(await row()).toBe('inactive')
    flat(c, 8, root)
    c.set(verifier, { code: SOME_CODE })
    expect(await row()).toBe('unverified-verifier')
    c.set(implementation, { code: SOME_CODE })
    expect(approvalTrace(await read()).routes[0].flat).toMatchObject({ matched: false, rows: [] })
    c.set(bob, c.get(member))
    c.safe(root, { owners: [bob], threshold: 1 })
    expect(approvalTrace(await read()).routes[0].flat).toBeUndefined()
  })
})

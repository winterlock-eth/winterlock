// Standalone cross-language check using the app's viem dependency and fresh
// local Anvil instances. TestProfile is a symbolic oracle. Only public test keys and loopback RPCs.
import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { createRequire } from 'node:module'
import { readFileSync } from 'node:fs'
import { createInterface } from 'node:readline'

const require = createRequire(new URL('../../app/package.json', import.meta.url))
const { concatHex, createWalletClient, encodeDeployData, getContractAddress, http, keccak256,
  padHex, publicActions, stringToHex, toHex, zeroAddress, zeroHash } = require('viem')
function artifact(source, name) {
  return JSON.parse(readFileSync(new URL('../../contracts/out/' + source + '/' + name + '.json', import.meta.url)))
}
const lsf = artifact('LeanSphincsFVerifier.sol', 'LeanSphincsFVerifier')
const adapter = artifact('Profiles.sol', 'LeanSphincsProfile')
const vector = JSON.parse(readFileSync(new URL(
  '../../contracts/test/fixtures/leansphincs-f-core.json', import.meta.url))).vectors[0]
const oracle = artifact('FlatOwner.t.sol', 'TestProfile')
const member = artifact('FlatMember.sol', 'FlatMember')
const implementation = artifact('FlatSafeOwner.sol', 'FlatSafeOwner')
// A test-only owner with a genesis of its own, for the symbolic oracle.
const owner = artifact('DirectOwner.sol', 'DirectOwner')
const proxy = '0x4e59b44847b379578588920cA78FbF26c0B4956C'
const tag = text => keccak256(stringToHex(text))
// Every signed structure is static. Implement ABI word layout independently.
const word = x => padHex(typeof x === 'string' ? x : toHex(x), { size: 32 })
const hash = (...xs) => keccak256(concatHex(xs.map(word)))
const sig = (key, digest) => hash(key, digest, 0)
const fact = (role, profile) => hash(tag('Winterlock.fact.v1'), role, profile)
const admin = tag('test manager')
const laptop = tag('test laptop')
const row = 1n << 64n
// Statements that are not about expiry never expire. One check below uses a past deadline.
const D = 2n ** 64n - 1n
const signed = proof => ({ deadline: D, proof })

async function localChain(chainId, check) {
  const node = spawn('anvil', ['--host', '127.0.0.1', '--port', '0', '--chain-id', String(chainId)],
    { stdio: ['ignore', 'pipe', 'inherit'] })
  const output = createInterface({ input: node.stdout })
  try {
    for await (const line of output) {
      const match = /^Listening on 127\.0\.0\.1:(\d+)$/.exec(line)
      if (!match) continue
      const client = createWalletClient({ transport: http('http://127.0.0.1:' + match[1]), pollingInterval: 50 })
        .extend(publicActions)
      assert.equal(await client.getChainId(), chainId)
      return await check(client)
    }
    throw new Error('Anvil did not start')
  } finally {
    node.kill()
    output.close()
  }
}

async function branch(chainId, foreign) {
  return localChain(chainId, async client => {
    const [account] = await client.getAddresses()
    async function mined(tx) {
      const receipt = await client.waitForTransactionReceipt({ hash: await tx })
      assert.equal(receipt.status, 'success')
      return receipt
    }
    async function deploy(salt, bytecode, runtime) {
      const address = getContractAddress({ opcode: 'CREATE2', from: proxy, salt, bytecode })
      const receipt = await mined(client.sendTransaction({ chain: null, account, to: proxy, data: concatHex([salt, bytecode]) }))
      assert.equal(keccak256(await client.getCode({ address })), keccak256(runtime))
      return { address, receipt }
    }
    // Deploy the built-in profile at its pinned addresses, with the project's public Rust test vector.
    const dep = await deploy(tag('Winterlock.leansphincs-f-verifier.v1'), lsf.bytecode.object, lsf.deployedBytecode.object)
    const real = await deploy(tag('Winterlock.flat.lean-sphincs-f.v1'), adapter.bytecode.object, adapter.deployedBytecode.object)
    const material = concatHex([vector.pkRoot.slice(0, 34), vector.pkSeed.slice(0, 34)])
    const profileF = [real.address, keccak256(adapter.deployedBytecode.object), dep.address,
      keccak256(lsf.deployedBytecode.object), zeroHash, false]
    const realOwner = await deploy(tag('test real owner'), encodeDeployData({
      abi: owner.abi, bytecode: owner.bytecode.object, args: [profileF, material]
    }), owner.deployedBytecode.object)
    assert.equal(await client.readContract({ address: realOwner.address, abi: owner.abi,
      functionName: 'active', args: [hash(tag('Winterlock.profile.v1'), ...profileF)] }), true)
    assert.equal(await client.readContract({ address: real.address, abi: adapter.abi,
      functionName: 'verify', args: [dep.address, zeroHash, material, vector.message, 0n, 0, vector.sig] }), true)
    // The shared implementation has no genesis. A member's runtime is the proxy and its key.
    const code = await deploy(tag('test implementation'), implementation.bytecode.object, implementation.deployedBytecode.object)
    assert.equal((await client.readContract({ address: code.address, abi: implementation.abi,
      functionName: 'rowAt', args: [0n] })).stamp, zeroHash)
    const runtime = concatHex(['0x363d3d373d3d3d363d73', code.address, '0x5af43d82803e903d91602b57fd5bf3', material])
    const shared = await deploy(tag('test member'), encodeDeployData({
      abi: member.abi, bytecode: member.bytecode.object, args: [code.address, material]
    }), runtime)
    const rowAt = address => client.readContract({ address, abi: owner.abi, functionName: 'rowAt', args: [0n] })
    const memberRoot = await rowAt(shared.address)
    assert.equal(memberRoot.key.material, material)
    assert.notEqual(memberRoot.stamp, (await rowAt(realOwner.address)).stamp)
    if (foreign) {
      assert.equal(realOwner.address, foreign.realAddress)
      assert.equal(shared.address, foreign.member)
    }
    console.log('Chain', chainId, 'member deployment gas', shared.receipt.gasUsed)
    console.log('Chain', chainId, 'direct leanSPHINCS-f owner gas', realOwner.receipt.gasUsed)
    // The test oracle allows us to exercise independent signed ABI encodings.
    const test = await deploy(tag('test verifier'), oracle.bytecode.object, oracle.deployedBytecode.object)
    const descriptor = [test.address, keccak256(oracle.deployedBytecode.object), zeroAddress, zeroHash, zeroHash, false]
    const profile = hash(tag('Winterlock.profile.v1'), ...descriptor)
    const creation = encodeDeployData({ abi: owner.abi, bytecode: owner.bytecode.object, args: [descriptor, admin] })
    const { address, receipt } = await deploy(tag('test owner'), creation, owner.deployedBytecode.object)
    const call = (functionName, ...args) => ({ address, abi: owner.abi, functionName, args })
    const read = (...args) => client.readContract(call(...args))
    const write = (...args) => mined(client.writeContract({ account, chain: null, ...call(...args) }))
    const plan = hash(1, 0, profile, admin)
    const domain = hash(tag('Winterlock.flat.v1'), chainId, address, plan)
    function install(target, key, parent, authority, acceptance, eraDomain = domain) {
      const group = hash(tag('Winterlock.write.v1'), zeroHash, 0, 0, target, ...key)
      const context = hash(eraDomain, target, group, 0, 1)
      return hash(tag('Winterlock.registration.v1'), parent, context, authority, acceptance)
    }
    const root = install(0, [profile, admin, zeroAddress, 0, 0, 3], zeroHash, fact(0,profile), zeroHash)
    assert.equal((await read('rowAt', 0)).stamp, root)
    const next = [profile, laptop, account, 0, 0, 30]
    const body = hash(row, zeroHash, 0, 0, ...next, D)
    const grant = hash(domain, 1, 0, root, body)
    const possession = hash(domain, 2, 0, root, body)
    assert.equal(await read('editDigest', 0, row, next, false, D), grant)
    assert.equal(await read('editDigest', 0, row, next, true, D), possession)
    // The deadline is signed and checked: a statement for the past second cannot land.
    const { timestamp } = await client.getBlock()
    const past = timestamp - 1n
    const pastBody = hash(row, zeroHash, 0, 0, ...next, past)
    await assert.rejects(client.simulateContract({ account, ...call('edit', 0, row, next,
      { deadline: past, proof: sig(admin, hash(domain, 1, 0, root, pastBody)) },
      sig(laptop, hash(domain, 2, 0, root, pastBody)), 0) }), /Expired/)
    const args = [0, row, next, signed(sig(admin, grant)), sig(laptop, possession), 0]
    if (foreign) {
      assert.equal(address, foreign.address)
      assert.notEqual(root, foreign.root)
      await assert.rejects(client.simulateContract({ account, ...call('edit', ...foreign.args) }), /InvalidProof/)
    }
    const edit = await write('edit', ...args)
    const stamp = install(row, next, root, fact(1,profile), fact(2,profile))
    assert.equal((await read('rowAt', row)).stamp, stamp)
    const vote = [row, account, tag('transaction'), false, 9n, 0]
    assert.equal(await read('approvalDigest', vote), hash(domain, 6, row, stamp, hash(...vote)))
    const successor = [7n, 0n, profile, tag('successor')]
    const head = await read('head', 0)
    const reset = hash(head.digest, head.epoch, head.writes, ...successor, D)
    const release = hash(domain, 4, 0, root, reset)
    const acceptance = hash(domain, 5, 0, root, reset)
    await write('reset', 0, successor, signed(sig(admin, release)), signed(sig(successor[3], acceptance)))
    assert.equal((await read('rowAt', row)).stamp, zeroHash)
    assert.equal(await read('planHash'), hash(...successor))

    // Install a dedicated recovery profile, then lose the manager. Reconstruct
    // the complete path through the recovery row to the replacement manager.
    const currentDomain = hash(tag('Winterlock.flat.v1'), chainId, address, hash(...successor))
    const manager = install(0, [profile, successor[3], zeroAddress, 0, 0, 3], root,
      fact(3, profile), fact(4, profile), currentDomain)
    assert.equal((await read('rowAt', 0)).stamp, manager)
    const recoveryDescriptor = [...descriptor]
    recoveryDescriptor[4] = tag('test recovery profile')
    const recoveryProfile = hash(tag('Winterlock.profile.v1'), ...recoveryDescriptor)
    const admit = hash(currentDomain, 0, 0, manager, hash(recoveryProfile, true, D))
    await write('configure', 0, recoveryDescriptor, true, signed(sig(successor[3], admit)), 0)
    const guardians = tag('test recovery key')
    const key = [recoveryProfile, guardians, zeroAddress, 0, 0, 32]
    const enroll = hash(row, zeroHash, 0, 0, ...key, D)
    await write('edit', 0, row, key, signed(sig(successor[3], hash(currentDomain, 1, 0, manager, enroll))),
      sig(guardians, hash(currentDomain, 2, 0, manager, enroll)), 0)
    const guardianStamp = install(row, key, manager, fact(1, profile), fact(2, recoveryProfile), currentDomain)
    assert.equal((await read('rowAt', row)).stamp, guardianStamp)
    const recovered = [8n, 0n, profile, tag('fresh manager')]
    const group = hash(tag('Winterlock.write.v1'), zeroHash, 0, 0, row, ...key)
    const recover = hash(group, 0, 1, ...recovered, D)
    const recoveryArgs = [row, recovered, signed(sig(guardians, hash(currentDomain, 4, row, guardianStamp, recover))),
      signed(sig(recovered[3], hash(currentDomain, 5, row, guardianStamp, recover)))]
    if (foreign) {
      await assert.rejects(client.simulateContract({ account, ...call('reset', ...foreign.recoveryArgs) }), /InvalidProof/)
    }
    await write('reset', ...recoveryArgs)
    const finalDomain = hash(tag('Winterlock.flat.v1'), chainId, address, hash(...recovered))
    const finalStamp = install(0, [profile, recovered[3], zeroAddress, 0, 0, 3], guardianStamp,
      fact(3, recoveryProfile), fact(4, profile), finalDomain)
    assert.equal((await read('rowAt', 0)).stamp, finalStamp)
    assert.equal((await read('rowAt', row)).stamp, zeroHash)
    assert.equal(await read('active', recoveryProfile), false)
    console.log('Chain', chainId, 'owner', address, 'deployment gas', receipt.gasUsed, 'symbolic grant gas', edit.gasUsed)
    return { address, root, args, recoveryArgs, realAddress: realOwner.address, member: shared.address }
  })
}
const first = await branch(31337)
const second = await branch(31338, first)
await branch(31337, second)
console.log('Both local chains passed the independent wire checks.')

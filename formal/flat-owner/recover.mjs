// Real leanSPHINCS-f approvals on two disposable networks. A single recovery
// key isolates the owner's permission checks from guardian aggregation.
import assert from 'node:assert/strict'
import { appendFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { startFlatLocal } from '../../app/scripts/flat-local.mjs'
import { evidence, fact, journal, stamped } from './receipts.mjs'
import init, * as core from '../../app/src/wasm/core.js'

const require = createRequire(new URL('../../app/package.json', import.meta.url))
const { concatHex, encodeAbiParameters, getContractAddress, hexToBytes, keccak256,
  parseAbiParameters, toHex, zeroAddress, zeroHash } = require('viem')
const abi = JSON.parse(readFileSync(new URL('../../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json', import.meta.url))).abi
await init({ module_or_path: readFileSync(new URL('../../app/src/wasm/core_bg.wasm', import.meta.url)) })
const bytes = (types, args) => hexToBytes(encodeAbiParameters(parseAbiParameters(types), args))
const row = 1n << 64n
const editTypes = 'uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64'
// A release signed ahead of time may stay valid for long; these statements never expire.
const D = 2n ** 64n - 1n
const signed = proof => ({ deadline: D, proof })
const dir = mkdtempSync(join(tmpdir(), 'winterlock-recover-'))
const nodes = []
const keys = []

// One log per actual key across both networks. These fixed seeds and
// temporary files are only for local tests.
function signer(label) {
  const derivation = 'erc8499:5e3b94f9487900962002d7daa7b3310e799a78e3:direct'
  const key = core.FlatManagerKey.from_seed_versioned(new Uint8Array(16).fill(label), derivation)
  keys.push(key)
  const path = join(dir, String(label))
  writeFileSync(path, '', { flag: 'wx', mode: 0o600 })
  const records = () => new Uint8Array(readFileSync(path))
  return {
    material: toHex(key.public_key()),
    async sign(ctx, op, body, expected) {
      const digest = core.flat_operation_digest(ctx, op, body)
      assert.equal(toHex(digest), await expected)
      assert.equal(core.stateless_step(records(), digest), 1)
      assert.throws(() => key.flat_sign_operation(ctx, op, body, records()), /record it first/)
      appendFileSync(path, digest, { flush: true })
      return toHex(key.flat_sign_operation(ctx, op, body, records()))
    }
  }
}

async function enroll(chain, manager, recovery, successor) {
  const local = await startFlatLocal(0, chain)
  nodes.push(local.proc)
  const { client, account, manifest, deployer } = local
  const payer = { account, chain: null }
  const code = concatHex([manifest.member.initCodePrefix, manager.material])
  const address = getContractAddress({ opcode: 'CREATE2', from: deployer, salt: manifest.member.salt, bytecode: code })
  const mine = async pending => {
    const receipt = await client.waitForTransactionReceipt({ hash: await pending })
    assert.equal(receipt.status, 'success')
    return stamped(client, receipt)
  }
  const creation = await mine(client.sendTransaction({ ...payer, to: deployer, data: concatHex([manifest.member.salt, code]) }))
  assert.equal(await client.getCode({ address }), concatHex([manifest.member.runtimePrefix, manager.material]))
  const call = (functionName, ...args) => ({ address, abi, functionName, args })
  const read = (...args) => client.readContract(call(...args))
  const write = (...args) => mine(client.writeContract({ ...payer, ...call(...args) }))
  const simulate = (...args) => client.simulateContract({ ...payer, ...call(...args) })
  const context = async id => bytes('uint64,address,bytes32,uint128,bytes32',
    [BigInt(chain), address, await read('planHash'), id, (await read('rowAt', id)).stamp])
  const root = await context(0n)
  const { leanSphincsF, d6 } = manifest.profiles
  const logs = journal(chain, address)
  const bootstrap = logs.begin(creation, [1n, 0n, leanSphincsF.id, manager.material])
  assert.equal(bootstrap.stamp, (await read('rowAt', 0n)).stamp)
  const key = [leanSphincsF.id, recovery.material, zeroAddress, 0n, 0, 32]
  const next = [2n, 0n, leanSphincsF.id, successor.material]
  const head = async () => {
    const h = await read('head', row >> 64n)
    return [h.digest, h.epoch, h.writes]
  }
  async function edit(remove) {
    const target = remove ? [zeroHash, zeroHash, zeroAddress, 0n, 0, 0] : key
    const body = bytes(editTypes, [row, ...await head(), ...target, D])
    const grant = await manager.sign(root, 1, body, read('editDigest', 0n, row, target, false, D))
    const possession = remove ? '0x' : await recovery.sign(root, 2, body, read('editDigest', 0n, row, key, true, D))
    const receipt = await write('edit', 0n, row, target, signed(grant), possession, 0n)
    if (remove) return logs.clear(receipt, row)
    const link = logs.install(receipt, row, target, bootstrap.stamp, fact(1, leanSphincsF.id), fact(2, leanSphincsF.id))
    assert.equal(link.stamp, (await read('rowAt', row)).stamp)
    return link
  }
  let guardian = await edit(false)
  const installed = await read('rowAt', row)
  assert.equal(installed.key.rights, 32)
  assert.equal(installed.key.material, recovery.material)
  const enable = bytes('bytes32,bool,uint64', [d6.id, true, D])
  const admission = await recovery.sign(await context(row), 0, enable, read('configureDigest', row, d6.id, true, D))
  await assert.rejects(simulate('configure', row, d6, true, signed(admission), 0n), /NoManager/)
  const oldManagerApproval = await manager.sign(root, 0, enable, read('configureDigest', 0n, d6.id, true, D))
  const prepare = async () => {
    const ctx = await context(row)
    const body = bytes('bytes32,uint64,uint64,uint64,uint128,bytes32,bytes32,uint64', [...await head(), ...next, D])
    const release = await recovery.sign(ctx, 4, body, read('resetDigest', row, next, false, D))
    const accept = await successor.sign(ctx, 5, body, read('resetDigest', row, next, true, D))
    return [row, next, signed(release), signed(accept)]
  }
  let approvals = await prepare()
  if (chain === 31338) {
    // Deletion and reinstallation preserve the public key but change the
    // registration. A previously signed local release must stay stale.
    await edit(true)
    assert.equal((await read('rowAt', row)).stamp, zeroHash)
    await assert.rejects(simulate('reset', ...approvals), /NoManager/)
    guardian = await edit(false)
    assert.notEqual((await read('rowAt', row)).stamp, installed.stamp)
    await assert.rejects(simulate('reset', ...approvals), /InvalidProof/)
    approvals = await prepare()
  }
  return {
    address, approvals, read, simulate,
    async recover() {
      const reset = logs.begin(await write('reset', ...approvals), next, guardian.stamp, leanSphincsF.id)
      const now = await read('rowAt', 0n)
      assert.equal(now.stamp, reset.stamp)
      evidence([bootstrap, guardian, reset], now.stamp, await read('historyRoot', 0n))
      assert.equal(now.key.material, successor.material)
      assert.equal(now.key.rights, 3)
      assert.equal((await read('rowAt', row)).stamp, zeroHash)
      await assert.rejects(simulate('reset', ...approvals), /NoManager/)
      await assert.rejects(simulate('configure', 0n, d6, true, signed(oldManagerApproval), 0n), /InvalidProof/)
      const proof = await successor.sign(await context(0n), 0, enable, read('configureDigest', 0n, d6.id, true, D))
      logs.configure(await write('configure', 0n, d6, true, signed(proof), 0n), d6.id)
      assert.equal(await read('active', d6.id), true)
    }
  }
}

try {
  const manager = signer(1)
  const recovery = signer(2)
  const successor = signer(3)
  const a = await enroll(31337, manager, recovery, successor)
  const b = await enroll(31338, manager, recovery, successor)
  assert.equal(a.address, b.address)
  assert.equal(await a.read('planHash'), await b.read('planHash'))
  for (const [here, other] of [[a, b], [b, a]]) {
    const [id, plan, release, accept] = here.approvals
    await assert.rejects(here.simulate('reset', id, plan, other.approvals[2], accept), /InvalidProof/)
    await assert.rejects(here.simulate('reset', id, plan, release, other.approvals[3]), /InvalidProof/)
    await assert.rejects(here.simulate('reset', id, plan, release, signed('0x')), /InvalidProof/)
  }
  await a.recover()
  assert.equal(await b.read('era'), 1n)
  assert.notEqual(await a.read('planHash'), await b.read('planHash'))
  await b.recover()
  assert.equal(await a.read('planHash'), await b.read('planHash'))
  assert.notEqual((await a.read('rowAt', 0n)).stamp, (await b.read('rowAt', 0n)).stamp)
  console.log('FlatMember recovery passed on 31337 and 31338. Both networks required local consent and kept the same address.')
} finally {
  for (const proc of nodes) proc.kill()
  for (const key of keys) key.free()
  rmSync(dir, { recursive: true, force: true })
}

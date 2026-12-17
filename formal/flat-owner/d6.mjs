// Disposable test keys. One writer appends and reads back each reservation.
import assert from 'node:assert/strict'
import { randomBytes } from 'node:crypto'
import { appendFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { startFlatLocal } from '../../app/scripts/flat-local.mjs'
import { evidence, fact, journal, stamped } from './receipts.mjs'
import init, * as core from '../../app/src/wasm/core.js'

const require = createRequire(new URL('../../app/package.json', import.meta.url))
const { concatHex, encodeAbiParameters, encodeFunctionData, encodePacked, getContractAddress,
  hexToBytes, keccak256, numberToBytes, padHex, parseAbiParameters, toFunctionSelector, toHex, zeroAddress, zeroHash } = require('viem')
const bytes = (types, args) => hexToBytes(encodeAbiParameters(parseAbiParameters(types), args))
// The Safe bubbles the member's custom error through execTransaction.
const reverted = signature => error => error.cause?.signature === toFunctionSelector(signature)
const artifact = path => JSON.parse(readFileSync(new URL('../../contracts/' + path, import.meta.url))).abi
const ownerAbi = artifact('out/FlatSafeOwner.sol/FlatSafeOwner.json')
const safeBuild = 'lib/safe-smart-account-v1.4.1/build/forge-out/'
const safeAbi = artifact(safeBuild + 'SafeL2.sol/SafeL2.json')
const factoryAbi = artifact(safeBuild + 'SafeProxyFactory.sol/SafeProxyFactory.json')
await init({ module_or_path: readFileSync(new URL('../../app/src/wasm/core_bg.wasm', import.meta.url)) })

function log(path) {
  writeFileSync(path, new Uint8Array(), { flag: 'wx', mode: 0o600 })
  return {
    read: () => new Uint8Array(readFileSync(path)),
    record: data => appendFileSync(path, data, { flush: true })
  }
}

// The local Android lab supplies only the manager public key. Keep fixture
// keys out of deployment and payment construction so it installs no host signer.
export async function deployD6Safe({ client, account, manifest, deployer, factory, singleton, fallbackHandler }, managerKey) {
  const chain = BigInt(await client.getChainId())
  const payer = { account, chain: null }
  async function mine(pending) {
    const receipt = await client.waitForTransactionReceipt({ hash: await pending })
    assert.equal(receipt.status, 'success')
    return stamped(client, receipt)
  }
  const initCode = concatHex([manifest.member.initCodePrefix, managerKey])
  const owner = getContractAddress({ opcode: 'CREATE2', from: deployer, salt: manifest.member.salt, bytecode: initCode })
  const creation = await mine(client.sendTransaction({ ...payer, to: deployer, data: concatHex([manifest.member.salt, initCode]) }))
  assert.equal(await client.getCode({ address: owner }), concatHex([manifest.member.runtimePrefix, managerKey]))

  // Simulate the exact factory call to obtain the local proxy address.
  const initializer = encodeFunctionData({ abi: safeAbi, functionName: 'setup',
    args: [[owner], 1n, zeroAddress, '0x', fallbackHandler, zeroAddress, 0n, zeroAddress] })
  const setup = { ...payer, address: factory, abi: factoryAbi, functionName: 'createProxyWithNonce',
    args: [singleton, initializer, 1n] }
  const { result: safe } = await client.simulateContract(setup)
  await mine(client.writeContract(setup))
  const safeRead = (functionName, ...args) => client.readContract({ address: safe, abi: safeAbi, functionName, args })
  assert.deepEqual(await safeRead('getOwners'), [owner])
  await mine(client.sendTransaction({ ...payer, to: safe, value: 100n }))

  const member = { address: owner, abi: ownerAbi }
  const read = (functionName, ...args) => client.readContract({ ...member, functionName, args })
  const write = (functionName, ...args) => mine(client.writeContract({ ...payer, ...member, functionName, args }))
  const context = async row => bytes('uint64,address,bytes32,uint128,bytes32',
    [chain, owner, await read('planHash'), row, (await read('rowAt', row)).stamp])
  const recipient = '0x0000000000000000000000000000000000000777'
  function payment(value, nonce, to = recipient) {
    const args = [to, value, '0x', 0, 0n, 0n, 0n, zeroAddress, zeroAddress]
    const tx = hexToBytes(encodePacked(
      ['address', 'uint256', 'uint8', 'uint256', 'uint256', 'uint256', 'address', 'address', 'uint256', 'bytes'],
      [to, value, 0, 0n, 0n, 0n, zeroAddress, zeroAddress, nonce, '0x']))
    const execution = envelope => {
      const signature = concatHex([padHex(owner, { size: 32 }), toHex(65, { size: 32 }), '0x00',
        toHex(envelope.length, { size: 32 }), toHex(envelope)])
      return { ...payer, address: safe, abi: safeAbi, functionName: 'execTransaction', args: [...args, signature] }
    }
    return { args, tx, execution }
  }
  return { chain, owner, safe, creation, member, payer, read, write, context, mine, safeRead, recipient, payment }
}

async function check(local, dir, offline) {
  const { client, manifest } = local
  const path = 'erc8499:95080db7ff9030871dd8de2291bcab4810577681:slip44:60'
  const manager = core.FlatManagerKey.from_seed_versioned(new Uint8Array(16).fill(0x55), path)
  const deviceSeed = new Uint8Array(32).fill(0x44)
  const builder = core.KeyBuilder.device(deviceSeed)
  builder.step(builder.total())
  const device = builder.finish()
  const { chain, owner, safe, creation, member, payer, read, write, context, mine, safeRead, recipient, payment: buildPayment } =
    await deployD6Safe(local, toHex(manager.public_key()))
  const managerLog = log(join(dir, 'manager'))
  const deviceLog = log(join(dir, 'device'))
  // Statements signed and sent at once may land within the next hour of chain time.
  const deadline = (await client.getBlock()).timestamp + 3600n
  const signed = proof => ({ deadline, proof })
  const sign = async (key, records, ctx, op, body, expected) => {
    const digest = core.flat_operation_digest(ctx, op, body)
    assert.equal(toHex(digest), await expected)
    assert.equal(core.stateless_step(records.read(), digest), 1)
    records.record(digest)
    return toHex(key.flat_sign_operation(ctx, op, body, records.read()))
  }
  const edit = async (row, key) => {
    const head = await read('head', row >> 64n)
    return bytes('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64',
      [row, head.digest, head.epoch, head.writes, ...key, deadline])
  }
  const { leanSphincsF, d6 } = manifest.profiles
  const logs = journal(chain, owner)
  const bootstrap = logs.begin(creation, [1n, 0n, leanSphincsF.id, toHex(manager.public_key())])
  assert.equal(bootstrap.stamp, (await read('rowAt', 0n)).stamp)
  const root = await context(0n)
  const configure = await sign(manager, managerLog, root, 0, bytes('bytes32,bool,uint64', [d6.id, true, deadline]),
    read('configureDigest', 0n, d6.id, true, deadline))
  logs.configure(await write('configure', 0n, d6, true, signed(configure), 0n), d6.id)

  // A scoped device with ISSUE and TX grants its own sibling tree.
  const issuer = 1n << 64n
  const target = issuer + 1n
  const deviceKey = [leanSphincsF.id, toHex(device.public_key()), safe, 0n, 0, 4 | 8]
  const grantBody = await edit(issuer, deviceKey)
  const grant = await sign(manager, managerLog, root, 1, grantBody, read('editDigest', 0n, issuer, deviceKey, false, deadline))
  const possession = await sign(device, deviceLog, root, 2, grantBody, read('editDigest', 0n, issuer, deviceKey, true, deadline))
  // The survivor is unsigned. Change only this hint to reach the final
  // manager check after _install, then mine the reverting transaction.
  const bad = { ...payer, ...member, functionName: 'edit', args: [0n, issuer, deviceKey, signed(grant), possession, issuer] }
  await assert.rejects(client.simulateContract(bad), /NoManager/)
  const beforeEdit = await read('head', issuer >> 64n)
  const failed = await client.waitForTransactionReceipt({ hash: await client.writeContract({ ...bad, gas: 12_000_000n }) })
  assert.equal(failed.status, 'reverted')
  assert.deepEqual(failed.logs, [])
  assert.deepEqual(await read('head', issuer >> 64n), beforeEdit)
  assert.equal((await read('rowAt', issuer)).stamp, zeroHash)
  const grantReceipt = await write('edit', 0n, issuer, deviceKey, signed(grant), possession, 0n)
  const registered = logs.install(grantReceipt, issuer, deviceKey, bootstrap.stamp,
    fact(1, leanSphincsF.id), fact(2, leanSphincsF.id))
  assert.equal(registered.stamp, (await read('rowAt', issuer)).stamp)
  const issuerCtx = await context(issuer)
  const safeBytes = hexToBytes(safe)
  const start = await safeRead('nonce')
  const salt = randomBytes(32)
  const height = 2
  let cache, material
  if (offline) {
    material = offline.create(dir)
  } else {
    const tree = core.TreeBuilder.flat(deviceSeed, issuerCtx, numberToBytes(target, { size: 16 }), safeBytes, start, salt, height, path)
    tree.step(tree.total())
    cache = tree.finish()
    material = toHex(core.flat_tree_material(cache))
  }
  const treeKey = [d6.id, material, safe, start, height, 8]
  const issue = await sign(device, deviceLog, issuerCtx, 1, await edit(target, treeKey),
    read('editDigest', issuer, target, treeKey, false, deadline))
  const issueReceipt = await write('edit', issuer, target, treeKey, signed(issue), '0x', 0n)
  const installed = logs.install(issueReceipt, target, treeKey, registered.stamp, fact(1, leanSphincsF.id), zeroHash)
  const stamp = (await read('rowAt', target)).stamp
  assert.equal(installed.stamp, stamp)
  const historyRoot = await read('historyRoot', target)
  const history = evidence([bootstrap, registered, installed], stamp, historyRoot)
  // Preview against the real guard. This fixture does not install it on the Safe.
  const guard = JSON.parse(readFileSync(new URL(
    '../../contracts/out/FlatTransactionGuard.sol/FlatTransactionGuard.json', import.meta.url)))
  const allowed = [fact(0, leanSphincsF.id), fact(1, leanSphincsF.id), fact(2, leanSphincsF.id), fact(5, d6.id)]
  const { contractAddress } = await mine(client.deployContract({
    ...payer, abi: guard.abi, bytecode: guard.bytecode.object, args: [safe, manifest.member.runtimePrefixKeccak256, 3n, allowed],
  }))
  const preview = data => client.readContract({ address: contractAddress, abi: guard.abi,
    functionName: 'preview', args: [d6.id, historyRoot, data] })
  assert.equal(await preview(history), true)
  assert.equal(await preview(concatHex([bootstrap.opening, installed.opening])), false)
  assert.equal(await preview(concatHex([registered.opening, bootstrap.opening, installed.opening])), false)
  const altered = hexToBytes(history)
  altered[127] ^= 1 // change just the bootstrap time
  assert.equal(await preview(toHex(altered)), false)
  const live = await context(target)
  const uses = log(join(dir, 'leaves'))
  function payment(value, nonce = start, to = recipient) {
    const { args, tx, execution } = buildPayment(value, nonce, to)
    const use = () => core.flat_tree_use(live, safeBytes, start, cache, tx, uses.read())
    const sign = () => core.flat_sign_tree(deviceSeed, issuerCtx, live, safeBytes, start, salt, cache, tx, uses.read(), path)
    const reserve = async which => {
      const pending = use()
      assert.equal(pending[0], 0)
      assert.equal(BigInt(toHex(pending.slice(1, 9))), (nonce - start) * 2n + BigInt(which))
      const txHash = await safeRead('getTransactionHash', ...args, nonce)
      const digest = await read('approvalDigest', [target, safe, txHash, false, nonce, which])
      assert.equal(toHex(pending.slice(9)), digest)
      uses.record(pending.slice(1))
      assert.equal(use()[0], 1)
    }
    return { use, sign, execution, reserve, tx }
  }

  if (offline) {
    manager.free()
    device.free()
    assert.equal(start, 0n)
    assert.equal(chain, 31337n)
    assert.equal((await read('rowAt', target)).key.material, material)
    return offline.exercise({ dir, live: toHex(live), safe, recipient, payment, client, safeRead, mine })
  }
  const first = payment(1n)
  const replacement = payment(2n)
  assert.throws(first.sign, /record this typed approval/)
  await first.reserve(0)
  const original = first.sign()
  assert.deepEqual(first.sign(), original)
  assert.throws(replacement.sign, /record this typed approval/)
  await replacement.reserve(1)
  const second = replacement.sign()
  assert.throws(payment(3n).use, /both leaves already used/)
  assert.throws(payment(3n).sign, /both leaves already used/)
  assert.deepEqual(first.sign(), original)
  assert.equal(uses.read().length, 2 * 40)
  // Simulate execution because Safe advances its nonce before invoking ERC-1271.
  // Both alternatives can pass but only one can commit.
  assert.equal((await client.simulateContract(first.execution(original))).result, true)
  assert.equal((await client.simulateContract(replacement.execution(second))).result, true)
  const before = await client.getBalance({ address: recipient })
  await mine(client.writeContract(replacement.execution(second)))
  assert.equal(await safeRead('nonce'), start + 1n)
  assert.equal(await client.getBalance({ address: recipient }), before + 2n)
  await assert.rejects(client.simulateContract(first.execution(original)), reverted('InvalidProof()'))
  // At the next nonce the same tree is still live. The whole device group
  // is retired before execution. This revocation does not consume the Safe nonce.
  const next = payment(3n, start + 1n)
  await next.reserve(0)
  const pending = next.execution(next.sign())
  assert.equal((await client.simulateContract(pending)).result, true)
  const group = issuer >> 64n
  const head = await read('head', group)
  const revoke = await sign(manager, managerLog, root, 3, bytes('uint64,uint64,uint64', [group, head.epoch, deadline]),
    read('retireDigest', 0n, group, deadline))
  logs.retire(await write('retireGroup', 0n, group, signed(revoke), 0n), group)
  assert.equal((await read('rowAt', issuer)).stamp, zeroHash)
  assert.equal((await read('rowAt', target)).stamp, zeroHash)
  await assert.rejects(client.simulateContract(pending), reverted('Forbidden()'))
  assert.equal(await safeRead('nonce'), start + 1n)
  assert.throws(payment(4n, start + 2n).use, /nonce outside this tree/)
  // Retire the unused profile and rotate the manager in place. The
  // predecessor for a self-rotation is the stamp before the write.
  const ban = await sign(manager, managerLog, root, 0, bytes('bytes32,bool,uint64', [d6.id, false, deadline]),
    read('configureDigest', 0n, d6.id, false, deadline))
  logs.configure(await write('configure', 0n, d6, false, signed(ban), 0n), d6.id, false)
  const successor = core.FlatManagerKey.from_seed_versioned(new Uint8Array(16).fill(0x66), path)
  const successorKey = [leanSphincsF.id, toHex(successor.public_key()), zeroAddress, 0n, 0, 3]
  const rotation = await edit(0n, successorKey)
  const release = await sign(manager, managerLog, root, 1, rotation, read('editDigest', 0n, 0n, successorKey, false, deadline))
  const accept = await sign(successor, log(join(dir, 'successor')), root, 2, rotation,
    read('editDigest', 0n, 0n, successorKey, true, deadline))
  const rotated = logs.install(await write('edit', 0n, 0n, successorKey, signed(release), accept, 0n), 0n, successorKey,
    bootstrap.stamp, fact(1, leanSphincsF.id), fact(2, leanSphincsF.id))
  const now = await read('rowAt', 0n)
  assert.equal(now.stamp, rotated.stamp)
  assert.equal(now.key.material, successorKey[1])
  evidence([bootstrap, rotated], now.stamp, await read('historyRoot', 0n))
  successor.free()
  console.log('Checked member receipt order, rollback, registration replay, guard preview and manager rotation.')
  manager.free()
  device.free()
  console.log('FlatMember D6 passed on Safe 1.4.1. Missing reservations and a third payment were refused. Only the replacement executed. Group retirement blocked the next payment.')
}

// The default exercise signs in WASM. A host test can instead supply an
// independent public tree commitment and receive the live enrollment.
export async function rehearseD6(offline) {
  const dir = mkdtempSync(join(tmpdir(), 'winterlock-d6-'))
  let local
  try {
    local = await startFlatLocal()
    return await check(local, dir, offline)
  } finally {
    local?.proc.kill()
    rmSync(dir, { recursive: true, force: true })
  }
}

if (import.meta.main) await rehearseD6()

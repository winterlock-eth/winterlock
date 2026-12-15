// Disposable test keys. One writer appends and reads back each reservation.
import assert from 'node:assert/strict'
import { randomBytes } from 'node:crypto'
import { appendFileSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { startFlatLocal } from '../../app/scripts/flat-local.mjs'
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

async function check({ client, account, manifest, deployer, factory, singleton, fallbackHandler }, dir, offline) {
  const chain = BigInt(await client.getChainId())
  const payer = { account, chain: null }
  async function mine(pending) {
    const receipt = await client.waitForTransactionReceipt({ hash: await pending })
    assert.equal(receipt.status, 'success')
  }
  const path = 'erc8499:95080db7ff9030871dd8de2291bcab4810577681:slip44:60'
  const manager = core.FlatManagerKey.from_seed_versioned(new Uint8Array(16).fill(0x55), path)
  const deviceSeed = new Uint8Array(32).fill(0x44)
  const builder = core.KeyBuilder.device(deviceSeed)
  builder.step(builder.total())
  const device = builder.finish()
  const initCode = concatHex([manifest.member.initCodePrefix, toHex(manager.public_key())])
  const owner = getContractAddress({ opcode: 'CREATE2', from: deployer, salt: manifest.member.salt, bytecode: initCode })
  await mine(client.sendTransaction({ ...payer, to: deployer, data: concatHex([manifest.member.salt, initCode]) }))
  assert.equal(keccak256(await client.getCode({ address: owner })), manifest.member.runtimeKeccak256)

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
  const managerLog = log(join(dir, 'manager'))
  const deviceLog = log(join(dir, 'device'))
  const sign = async (key, records, ctx, op, body, expected) => {
    const digest = core.flat_operation_digest(ctx, op, body)
    assert.equal(toHex(digest), await expected)
    assert.equal(core.stateless_step(records.read(), digest), 1)
    records.record(digest)
    return toHex(key.flat_sign_operation(ctx, op, body, records.read()))
  }
  const edit = async (row, key) => {
    const head = await read('head', row >> 64n)
    return bytes('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8',
      [row, head.digest, head.epoch, head.writes, ...key])
  }
  const { leanSphincsF, d6 } = manifest.profiles
  const root = await context(0n)
  const configure = await sign(manager, managerLog, root, 0, bytes('bytes32,bool', [d6.id, true]),
    read('configureDigest', 0n, d6.id, true))
  await write('configure', 0n, d6, true, configure, 0n)

  // A scoped device with ISSUE and TX grants its own sibling tree.
  const issuer = 1n << 64n
  const target = issuer + 1n
  const deviceKey = [leanSphincsF.id, toHex(device.public_key()), safe, 0n, 0, 4 | 8]
  const grantBody = await edit(issuer, deviceKey)
  const grant = await sign(manager, managerLog, root, 1, grantBody, read('editDigest', 0n, issuer, deviceKey, false))
  const possession = await sign(device, deviceLog, root, 2, grantBody, read('editDigest', 0n, issuer, deviceKey, true))
  await write('edit', 0n, issuer, deviceKey, grant, possession, 0n)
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
    read('editDigest', issuer, target, treeKey, false))
  await write('edit', issuer, target, treeKey, issue, '0x', 0n)
  const live = await context(target)
  const recipient = '0x0000000000000000000000000000000000000777'
  const uses = log(join(dir, 'leaves'))
  function payment(value, nonce = start, to = recipient) {
    const args = [to, value, '0x', 0, 0n, 0n, 0n, zeroAddress, zeroAddress]
    const tx = hexToBytes(encodePacked(
      ['address', 'uint256', 'uint8', 'uint256', 'uint256', 'uint256', 'address', 'address', 'uint256', 'bytes'],
      [to, value, 0, 0n, 0n, 0n, zeroAddress, zeroAddress, nonce, '0x']))
    const use = () => core.flat_tree_use(live, safeBytes, start, cache, tx, uses.read())
    const sign = () => core.flat_sign_tree(deviceSeed, issuerCtx, live, safeBytes, start, salt, cache, tx, uses.read(), path)
    const execution = envelope => {
      const signature = concatHex([padHex(owner, { size: 32 }), toHex(65, { size: 32 }), '0x00',
        toHex(envelope.length, { size: 32 }), toHex(envelope)])
      return { ...payer, address: safe, abi: safeAbi, functionName: 'execTransaction', args: [...args, signature] }
    }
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
  const revoke = await sign(manager, managerLog, root, 3, bytes('uint64,uint64', [group, head.epoch]),
    read('retireDigest', 0n, group))
  await write('retireGroup', 0n, group, revoke, 0n)
  assert.equal((await read('rowAt', issuer)).stamp, zeroHash)
  assert.equal((await read('rowAt', target)).stamp, zeroHash)
  await assert.rejects(client.simulateContract(pending), reverted('Forbidden()'))
  assert.equal(await safeRead('nonce'), start + 1n)
  assert.throws(payment(4n, start + 2n).use, /nonce outside this tree/)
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

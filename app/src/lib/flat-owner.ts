// Flat v1 wallet for a fresh local Safe. A reusable scoped credential can sign
// transactions and messages. The manager only authorizes its installation.
import {
  type Address, type Hex, type TransactionReceipt, bytesToHex, concatHex, createWalletClient,
  encodeAbiParameters, encodeFunctionData, getAddress, getContractAddress, hexToBytes,
  http, keccak256, parseAbi, parseAbiItem, parseAbiParameters, parseEventLogs, publicActions, toHex,
  zeroAddress, zeroHash,
} from 'viem'
import manifest from '../../../contracts/flat-owner.json'
import { get, remove, setting, writeStrict } from './db'
import { EMPTY_HEAD, flatBootstrap } from './flat-bootstrap'
import { type FlatQuote, type RelayIdentity, deliverFlat, flatRelayUrl, flatTxJson, sponsorFlat, withFlatRefund } from './flat-relay'
import { type Core, recordStatelessThen } from './keylog'
import { type Sealed, assertUnlocked, keyOf, openRecord } from './sealed'
import { MULTISEND, SAFE_ABI, type SafeTx, contractSignature, encodeForCore, execCalldata, fromService, mostPaid } from './safe'
import { SAFE_141, creationAddress, initializer, soloCreation } from './solo'

const OWNER_ABI = parseAbi([
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'struct Row { Key key; bytes32 stamp; uint64 era; uint64 epoch; }',
  'struct Head { bytes32 digest; uint64 epoch; uint64 writes; }',
  'event Written(uint128 indexed row, bytes32 indexed stamp, Key key)',
  'function planHash() view returns (bytes32)',
  'function active(bytes32) view returns (bool)',
  'function rowAt(uint128) view returns (Row)',
  'function head(uint64) view returns (Head)',
  'function editDigest(uint128,uint128,Key,bool) view returns (bytes32)',
  'function edit(uint128,uint128,Key,bytes,bytes,uint128)',
])
const FACTORY_ABI = parseAbi([
  'event ProxyCreation(address indexed proxy,address singleton)',
  'function proxyCreationCode() pure returns (bytes)',
  'function createProxyWithNonce(address,bytes,uint256) returns (address)',
])
const MESSAGE_ABI = parseAbi(['function isValidSignature(bytes32 hash, bytes signature) view returns (bytes4)'])

const profile = manifest.profiles.leanSphincsF.id as Hex
const deployer = getAddress(manifest.deployer)
const SETTING = 'flat-owner.v1'
const PAYMENT = 'flat-payment.v1'
const DEVICE = 1n << 64n // First row of a group independent of the manager
const RIGHTS = 8 | 16

export function flatMember(material: Hex) {
  if (!/^0x[0-9a-f]{64}$/i.test(material) || material === zeroHash) throw new Error('Invalid flat manager key.')
  const salt = manifest.member.salt as Hex
  const bytecode = concatHex([manifest.member.initCodePrefix as Hex, material])
  const owner = getContractAddress({ opcode: 'CREATE2', from: deployer, salt, bytecode })
  return { owner, data: concatHex([salt, bytecode]) }
}

interface Device {
  publicKey: Hex
  seed: Hex
  keptLeaves: Hex
}

interface Keys extends Device {
  manager: Hex
  managerSeed: Hex
  chain: number
  pending?: { device: Device; registration: Hex; head: Hex }
}

type Env = { db: IDBDatabase; core: Core }

export interface FlatAccount {
  owner: Address
  safe: Address
  nonce: bigint
  balance: bigint
  registration: Hex
}

const stepNone = (_label: string) => {}

/** A local gas sponsor sends the exact bytes that passed simulation. No
 * signer key is exported to the RPC. Never call this adapter on public chains. */
export async function connectFlat(url: string = import.meta.env.VITE_FLAT_RPC || 'http://127.0.0.1:8545') {
  const endpoint = new URL(url)
  if (endpoint.hostname !== '127.0.0.1' || endpoint.protocol !== 'http:') throw new Error('Expected local Anvil.')
  const client = createWalletClient({ transport: http(url, { retryCount: 0, fetchOptions: { redirect: 'error' } }), pollingInterval: 100, cacheTime: 0 }).extend(publicActions)
  const chain = await client.getChainId()
  if (![31337, 31338].includes(chain) || !/^anvil/i.test(await client.transport.request({ method: 'web3_clientVersion' }))) throw new Error('Expected a local Anvil chain.')
  const relayer = flatRelayUrl()
  const account = relayer ? zeroAddress : (await client.getAddresses())[0]
  if (!account) throw new Error('No local gas payer.')
  const send = async (to: Address, data: Hex, value = 0n) => {
    if (relayer || flatRelayUrl()) throw new Error('Direct sends are disabled when using a relayer.')
    if (await client.getChainId() !== chain) throw new Error('The active chain changed.')
    const hash = await client.sendTransaction({ chain: null, account, to, data, value })
    const receipt = await client.waitForTransactionReceipt({ hash })
    if (receipt.status !== 'success') throw new Error('Local transaction reverted.')
    return receipt
  }
  return { chain, client, account, send, relayer }
}

type Local = Awaited<ReturnType<typeof connectFlat>>

async function checkedCode(local: Local, address: Address, expected: string) {
  const code = await local.client.getCode({ address })
  if (!code || keccak256(code) !== expected) throw new Error(`Unexpected flat contract code at ${address}.`)
}

async function addresses(local: Local, manager: Hex) {
  const { client } = local
  if (await client.getChainId() !== local.chain) throw new Error('The active chain changed.')
  const contracts = manifest.contracts
  await Promise.all([
    checkedCode(local, deployer, manifest.deployerRuntimeKeccak256),
    ...[contracts.FlatSafeOwner, contracts.LeanSphincsProfile, contracts.LeanSphincsFVerifier]
      .map(c => checkedCode(local, getAddress(c.address), c.runtimeKeccak256)),
  ])
  const { owner, data } = flatMember(manager)
  const creation = soloCreation(owner)
  // Local Safe builds include their own compiler metadata in CREATE2.
  const code = await client.readContract({ address: SAFE_141.factory, abi: FACTORY_ABI, functionName: 'proxyCreationCode' })
  return { owner, data, creation, safe: creationAddress(creation, code) }
}

async function stored(db: IDBDatabase) {
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  const keys = await setting<Keys>(db, SETTING)
  if (!keys) throw new Error('Create a flat wallet first.')
  return keys
}

function deviceKey(k: Keys) {
  return { publicKey: hexToBytes(k.publicKey), seed: hexToBytes(k.seed), keptLeaves: hexToBytes(k.keptLeaves) }
}

function context(chain: number, owner: Address, plan: Hex, row: bigint, stamp: Hex) {
  return hexToBytes(encodeAbiParameters(parseAbiParameters('uint64,address,bytes32,uint128,bytes32'), [BigInt(chain), owner, plan, row, stamp]))
}

async function readMember(local: Local, owner: Address, manager: Hex, blockNumber: bigint) {
  const { client, chain } = local
  await checkedCode(local, owner, manifest.member.runtimeKeccak256)
  const member = { address: owner, abi: OWNER_ABI, blockNumber }
  const [plan, active, root, row] = await Promise.all([
    client.readContract({ ...member, functionName: 'planHash' }),
    client.readContract({ ...member, functionName: 'active', args: [profile] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [0n] }),
    client.readContract({ ...member, functionName: 'rowAt', args: [DEVICE] }),
  ])
  const bootstrap = flatBootstrap(chain, owner, profile, manager)
  if (!active || plan !== bootstrap.plan || root.key.material !== manager || root.key.profile !== profile ||
      root.key.rights !== 3 || root.stamp !== bootstrap.stamp) throw new Error('The flat manager or verifier changed.')
  return { member, row, plan }
}

async function readSafe(local: Local, safe: Address, owner: Address, blockNumber: bigint) {
  const { client } = local
  const wallet = { address: safe, abi: SAFE_ABI, blockNumber }
  const [owners, threshold, nonce, balance] = await Promise.all([
    client.readContract({ ...wallet, functionName: 'getOwners' }),
    client.readContract({ ...wallet, functionName: 'getThreshold' }),
    client.readContract({ ...wallet, functionName: 'nonce' }),
    client.getBalance({ address: safe, blockNumber }),
  ])
  if (owners.length !== 1 || owners[0] !== owner || threshold !== 1n) throw new Error('The Safe owner or threshold changed.')
  return { nonce, balance }
}

async function live(local: Local, k: Keys) {
  if (k.chain !== local.chain) throw new Error('This test profile belongs to a different local chain.')
  const { owner, safe } = await addresses(local, k.manager)
  const blockNumber = await local.client.getBlockNumber()
  const [{ row, plan }, wallet] = await Promise.all([
    readMember(local, owner, k.manager, blockNumber), readSafe(local, safe, owner, blockNumber),
  ])
  const state: FlatAccount = { owner, safe, ...wallet, registration: row.stamp }
  return { state, row, ctx: context(local.chain, owner, plan, DEVICE, row.stamp) }
}

async function signingState(local: Local, k: Keys) {
  if (k.pending) throw new Error('Open the local wallet again to finish device replacement.')
  const { row, state, ctx } = await live(local, k)
  if (row.stamp === zeroHash || row.key.profile !== profile || row.key.material !== k.publicKey || row.key.rights !== RIGHTS || row.key.scope !== state.safe)
    throw new Error('This device is no longer authorized for this Safe.')
  return { state, ctx }
}

export async function readFlat(env: Env, local: Local) {
  return (await signingState(local, await stored(env.db))).state
}

/** Persist both local test keys before deployment. An interrupted enrollment
 * resumes from the live rows. Never recreate a revoked or retired grant. */
export function setupFlat(env: Env, manager: Core, local: Local, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => enroll(env, manager, local, step))
}

/** A manager replaces the row in one edit. Persist the fresh secret and the
 * reviewed registration first so a lost receipt can be reconciled on reopen. */
export function replaceFlatDevice(env: Env, manager: Core, local: Local, reviewed: FlatAccount, step = stepNone) {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => enroll(env, manager, local, step, reviewed))
}

async function newDevice(core: Core): Promise<Device> {
  const seed = crypto.getRandomValues(new Uint8Array(32))
  const device = await core.call<{ publicKey: Uint8Array; keptLeaves: Uint8Array }>('newDeviceKey', { seed })
  return { publicKey: bytesToHex(device.publicKey), seed: bytesToHex(seed), keptLeaves: bytesToHex(device.keptLeaves) }
}

async function enroll(env: Env, manager: Core, local: Local, step: typeof stepNone, reviewed?: FlatAccount) {
  const { db, core } = env
  const { client, chain, send } = local
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  let keys = await setting<Keys>(db, SETTING)
  if (!keys) {
    if (reviewed) throw new Error('Open your local wallet first.')
    step('Creating and encrypting the manager and device keys')
    const managerSeed = crypto.getRandomValues(new Uint8Array(16))
    await manager.call('fromAdminSeed', { seed: managerSeed })
    const material = await manager.call<Uint8Array>('flatManagerKey')
    const value: Keys = {
      manager: bytesToHex(material), managerSeed: bytesToHex(managerSeed), chain, ...await newDevice(core),
    }
    await writeStrict(db, 'settings', [{ key: SETTING, value }], 'add')
    keys = await stored(db)
  } else {
    if (keys.chain !== chain) throw new Error('This test profile belongs to a different local chain.')
    await manager.call('fromAdminSeed', { seed: hexToBytes(keys.managerSeed) })
    if (bytesToHex(await manager.call<Uint8Array>('flatManagerKey')) !== keys.manager) throw new Error('The saved manager key does not match.')
  }
  const initial = keys
  step('Checking the local deployment')
  const { owner, safe, creation, data } = await addresses(local, initial.manager)
  const replacing = !!(reviewed || initial.pending)
  if (replacing) await requireNoPayment(db)
  const { relayer } = local
  if (relayer !== flatRelayUrl()) throw new Error('The configured relayer changed.')
  const [ownerCode, safeCode] = await Promise.all([client.getCode({ address: owner }), client.getCode({ address: safe })])
  if (replacing && (!ownerCode || !safeCode)) throw new Error('The previous owner or Safe is missing.')
  if (!relayer && !ownerCode) {
    step('Deploying the flat owner')
    await send(deployer, data)
  }
  if (!relayer && !safeCode) {
    step('Creating a single-owner Safe')
    const call = encodeFunctionData({
      abi: FACTORY_ABI, functionName: 'createProxyWithNonce',
      args: [creation.singleton, initializer(creation), BigInt(creation.saltNonce)],
    })
    await send(SAFE_141.factory, call)
  }

  // The sponsor may deploy either or both contracts in the same transaction
  // as the edit. Validate every part that exists before signing anything.
  const block = await client.getBlockNumber()
  const existing = ownerCode || !relayer ? await readMember(local, owner, initial.manager, block) : undefined
  const hasSafe = !!safeCode || !relayer
  if (hasSafe) await readSafe(local, safe, owner, block)
  const registration = existing?.row.stamp ?? zeroHash
  if (reviewed && (reviewed.owner !== owner || reviewed.safe !== safe || reviewed.registration !== registration))
    throw new Error('The device registration changed. Open the wallet again.')
  if (!replacing && registration !== zeroHash && hasSafe) return readFlat(env, local)
  const bootstrap = flatBootstrap(chain, owner, profile, initial.manager)
  const ctx = context(chain, owner, bootstrap.plan, 0n, bootstrap.stamp)
  // A grant can predate Safe creation. Only repeat its already consumed
  // original proofs in that case, never sign another live edit for repair.
  const repairSafe = !hasSafe && registration !== zeroHash
  const head = existing && !repairSafe
    ? await client.readContract({ ...existing.member, functionName: 'head', args: [1n] }) : EMPTY_HEAD
  let pending = initial.pending
  const activate = async (device: Device) => {
    const value = { ...initial, ...device, pending: undefined }
    await signingState(local, value)
    assertUnlocked(db)
    if (!keyOf(db)) throw new Error('Unlock the wallet first.')
    await writeStrict(db, 'settings', [{ key: SETTING, value }])
    await core.call('forgetKeys')
    return readFlat(env, local)
  }
  if (replacing) {
    if (!existing) throw new Error('Missing previous owner.')
    const { row } = existing
    if (pending && row.key.material === pending.device.publicKey) return activate(pending.device)
    if (pending && (pending.registration !== registration || pending.head !== head.digest))
      throw new Error('The device group changed during replacement.')
    if (registration === zeroHash || row.key.material !== initial.publicKey ||
        row.key.scope !== safe || row.key.profile !== profile || row.key.rights !== RIGHTS)
      throw new Error('The old device is no longer authorized.')
    if (!pending) {
      step('Encrypting the replacement device key')
      pending = { device: await newDevice(core), registration, head: head.digest }
      assertUnlocked(db)
      if (!keyOf(db)) throw new Error('Unlock the wallet first.')
      await writeStrict(db, 'settings', [{ key: SETTING, value: { ...initial, pending } }])
    }
  } else if (head.writes !== 0n || head.epoch !== 0n || head.digest !== zeroHash) {
    throw new Error('The device group was changed or retired. Refusing to restore it.')
  }
  const k = pending ? { ...initial, ...pending.device } : initial
  step('Granting payment and message rights for this Safe')
  const next = { profile, material: k.publicKey, scope: safe, start: 0n, height: 0, rights: RIGHTS }
  const stamp = bootstrap.grantStamp(DEVICE, head, next)
  if (repairSafe && registration !== stamp) throw new Error('The preexisting grant does not match this wallet.')
  const body = hexToBytes(encodeAbiParameters(
    parseAbiParameters('uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8'),
    [DEVICE, head.digest, head.epoch, head.writes, profile, next.material, safe, next.start, next.height, next.rights],
  ))
  async function proof(possession: boolean) {
    const intent = { ctx, body, op: possession ? 2 : 1 }
    const digest = await core.call<Uint8Array>('flatOperationDigest', intent)
    if (existing && !repairSafe) {
      const onchain = await client.readContract({ ...existing.member, functionName: 'editDigest', args: [0n, DEVICE, next, possession] })
      if (onchain !== bytesToHex(digest)) throw new Error('The flat owner disagrees with the grant digest.')
    }
    return recordStatelessThen(
      db, core, { kind: 'flat', signer: possession ? 'device' : 'member', publicKey: possession ? k.publicKey : k.manager }, digest,
      { kind: possession ? 'flat-possession' : 'flat-grant', chain, detail: safe },
      records => possession
        ? core.call<Uint8Array>('flatSignPossession', { ...deviceKey(k), ...intent, records })
        : manager.call<Uint8Array>('flatSignGrant', { ...intent, records }),
    )
  }
  const grant = bytesToHex(await proof(false))
  const possession = bytesToHex(await proof(true))
  if (relayer) {
    step('Requesting sponsored setup from the local relayer')
    const hash = await sponsorFlat(relayer, { chainId: chain, owner, safe, manager: k.manager, device: k.publicKey, grant, possession })
    if (hash) {
      const receipt = await client.getTransactionReceipt({ hash })
      if (receipt.status !== 'success' || receipt.transactionHash !== hash || receipt.to?.toLowerCase() !== MULTISEND.address.toLowerCase())
        throw new Error('Unexpected sponsored setup receipt.')
      if (repairSafe) {
        const created = parseEventLogs({ abi: FACTORY_ABI, eventName: 'ProxyCreation', logs: receipt.logs })
        if (!created.some(l => getAddress(l.address) === SAFE_141.factory && l.args.proxy === safe && l.args.singleton === creation.singleton))
          throw new Error('No matching Safe creation receipt.')
      } else {
        const events = parseEventLogs({ abi: OWNER_ABI, eventName: 'Written', logs: receipt.logs })
        if (!events.some(l => getAddress(l.address) === owner && l.args.row === DEVICE && l.args.stamp === stamp))
          throw new Error('No matching device registration receipt.')
      }
    }
  } else {
    await send(owner, encodeFunctionData({ abi: OWNER_ABI, functionName: 'edit', args: [0n, DEVICE, next, grant, possession, 0n] }))
  }
  if ((await live(local, k)).state.registration !== stamp) throw new Error('The expected device registration is missing.')
  return pending ? activate(pending.device) : readFlat(env, local)
}

async function vote(env: Env, k: Keys, chain: number, safe: Address, ctx: Uint8Array, message: boolean, payload: Uint8Array) {
  const intent = { ctx, safe: hexToBytes(safe), message, payload }
  const digest = await env.core.call<Uint8Array>('flatVoteDigest', intent)
  return recordStatelessThen(
    env.db, env.core, { kind: 'flat', signer: 'device', publicKey: k.publicKey }, digest,
    { kind: message ? 'message' : 'flat-payment', chain, detail: safe },
    records => env.core.call<Uint8Array>('flatSignVote', { ...deviceKey(k), ...intent, records }),
  )
}

/** Sign a bytes32 EIP-1271 message, checked by the Safe's fallback handler. */
export async function flatMessage(env: Env, local: Local, hash: Hex) {
  if (!/^0x[0-9a-f]{64}$/i.test(hash)) throw new Error('Expected a 32-byte message hash.')
  const k = await stored(env.db)
  const { state: { owner, safe }, ctx } = await signingState(local, k)
  const signature = contractSignature(owner, await vote(env, k, local.chain, safe, ctx, true, hexToBytes(hash)))
  const magic = await local.client.readContract({ address: safe, abi: MESSAGE_ABI, functionName: 'isValidSignature', args: [hash, signature] })
  if (magic !== '0x1626ba7e') throw new Error('The Safe rejected the message signature.')
  return signature
}

interface PendingPayment extends RelayIdentity {
  safeTx: ReturnType<typeof flatTxJson>
  signatures: Hex
  block: string
}

async function requireNoPayment(db: IDBDatabase) {
  if (await get(db, 'settings', PAYMENT)) throw new Error('Check the pending payment first.')
}

async function pendingPayment(db: IDBDatabase, local: Local) {
  assertUnlocked(db)
  if (!keyOf(db)) throw new Error('Unlock the wallet first.')
  const raw = await get<{ key: string; sealed?: Sealed; value?: PendingPayment }>(db, 'settings', PAYMENT)
  if (!raw) return
  if (!raw.sealed || 'value' in raw) throw new Error('Invalid pending payment seal.')
  const { value } = await openRecord(db, 'settings', raw)
  if (!value || value.chain !== local.chain) throw new Error('The saved payment belongs to a different chain.')
  return value
}

export async function readPendingFlat(env: Env, local: Local) {
  const saved = await pendingPayment(env.db, local)
  if (!saved) return
  const tx = fromService(saved.safeTx)
  return { to: tx.to, value: tx.value, nonce: tx.nonce, hash: saved.hash, total: mostPaid(tx) }
}

/** Enrollment, replacement, payment and recovery share this profile's lock.
 * A second tab cannot replace an outstanding signature or its registration. */
export async function flatPayment(env: Env, local: Local, intent: SafeTx, step = stepNone, quote?: FlatQuote): Promise<TransactionReceipt> {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => submitPayment(env, local, intent, step, quote))
}

async function submitPayment(env: Env, local: Local, intent: SafeTx, step: typeof stepNone, quote?: FlatQuote) {
  await requireNoPayment(env.db)
  const { client, chain } = local
  const k = await stored(env.db)
  const { state: { owner, safe, nonce, balance, registration }, ctx } = await signingState(local, k)
  if (nonce !== intent.nonce) throw new Error('The Safe nonce changed. Review the payment again.')
  const to = getAddress(intent.to)
  if (to === zeroAddress || to === owner || to === safe || intent.operation || intent.data !== '0x' || intent.value <= 0n ||
      intent.safeTxGas || intent.baseGas || intent.gasPrice || intent.gasToken !== zeroAddress || intent.refundReceiver !== zeroAddress)
    throw new Error('Only a direct local ETH payment with optional relayer terms is supported.')
  if (local.relayer !== quote?.url || flatRelayUrl() !== quote?.url || (quote && (quote.chain !== chain || quote.safe !== safe || quote.registration !== registration)))
    throw new Error('The relayer or wallet changed. Review the payment again.')
  const tx = quote ? withFlatRefund(intent, quote) : intent
  if (quote && mostPaid(tx) !== quote.total) throw new Error('The reviewed refund changed.')
  if (tx.value + mostPaid(tx) > balance) throw new Error('Insufficient local Safe balance.')
  const payload = encodeForCore(tx)
  const hash = bytesToHex(await env.core.call<Uint8Array>('safeTxHash', { chain, safe: hexToBytes(safe), tx: payload }))
  const onchain = await client.readContract({
    address: safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
    args: [tx.to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, nonce],
  })
  if (quote && hash !== quote.hash) throw new Error('The quoted payment hash does not match the reviewed fields.')
  if (hash !== onchain) throw new Error('The Safe disagrees with the payment hash.')
  step('Signing the payment')
  const envelope = await vote(env, k, chain, safe, ctx, false, payload)
  const signatures = contractSignature(owner, envelope)
  const data = execCalldata(tx, signatures)
  step('Simulating the complete Safe transaction')
  await simulatePayment(local, safe, data)
  if (!quote) {
    step('Sending the simulated transaction')
    const receipt = await local.send(safe, data)
    checkSuccess(receipt, safe, hash, 0n)
    return receipt
  }
  // The sealed copy is durable before *any* hand-in. Read it back before
  // sending so the first POST and every recovery use identical signed bytes.
  const value: PendingPayment = {
    url: quote.url, chain, safe, hash, registration, signatures,
    safeTx: flatTxJson(tx), block: String(await client.getBlockNumber()),
  }
  await writeStrict(env.db, 'settings', [{ key: PAYMENT, value }], 'add')
  return finishPayment(env, local, step, false)
}

async function simulatePayment(local: Local, safe: Address, data: Hex) {
  const { client, account, relayer } = local
  const result = await client.call({ to: safe, data, account, gasPrice: relayer ? await client.getGasPrice() : undefined })
  if (result.data !== toHex(1, { size: 32 })) throw new Error('Safe simulation failed.')
}

function checkSuccess(receipt: TransactionReceipt, safe: Address, hash: Hex, payment: bigint) {
  const success = parseEventLogs({ abi: SAFE_ABI, eventName: 'ExecutionSuccess', logs: receipt.logs })
  if (!success.some(log => getAddress(log.address) === safe && log.args.txHash === hash && log.args.payment === payment))
    throw new Error('No matching Safe payment receipt.')
}

/** No key signs during recovery. If status disappeared after execution, the
 * indexed event identifies the transaction, checked in full below. */
export async function resumeFlatPayment(env: Env, local: Local, step = stepNone): Promise<TransactionReceipt> {
  return navigator.locks.request(SETTING, { mode: 'exclusive' }, () => finishPayment(env, local, step, true))
}

async function finishPayment(env: Env, local: Local, step: typeof stepNone, resume: boolean) {
  const saved = await pendingPayment(env.db, local)
  if (!saved) throw new Error('No pending payment.')
  const { safe, hash, signatures } = saved
  const { client } = local
  if (saved.url !== local.relayer || await client.getChainId() !== saved.chain) throw new Error('The relayer or chain changed.')
  const tx = fromService(saved.safeTx)
  const data = execCalldata(tx, signatures)
  const recover = async (missing: boolean) => {
    const state = await readFlat(env, local)
    if (state.safe !== safe) throw new Error('The pending payment belongs to another Safe.')
    if (state.nonce > tx.nonce) {
      const fromBlock = BigInt(saved.block)
      const toBlock = await client.getBlockNumber()
      if (fromBlock <= toBlock && toBlock - fromBlock < 1024n) {
        const logs = await client.getLogs({
          address: safe, event: parseAbiItem('event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)'),
          args: { txHash: hash }, fromBlock, toBlock, strict: true,
        })
        if (logs.length === 1) return { hash: logs[0].transactionHash, payment: logs[0].args.payment }
      }
      throw new Error('The Safe nonce advanced without a matching recent receipt. The payment remains pending.')
    }
    if (!missing) return
    if (state.nonce !== tx.nonce || state.registration !== saved.registration || tx.value + mostPaid(tx) > state.balance)
      throw new Error('The Safe or registration changed. The payment remains pending.')
    step('Simulating the saved payment before resubmission')
    await simulatePayment(local, safe, data)
    assertUnlocked(env.db)
  }

  step(resume ? 'Checking the saved payment' : 'Sending the signed transaction through the local relayer')
  const included = await deliverFlat(saved, tx, signatures, resume ? recover : undefined)
  step('Checking the relayer receipt on Anvil')
  const sent = await client.getTransaction({ hash: included.hash })
  const receipt = await client.getTransactionReceipt({ hash: included.hash })
  if (receipt.status !== 'success' || receipt.transactionHash !== included.hash || sent.to?.toLowerCase() !== safe.toLowerCase() ||
      sent.value !== 0n || sent.input !== data) throw new Error('The relayer transaction does not match the signed payment.')
  checkSuccess(receipt, safe, hash, included.payment)
  await remove(env.db, 'settings', PAYMENT)
  return receipt
}

// One encrypted profile, one immutable request per payment nonce and a separate
// cancellation. Reopening never signs or broadcasts. A retry uses the same bytes.
import { type Address, type Hex, hexToBytes, toHex } from 'viem'
import { assertWalletProfile } from './browser-profile'
import { commitPhoneProfile, get, setting } from './db'
import { EVM } from './derivation'
import { type Env, type Local, FLAT_VAULT_LOCK, simulatePayment } from './flat-owner'
import { consumedNonce } from './flat-receipt'
import { checkTransferTarget, reviewTransfer } from './flat-transfer'
import { buildFlatTree, signFlatTree } from './flat-tree'
import { type Pairing, PHONE_ROW, checkPhoneGrant, installPhoneGrant, pairing, phoneAddresses, phoneSetup } from './phone-pair'
import { PHONE_PROFILE, type Sealed, keyOf } from './sealed'
import { SAFE_ABI, type SafeTx, cancelTx, contractSignature, encodeForCore, execCalldata, safeTx } from './safe'

type Pending = {
  to: Address
  wei: string
  nonce: string
  block: string
  cancel: boolean
  proof?: Hex
}
type Last = { status: 'paid' | 'cancelled' | 'other'; transaction: Hex }
interface Profile {
  id: string
  manager: Hex
  safe: Address
  material: Hex
  device?: { seed: Hex; publicKey: Hex; deviceDerivation: typeof EVM; chain: 31337 }
  paired: boolean
  pending?: Pending
  last?: Last
}
export type PhoneView = {
  id: string
  pair: Pairing
  wallet?: Awaited<ReturnType<typeof checkPhoneGrant>>
  pending?: Omit<Pending, 'proof' | 'block'> & { signed: boolean; request: string }
  last?: Last
}

type Action =
  | { kind: 'open' }
  | { kind: 'start'; setup: Uint8Array }
  | { kind: 'pair'; id: string; reply: Uint8Array }
  | { kind: 'prepare'; id: string; to: string; amount: string; nonce: bigint }
  | { kind: 'cancel' | 'send' | 'sign' | 'fund'; id: string }
  | { kind: 'receive'; id: string; reply: Uint8Array }

function payment(p: Pending, safe: Address) {
  const nonce = BigInt(p.nonce)
  return p.cancel ? cancelTx(safe, nonce) : safeTx({ to: p.to, value: BigInt(p.wei), nonce })
}

export function phonePaymentRequest(pair: Pairing, tx: SafeTx) {
  return ['WLF1', 'T', pair.key.material.slice(2), toHex(pair.live).slice(2), pair.safe.slice(2),
    String(tx.nonce), toHex(encodeForCore(tx)).slice(2)].join(':').toUpperCase()
}

async function start(env: Env, local: Local, setup: Uint8Array) {
  const { cold, manager, material } = phoneSetup(setup)
  const { safe, owner, issuer } = await phoneAddresses(local, manager)
  if (await local.client.getCode({ address: owner }) || await local.client.getCode({ address: safe }))
    throw new Error('Already deployed. Reopen the original phone profile.')
  const record: Profile = { id: crypto.randomUUID(), safe, manager, material, paired: false }
  let treeRecords
  if (!cold) {
    // The browser seed derives a tree only. There is no reusable on-chain device grant.
    const seed = crypto.getRandomValues(new Uint8Array(32))
    try {
      const { publicKey } = await env.core.call<{ publicKey: Uint8Array }>('newDeviceKey', { seed, derivation: EVM })
      record.device = { seed: toHex(seed), publicKey: toHex(publicKey), chain: 31337, deviceDerivation: EVM }
    } finally {
      seed.fill(0)
      await env.core.call('forgetKeys')
    }
    const { tree, records } = await buildFlatTree(env.core, record.device, { issuerCtx: issuer, row: PHONE_ROW, safe, start: 0, height: 2 })
    record.material = tree.material
    treeRecords = records
  }
  await commitPhoneProfile(env.db, record, undefined, treeRecords)
  return record
}

async function checkIntent(env: Env, local: Local, a: Pairing, tx: SafeTx) {
  const w = await checkPhoneGrant(local, a)
  if (w.nonce !== tx.nonce || tx.nonce >= 2n || tx.value > w.balance)
    throw new Error('The nonce or available balance changed. Reopen this wallet.')
  if (tx.value > 0n) await checkTransferTarget(env.db, local, w, tx.to)
  const hash = await env.core.call<Uint8Array>('safeTxHash', { chain: local.chain, safe: hexToBytes(w.safe), tx: encodeForCore(tx) })
  const live = await local.client.readContract({
    address: w.safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
    args: [tx.to, tx.value, tx.data, tx.operation, tx.safeTxGas, tx.baseGas, tx.gasPrice, tx.gasToken, tx.refundReceiver, tx.nonce],
  })
  if (toHex(hash) !== live) throw new Error('The Safe disagrees with this payment.')
}

function execution(a: Pairing, p: Pending, proof: Hex) {
  if (proof.length !== 3410 || BigInt(proof.slice(0, 66)) !== PHONE_ROW ||
      BigInt('0x' + proof.slice(66, 130)) !== BigInt(p.cancel ? 1 : 0))
    throw new Error('Wrong payment key or cancellation slot. Replay the requested reply.')
  return execCalldata(payment(p, a.safe), contractSignature(a.owner, hexToBytes(proof)))
}

export async function phoneAction(env: Env, local: Local, action: Action): Promise<PhoneView | null> {
  const { db } = env
  if (!navigator.locks || db.transaction('settings', 'readonly', { durability: 'strict' }).durability !== 'strict')
    throw new Error('This browser cannot safely reserve signing keys.')
  return await navigator.locks.request(FLAT_VAULT_LOCK, async (): Promise<PhoneView | null> => {
    await assertWalletProfile(db, 'phone')
    if (!keyOf(db)) throw new Error('Unlock this wallet first.')
    const existing = await setting<Profile>(db, PHONE_PROFILE)
    if (action.kind === 'start' && existing) throw new Error('A phone setup already exists. Reopen the wallet.')
    const record = action.kind === 'start' ? await start(env, local, action.setup) : existing
    if (!record) {
      if (action.kind === 'open' && !await get(db, 'settings', PHONE_PROFILE)) return null
      throw new Error('Missing phone profile.')
    }
    if ('id' in action && record.id !== action.id) throw new Error('The review changed in another window. Reopen this wallet.')
    const current = async () => {
      const sealed = (await get<{ sealed: Sealed }>(db, 'settings', PHONE_PROFILE))?.sealed
      if (!sealed || !keyOf(db) || (await setting<Profile>(db, PHONE_PROFILE))?.id !== record.id)
        throw new Error('The phone profile changed. Unlock it and check the request again.')
      return sealed
    }
    const save = async () => {
      const previous = await current()
      record.id = crypto.randomUUID()
      await commitPhoneProfile(db, record, previous)
    }
    const a = pairing(await phoneAddresses(local, record.manager), !record.device, record.material)
    if (a.safe !== record.safe) throw new Error('The paired Safe changed.')
    if (action.kind === 'pair') {
      if (record.paired) throw new Error('Already paired.')
      await installPhoneGrant(env, local, a, action.reply, current)
      record.paired = true
      await save()
    }
    if (!record.paired) return { id: record.id, pair: a }
    let wallet = await checkPhoneGrant(local, a)
    if (action.kind === 'fund') {
      if (record.pending || wallet.nonce >= 2n || wallet.balance !== 0n) throw new Error('Refresh the local balance before funding.')
      await current()
      await local.send(wallet.safe, '0x', 10n ** 18n)
      wallet = await checkPhoneGrant(local, a)
    }
    if (action.kind === 'prepare') {
      if (record.pending || wallet.nonce !== action.nonce || wallet.nonce >= 2n)
        throw new Error('Review the pending payment or check the Safe nonce.')
      const { tx, similar, quote } = await reviewTransfer(db, local, wallet, action.to, action.amount)
      if (quote) throw new Error('This phone profile requires direct local payments.')
      if (similar.length) throw new Error('This address resembles a different known recipient. Choose another test address.')
      record.pending = { to: tx.to, wei: String(tx.value), nonce: String(tx.nonce), block: String(wallet.blockNumber), cancel: false }
      await save()
    }
    const p = record.pending
    if (!p && ['sign', 'receive', 'cancel', 'send'].includes(action.kind)) throw new Error('No pending request.')
    if (p) {
      const nonce = BigInt(p.nonce)
      if (wallet.nonce < nonce || wallet.blockNumber < BigInt(p.block)) throw new Error('Local chain history changed.')
      if (wallet.nonce === nonce) {
        if (action.kind === 'cancel') {
          if (p.cancel) throw new Error('Already cancelling.')
          p.cancel = true
          delete p.proof
          await save()
        }
        const tx = payment(p, a.safe)
        if (action.kind === 'receive' || action.kind === 'sign') {
          if (p.proof || a.cold !== (action.kind === 'receive')) throw new Error('Wrong signer or already signed.')
          await checkIntent(env, local, a, tx)
          const proof = action.kind === 'receive' ? action.reply : (await signFlatTree(
            { ...env, phoneTree: true }, { ...a.key, safe: a.safe, start: 0, ctx: a.live }, tx,
            async (issuer, slot) => {
              if (issuer !== toHex(a.issuer) || slot !== Number(p.cancel)) throw new Error('Unexpected issuer or signing slot.')
              await checkIntent(env, local, a, tx)
            },
          )).data
          const encoded = toHex(proof)
          const data = execution(a, p, encoded)
          // The request is already durable. A lost reply can only repeat that exact vote.
          await current()
          await simulatePayment(local, a.safe, data)
          p.proof = encoded
          await save()
        }
        if (action.kind === 'send') {
          if (!p.proof) throw new Error('Missing approval.')
          await checkIntent(env, local, a, tx)
          const data = execution(a, p, p.proof)
          await simulatePayment(local, a.safe, data)
          await current()
          await local.send(a.safe, data)
          wallet = await checkPhoneGrant(local, a)
        }
      }
      if (wallet.nonce > nonce) {
        const winner = await consumedNonce(local, a.safe, nonce, BigInt(p.block), wallet.blockNumber)
        // the Safe's event names the transaction it ran by its hash, whoever sent it
        const t = payment(p, a.safe)
        const hash = await local.client.readContract({
          address: a.safe, abi: SAFE_ABI, functionName: 'getTransactionHash',
          args: [t.to, t.value, t.data, t.operation, t.safeTxGas, t.baseGas, t.gasPrice, t.gasToken, t.refundReceiver, t.nonce],
        })
        const matched = p.proof && winner.success && winner.safeHash === hash
        record.last = { status: matched ? (p.cancel ? 'cancelled' : 'paid') : 'other', transaction: winner.receipt.transactionHash }
        delete record.pending
        await save()
      }
    }
    const held = record.pending
    return {
      id: record.id, pair: a, wallet, last: record.last,
      pending: held && {
        to: held.to, wei: held.wei, nonce: held.nonce, cancel: held.cancel, signed: !!held.proof,
        request: phonePaymentRequest(a, payment(held, a.safe)),
      },
    }
  })
}

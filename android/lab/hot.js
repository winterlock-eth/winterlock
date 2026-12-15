// The same D6 implementation and encrypted reservation store as the wallet.
// Only this tab has the vault key. The server sees a public tree and replies.
import { bytesToHex, hexToBytes, getAddress } from 'viem'
import init, * as wasm from './core.js'
import { deviceOps } from '../../app/src/core/ops'
import { EVM } from '../../app/src/lib/derivation'
import { openDb, putSetting } from '../../app/src/lib/db'
import { setKey } from '../../app/src/lib/sealed'
import { createFlatTree, signFlatTree } from '../../app/src/lib/flat-tree'
import { safeTx, encodeForCore } from '../../app/src/lib/safe'

const row = (1n << 64n) + 1n
let local
const hex = data => bytesToHex(data).slice(2)
function check(ok) {
  if (!ok) throw new Error('The local signing key or reviewed transaction does not match this session.')
}

async function newTree({ root, manager, safe, owner }) {
  check(/^[0-9a-f]{320}$/.test(root) && /^[0-9a-f]{64}$/.test(manager))
  check(BigInt('0x' + root.slice(0, 64)) === 31337n && root.slice(192, 256) === '0'.repeat(64))
  check(getAddress('0x' + root.slice(88, 128)) === getAddress(owner))
  await init()
  const ops = deviceOps(wasm)
  const core = { call: async (name, args, progress) => ops[name](args, progress ?? (() => {})) }
  const db = await openDb(indexedDB, 'winterlock-flat-lab-' + crypto.randomUUID())
  const key = await crypto.subtle.generateKey({ name: 'AES-GCM', length: 256 }, false, ['encrypt', 'decrypt'])
  setKey(db, key)
  const seed = crypto.getRandomValues(new Uint8Array(32))
  try {
    const { publicKey } = await core.call('newDeviceKey', { seed, derivation: EVM })
    await putSetting(db, 'flat-owner.v1', {
      seed: bytesToHex(seed), publicKey: bytesToHex(publicKey), chain: 31337, deviceDerivation: EVM,
    })
  } finally {
    seed.fill(0)
    await core.call('forgetKeys')
  }
  const env = { db, core }
  const tree = await createFlatTree(env, { issuerCtx: hexToBytes('0x' + root), row, safe, start: 0, height: 2 })
  return { env, tree, root, manager }
}

export async function createTree(state) {
  check(state.step === 'tree' && state.cold === false)
  // Repeated clicks or a lost HTTP acknowledgment must reuse this tree.
  const key = await (local ??= newTree(state))
  check(key.root === state.root && key.manager === state.manager && key.tree.safe === state.safe)
  return key.tree.material.slice(2)
}

export async function approveTransaction(state) {
  const { root, manager, safe, nonce, recipient, valueWei, step, request, material } = state
  const key = await local
  check(key && state.cold === false && key.root === root && key.manager === manager)
  check(key.tree.material === '0x' + material && key.tree.safe === safe)
  const cancel = step === 'cancel'
  check(['pay', 'retry', 'hold', 'cancel'].includes(step))
  check(nonce === (cancel || step === 'hold' ? 1 : 0))
  check(valueWei === (cancel ? '0' : step === 'hold' ? '3' : '1'))
  check(getAddress(recipient) === getAddress(cancel ? safe : '0x0000000000000000000000000000000000000777'))
  const tx = safeTx({ to: recipient, value: BigInt(valueWei), nonce: BigInt(nonce) })
  const live = request.split(':')[3]?.toLowerCase()
  check(/^[0-9a-f]{320}$/.test(live) && live.slice(0, 192) === root.slice(0, 192))
  check(BigInt('0x' + live.slice(192, 256)) === row && !/^0+$/.test(live.slice(256)))
  check(request === ['WLF1', 'T', material, live, safe.slice(2), nonce, hex(encodeForCore(tx))].join(':').toUpperCase())
  const result = await signFlatTree(key.env, { ...key.tree, ctx: hexToBytes('0x' + live) }, tx,
    async (issuer, slot) => check(issuer === '0x' + root && slot === Number(cancel)))
  if (step === 'retry') check(result.already)
  return hex(result.data)
}

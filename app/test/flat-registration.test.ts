import { existsSync } from 'node:fs'
import { getAddress, keccak256, parseEther, toHex, zeroHash } from 'viem'
import { expect, it } from 'vitest'
import { rowStampSlot, startFlatLocal } from '../scripts/flat-local.mjs'
import { flatManagerOps } from '../src/core/ops'
import { type StatelessRecord, all, get } from '../src/lib/db'
import { DEVICE, OWNER_ABI, connectFlat, flatMessage, flatPayment, readFlat, setupFlat } from '../src/lib/flat-owner'
import type { Core } from '../src/lib/keylog'
import { safeTx } from '../src/lib/safe'
import { directCore, freshDb, wasm } from './flat-helpers'

const artifacts = existsSync('../contracts/out/FlatSafeOwner.sol/FlatSafeOwner.json')
it.skipIf(!artifacts && process.env.FLAT_OWNER_TESTS !== '1')('rereads the device registration on chain before signing a reviewed payment or message', async () => {
  const { proc, url, client } = await startFlatLocal()
  const session = flatManagerOps(wasm)
  const manager: Core = { call: async (method, args, progress) => session[method](args, progress ?? (() => {})) as any }
  const { db } = await freshDb()
  const env = { db, core: directCore() }
  try {
    const local = await connectFlat(url)
    const { owner, safe } = await setupFlat(env, manager, local)
    await local.send(safe, '0x', parseEther('1'))
    const reviewed = await readFlat(env, local)
    const slot = rowStampSlot(DEVICE)
    const stamp = async () => (await client.readContract({ address: owner, abi: OWNER_ABI, functionName: 'rowAt', args: [DEVICE] })).stamp
    const setStamp = (word: string) => client.transport.request({ method: 'anvil_setStorageAt', params: [owner, slot, word] })
    expect(await client.getStorageAt({ address: owner, slot })).toBe(reviewed.registration)
    const kinds = async () => (await all<StatelessRecord>(db, 'stateless')).map(r => r.kind)
    const before = await kinds()
    const tx = safeTx({ to: getAddress(toHex(0x5678, { size: 20 })), nonce: 0n, value: 1n })
    const message = keccak256(toHex('Flat registration'))
    // A revoked row, then a different registration for the same device key.
    for (const [word, error] of [[zeroHash, 'no longer authorized'], [keccak256(toHex('another grant')), 'registration changed']]) {
      await setStamp(word)
      expect(await stamp()).toBe(word)
      await expect(flatPayment(env, local, tx, undefined, undefined, undefined, reviewed)).rejects.toThrow(error)
      await expect(flatMessage(env, local, message, reviewed)).rejects.toThrow(error)
      expect(await kinds()).toEqual(before)
      expect(await get(db, 'settings', 'flat-payment.v1')).toBeUndefined()
    }
    await setStamp(reviewed.registration)
    expect((await flatPayment(env, local, tx, undefined, undefined, undefined, reviewed)).status).toBe('success')
    expect(await kinds()).toEqual([...before, 'flat-payment'])
  } finally {
    await manager.call('forget')
    await env.core.call('forgetKeys')
    db.close()
    proc.kill()
  }
}, 120_000)

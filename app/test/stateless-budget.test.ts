// A device key's stateless signatures within its budget: record the digest, then sign, over
// IndexedDB (fake-indexeddb here) and the core's budget machine (device/src/stateless.rs).

import { toHex } from 'viem'
import { describe, expect, it, vi } from 'vitest'
import { type StatelessRecord, all, signaturesOf, writeStrict } from '../src/lib/db'
import { budgetLockName, encodeDigests, recordStatelessThen } from '../src/lib/keylog'
import { directCore, freshDb, rand } from './helpers'

const BUDGET = 20_000

async function setup() {
  const { db } = await freshDb()
  const core = directCore()
  const device = { kind: 'flat', signer: 'device', publicKey: toHex(rand(32)) } as const
  const digestOf = (message: Uint8Array) => message
  const sign = (message: Uint8Array) => async (records: Uint8Array) => {
    expect(toHex(records.slice(-32))).toEqual(toHex(message))
    expect(records).toEqual(encodeDigests(await signaturesOf(db, device.publicKey)))
    return message
  }
  const signMessage = (message: Uint8Array) =>
    recordStatelessThen(db, core, device, message, { kind: 'message', chain: 1, detail: 'test' }, sign(message))
  return { db, core, device, digestOf, sign, signMessage }
}

/** `n` records of other digests for the device's key, as an earlier session would have left them. */
function filler(publicKey: string, n: number): StatelessRecord[] {
  return Array.from({ length: n }, () => ({ kind: 'message' as const, signer: 'device' as const, chain: 1, detail: '', at: 0, key: publicKey.toLowerCase() as `0x${string}`, digest: toHex(rand(32)) }))
}

describe('a device key’s budget', () => {
  it('records the digest durably, then signs', async () => {
    const { db, device, digestOf, signMessage } = await setup()
    const m = rand(32)
    const spy = vi.spyOn(db, 'transaction')
    const data = await signMessage(m)
    const write = spy.mock.calls.find((c) => c[0] === 'stateless' && c[1] === 'readwrite')
    expect(write?.[2]).toEqual({ durability: 'strict' })
    spy.mockRestore()
    expect(data.length).toBeGreaterThan(0)
    const recs = await signaturesOf(db, device.publicKey)
    expect(recs.map((r) => [r.kind, r.signer, r.digest])).toEqual([['message', 'device', toHex(await digestOf(m))]])
  })

  it('the same digest right after: the same digest, nothing recorded again', async () => {
    const { db, device, signMessage } = await setup()
    const m = rand(32)
    const a = await signMessage(m)
    const b = await signMessage(m)
    expect(toHex(b)).toBe(toHex(a))
    expect(await signaturesOf(db, device.publicKey)).toHaveLength(1)
    // another message in between: the first again counts again
    await signMessage(rand(32))
    await signMessage(m)
    expect(await signaturesOf(db, device.publicKey)).toHaveLength(3)
  })

  it('a record whose digest isn’t 32 bytes is damage: nothing signs', async () => {
    const { db, device, signMessage } = await setup()
    await signMessage(rand(32))
    await writeStrict(db, 'stateless', [{ ...filler(device.publicKey, 1)[0], digest: toHex(rand(31)) }])
    await expect(signMessage(rand(32))).rejects.toThrow(/damaged: a record’s digest isn’t 32 bytes/)
    expect(await signaturesOf(db, device.publicKey)).toHaveLength(2)
  })

  it('a record of the key without a digest is damage too: nothing signs', async () => {
    const { db, device, signMessage } = await setup()
    await signMessage(rand(32))
    const { digest: _, ...noDigest } = filler(device.publicKey, 1)[0]
    await writeStrict(db, 'stateless', [noDigest])
    await expect(signMessage(rand(32))).rejects.toThrow(/damaged: a record’s digest isn’t 32 bytes/)
    expect(await signaturesOf(db, device.publicKey)).toHaveLength(2)
  })

  it('runs under the key’s own lock', async () => {
    const { db, core, device, digestOf, sign } = await setup()
    const names: string[] = []
    const locks = { request: (name: string, _o: unknown, f: () => unknown) => (names.push(name), f()) } as unknown as LockManager
    const m = rand(32)
    await recordStatelessThen(db, core, device, await digestOf(m), { kind: 'message', chain: 1, detail: 'test' }, sign(m), locks)
    expect(names).toEqual([budgetLockName(device)])
    expect(names[0]).toBe(`winterlock-budget-${device.publicKey.toLowerCase()}`)
  })

  it('only the key’s own records count', async () => {
    const { db, device, signMessage } = await setup()
    await writeStrict(db, 'stateless', [...filler(toHex(rand(32)), 3), { kind: 'message', signer: 'device', chain: 1, detail: 'before the budget', at: 0 }])
    await signMessage(rand(32))
    expect(await signaturesOf(db, device.publicKey)).toHaveLength(1)
    expect(await all(db, 'stateless')).toHaveLength(5)
  })

  it('refuses another digest before recording or signing at the budget', async () => {
    const { db, core, device } = await setup()
    const sign = vi.fn()
    await writeStrict(db, 'stateless', filler(device.publicKey, BUDGET))
    await expect(recordStatelessThen(db, core, device, rand(32), { kind: 'message', chain: 1, detail: 'test' }, sign)).rejects.toThrow(/limit/)
    expect(sign).not.toHaveBeenCalled()
    expect(await signaturesOf(db, device.publicKey)).toHaveLength(BUDGET)
  })
})

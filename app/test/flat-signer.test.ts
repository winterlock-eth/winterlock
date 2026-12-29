import { bytesToBigInt, concatBytes, pad, toBytes, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import { encodeForCore, safeTx } from '../src/lib/safe'
import { directCore, rand, randAddress, wasm } from './flat-helpers'

const word = (n: number) => toBytes(n, { size: 32 })
const proofSize = 5684
// Every management body ends with its deadline word.
const deadline = word(1_900_000_000)

async function signer() {
  const core = directCore()
  const seed = rand(32)
  const publicKey = await core.call<Uint8Array>('flatOriginalKey', { seed })
  const ctx = concatBytes([word(31337), word(1), rand(32), word(7), rand(32)])
  return { core, seed, publicKey, ctx }
}

describe('flat original leanSphincs signer', () => {
  it('pins the ERC-8499 EVM device path and original b10 key type', async () => {
    const core = directCore()
    const seed = Uint8Array.from({ length: 32 }, (_, i) => i)
    const key = await core.call<Uint8Array>('flatOriginalKey', { seed })
    expect(toHex(key)).toBe('0xf33c187034d59300764e173e6b1f29303d1a3f0881d551e0c3135f26c663a16f')
    await expect(core.call('flatOriginalKey', { seed: seed.slice(1) })).rejects.toThrow('expected 32 bytes')
  })

  it('shares one record budget across configuration, grant, possession and retirement', async () => {
    const { core, seed, publicKey, ctx } = await signer()
    const profile = rand(32)
    const edit = concatBytes([word(1), word(0), word(0), word(0), profile, publicKey, word(0), word(0), word(0), word(1), deadline])
    const bodies = [concatBytes([profile, word(1), deadline]), edit, edit, concatBytes([word(1), word(0), deadline])]
    const records: Uint8Array[] = []
    for (const [op, body] of bodies.entries()) {
      const digest = await core.call<Uint8Array>('flatOperationDigest', { ctx, op, body })
      records.push(digest)
      const args = { seed, publicKey, ctx, op, body, records: concatBytes(records) }
      const proof = await core.call<Uint8Array>('flatOriginalOperation', args)
      expect(wasm.stateless_verify(publicKey, digest, proof)).toBe(true)
      if (op === 2) expect(wasm.stateless_verify(publicKey, records[1], proof)).toBe(false)
    }
    const args = { seed, publicKey, ctx, op: 0, body: bodies[0] }
    await expect(core.call('flatOriginalOperation', { ...args, records: concatBytes(records) })).rejects.toThrow('record it first')
    await expect(core.call('flatOriginalOperation', { ...args, records: new Uint8Array(20_000 * 32) })).rejects.toThrow('20000')
  })

  it('checks the requested key and recorded operation, including the handover direction', async () => {
    const { core, seed, publicKey, ctx } = await signer()
    const body = concatBytes([rand(32), word(1), word(2), word(3), word(4), rand(32), publicKey, deadline])
    const args = { seed, publicKey, ctx, body, op: 5 }
    const records = await core.call<Uint8Array>('flatOperationDigest', args)
    const sign = (override = {}) => core.call<Uint8Array>('flatOriginalOperation', { ...args, records, ...override })
    await expect(sign({ op: 4 })).rejects.toThrow('record it first')
    await expect(sign({ op: 2 ** 32 + 5 })).rejects.toThrow('Invalid flat operation')
    await expect(sign({ body: concatBytes([records, deadline]) })).rejects.toThrow('invalid operation or body')
    // Without its deadline the last key word is no uint64.
    await expect(sign({ body: body.slice(0, -32) })).rejects.toThrow('noncanonical')
    const proof = await sign()
    expect(proof).toHaveLength(proofSize)
    expect(wasm.stateless_verify(publicKey, records, proof)).toBe(true)
    await expect(sign({ seed: rand(32) })).rejects.toThrow('different public key')
    await core.call('forgetKeys')
    await expect(sign({ publicKey: rand(32) })).rejects.toThrow('different public key')
    const other = concatBytes([body.slice(0, -64), rand(32), deadline])
    const release = await core.call<Uint8Array>('flatOperationDigest', { ctx, body: other, op: 4 })
    expect(wasm.stateless_verify(publicKey, release, await sign({ op: 4, body: other, records: release }))).toBe(true)
    const accept = await core.call<Uint8Array>('flatOperationDigest', { ctx, body: other, op: 5 })
    await expect(sign({ body: other, records: accept })).rejects.toThrow('different key')
  })

  it.each([true, false])('signs the recorded Safe envelope only (message=%s)', async message => {
    const { core, seed, publicKey, ctx } = await signer()
    const payload = message ? rand(32) : encodeForCore(safeTx({ to: randAddress(), nonce: 1n }))
    const vote = { ctx, safe: rand(20), message, payload }
    const records = await core.call<Uint8Array>('flatVoteDigest', vote)
    const sign = (override = {}) => core.call<Uint8Array>('flatOriginalVote', { ...vote, seed, publicKey, records, ...override })
    await expect(sign({ records: new Uint8Array() })).rejects.toThrow('record it first')
    await expect(sign({ safe: rand(20) })).rejects.toThrow('record it first')
    const envelope = await sign()
    expect(envelope).toHaveLength((message ? 160 : 448) + proofSize)
    expect(bytesToBigInt(envelope.slice(0, 32))).toBe(7n)
    expect(bytesToBigInt(envelope.slice(32, 64))).toBe(message ? 2n : 0n)
    expect(toHex(envelope.slice(64, 96))).toBe(pad(toHex(vote.safe)))
    expect(bytesToBigInt(envelope.slice(-proofSize - 32, -proofSize))).toBe(BigInt(proofSize))
    expect(wasm.stateless_verify(publicKey, records, envelope.slice(-proofSize))).toBe(true)
  })
})

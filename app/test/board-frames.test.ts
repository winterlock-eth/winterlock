// The board link's frames and payloads against the Python client's known answers
// (hardware/board-signer/tools/frame_vectors.py writes them from board_client.py).

import { readFileSync } from 'node:fs'
import { hexToBytes, keccak256, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import { BoardClient, parseStatus } from '../src/board/client'
import type { TransportEvents } from '../src/board/transport'
import { Deframer, crc16, crc32, encode } from '../src/board/frame'
import type { SignerRequest } from '../src/lib/signer-request'

const v = JSON.parse(readFileSync(new URL('../../hardware/board-signer/logic/tests/vectors/frames.json', import.meta.url), 'utf8'))
const b = (h: string) => hexToBytes(`0x${h}`)
const h = (x: Uint8Array) => toHex(x).slice(2)

describe('board frames (the Python client’s vectors)', () => {
  it('CRC-16/CCITT-FALSE and CRC-32', () => {
    for (const c of v.crc) {
      expect(crc16(b(c.data))).toBe(c.crc16)
      expect(crc32(b(c.data))).toBe(c.crc32)
    }
  })

  it('encodes every frame as the Python client does, and reads it back', () => {
    for (const f of v.frames) {
      const enc = encode(f.type, f.id, b(f.payload))
      expect(h(enc)).toBe(f.frame)
      const d = new Deframer()
      d.push(enc)
      const got = d.next()!
      expect([got.type, got.id, h(got.payload)]).toEqual([f.type, f.id, f.payload])
      expect(d.next()).toBeNull()
      expect(d.held()).toBe(0)
    }
    expect(() => encode(1, 1, new Uint8Array(16 * 1024 + 1))).toThrow(/too long/)
  })

  it('sends each request as the Python client does', async () => {
    const written: Record<number, string> = {}
    const client = new BoardClient({
      kind: 'serial', label: 'fixture', async open() {}, async close() {},
      async write(bytes) {
        const d = new Deframer()
        d.push(bytes)
        const f = d.next()!
        written[f.type] = h(f.payload)
      },
    })
    await client.connect()
    const payload = (name: string) => v.requests.find((r: { name: string }) => r.name === name)
    const [sign, enrol, setup] = ['sign', 'enrol', 'setup'].map(payload)
    const request = (kind: number, bytes: string) => ({ kind, bytes: `0x${bytes}`, hash: '0x' }) as SignerRequest
    const open = [client.setup(), client.reply(request(0x10, sign.payload)), client.reply(request(9, enrol.payload.slice(64)))]
    await client.close()
    for (const p of open) await expect(p).rejects.toThrow('link closed')
    expect(written[setup.type]).toBe(setup.payload)
    expect(written[sign.type]).toBe(sign.payload)
    // the random bytes come first, and are this browser's
    expect(written[enrol.type].slice(64)).toBe(enrol.payload.slice(64))
    expect(written[enrol.type].slice(0, 64)).not.toBe(enrol.payload.slice(0, 64))
    expect(written[enrol.type]).toHaveLength(enrol.payload.length)
  })

  it('reads the status of its own level only', () => {
    for (const { payload, parsed } of [v.answers.status, v.answers.blank]) {
      const { version, state, busy, used, size, slots, test_hooks: testHooks } = parsed
      expect(parseStatus(b(payload))).toEqual({
        version, state, busy, used, size, slots, testHooks,
        keys: parsed.keys.map((k: { key: string; signatures: number; limit: number }) =>
          ({ publicKey: `0x${k.key}`, material: keccak256(`0x${k.key}`), signatures: k.signatures, limit: k.limit })),
      })
    }
    const status = b(v.answers.status.payload)
    // the diagnostics firmware, and one to come
    expect(() => parseStatus(b('00047465737401'))).toThrow('too old')
    expect(() => parseStatus(Uint8Array.from([9, ...status.slice(1)]))).toThrow('newer')
    // a state it doesn't know, a longer and a shorter answer
    expect(() => parseStatus(Uint8Array.from([...status.slice(0, 6), 6, ...status.slice(7)]))).toThrow('can’t be read')
    for (const bad of [status.slice(0, -1), Uint8Array.from([...status, 0])]) expect(() => parseStatus(bad)).toThrow()
  })

  it('retries STATUS after boot', async () => {
    let events: TransportEvents
    const writes: number[] = []
    const client = new BoardClient({
      kind: 'serial', label: 'fixture',
      async open(receiver) { events = receiver },
      async close() {},
      async write(bytes) {
        const d = new Deframer()
        d.push(bytes)
        const { type, id, payload } = d.next()!
        writes.push(type)
        expect(payload).toHaveLength(0)
        if (writes.length === 1) events.data(encode(0xa0, 0, b(v.answers.blank.payload)))
        else if (type === 1) events.data(encode(0x81, id, b(v.answers.status.payload)))
        else events.data(encode(0x88, id))
      },
    })
    const boots: string[] = []
    client.onBooted(status => boots.push(status.state))
    await client.connect()
    expect((await client.status()).state).toBe('unlocked')
    await client.cancel()
    await client.close()
    expect(boots).toEqual(['blank'])
    expect(writes).toEqual([1, 1, 8])
    await expect(client.status()).rejects.toThrow('no board connected')
  })

  it('finds the frames in a noisy stream, in pieces, as the Python reader does', () => {
    const s = v.stream
    const bytes = b(s.bytes)
    const d = new Deframer()
    const got: { type: number; id: number; payload: string }[] = []
    let last = 0
    for (const c of [...s.chunks, bytes.length]) {
      d.push(bytes.subarray(last, c))
      last = c
      let f
      while ((f = d.next())) got.push({ type: f.type, id: f.id, payload: h(f.payload) })
    }
    expect(got).toEqual(s.frames)
    expect(d.skipped).toBe(s.noise.length / 2)
    expect(d.held()).toBe(s.held)
    expect(d.noise.startsWith('ets Jun  8 2016')).toBe(true)
  })

  it('gives up a frame that stopped, and finds the next', () => {
    const a = encode(0x88, 7)
    const d = new Deframer()
    d.push(a.subarray(0, 13))
    expect(d.next()).toBeNull()
    d.stalled()
    d.push(a)
    expect(d.next()?.id).toBe(7)
    // one byte at a time
    const e = new Deframer()
    const frames = []
    for (const x of encode(0x81, 300, Uint8Array.from({ length: 70 }, (_, i) => i))) {
      e.push(Uint8Array.of(x))
      const f = e.next()
      if (f) frames.push(f)
    }
    expect(frames.map((f) => [f.type, f.id, f.payload.length])).toEqual([[0x81, 300, 70]])
  })
})

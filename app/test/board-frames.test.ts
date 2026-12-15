// The board link's frames and payloads against the Python client's known answers
// (hardware/board-signer/tools/frame_vectors.py writes them from board_client.py).

import { readFileSync } from 'node:fs'
import { hexToBytes, toHex } from 'viem'
import { describe, expect, it } from 'vitest'
import { BoardClient, parseStatus } from '../src/board/client'
import type { TransportEvents } from '../src/board/transport'
import { Deframer, crc16, crc32, encode } from '../src/board/frame'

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

  it('reads only diagnostic status, never an older signer record', () => {
    const status = b('00047465737401')
    expect(parseStatus(status)).toEqual({ protocol: 0, version: 'test', storage: 'occupied', testHooks: false })
    expect(parseStatus(b('00047465737400')).storage).toBe('blank')
    expect(parseStatus(b('00047465737402')).storage).toBe('failed')
    for (const bad of [b('06047465737401'), b('00047465737403'), status.slice(0, -1), Uint8Array.from([...status, 0])])
      expect(() => parseStatus(bad)).toThrow()
  })

  it('retries STATUS after boot without sending setup or signing payloads', async () => {
    let events: TransportEvents
    const writes: number[] = []
    const client = new BoardClient({
      kind: 'serial', label: 'diagnostic fixture',
      async open(receiver) { events = receiver },
      async close() {},
      async write(bytes) {
        const d = new Deframer()
        d.push(bytes)
        const { type, id, payload } = d.next()!
        writes.push(type)
        expect(payload).toHaveLength(0)
        if (writes.length === 1) events.data(encode(0xa0, 0, b('00047465737400')))
        else if (type === 1) events.data(encode(0x81, id, b('00047465737401')))
        else events.data(encode(0x88, id))
      },
    })
    const boots: string[] = []
    client.onBooted(status => boots.push(status.storage))
    await client.connect()
    expect((await client.status()).storage).toBe('occupied')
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

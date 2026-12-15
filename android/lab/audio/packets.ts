import { sha256 } from 'viem'
import { decode } from './rs'

// These checks recover a message through noise. Only the receiving application
// can validate its contents and bind a signed answer to a particular request.
const chunk = 128

function crc32(data: Uint8Array) {
  let v = -1
  for (const byte of data) {
    v ^= byte
    for (let j = 0; j < 8; j++) v = (v >>> 1) ^ (v & 1 ? 0xedb88320 : 0)
  }
  return ~v >>> 0
}

export function unpack(word: Uint8Array, erasures: number[] = []) {
  const frame = decode(word, 60, erasures)
  if (!frame) return null
  const [a, b, version, index, hi, lo] = frame
  const size = hi * 256 + lo
  if (a !== 87 || b !== 76 || version !== 2 || !size || size > 16384) return null
  const need = Math.ceil(size / chunk)
  const total = need + Math.max(3, Math.ceil(need / 5))
  if (
    index >= total ||
    new DataView(frame.buffer, frame.byteOffset).getUint32(140) !== crc32(frame.subarray(0, 140))
  )
    return null

  // Undo the spectral whitening, including the final packet's zero fill.
  const bytes = frame.slice(12, 140)
  let x = 0x574c0000 | index
  for (let i = 0; i < bytes.length; i++) {
    x ^= x << 13
    x ^= x >>> 17
    x ^= x << 5
    bytes[i] ^= x
  }
  return { id: frame.slice(6, 12), index, size, bytes, need, total }
}

type Packet = NonNullable<ReturnType<typeof unpack>>

export class Transfer {
  private packets = new Map<number, Uint8Array>()
  private first?: Packet

  accept(packet: Packet) {
    const { size, id } = (this.first ??= packet)
    if (packet.size !== size || packet.id.some((v, i) => v !== id[i]) || this.packets.has(packet.index))
      return false
    this.packets.set(packet.index, packet.bytes)
    return true
  }

  get count() {
    return this.packets.size
  }

  assemble() {
    const { need, total, size, id } = this.first!
    const body = new Uint8Array(chunk * need)
    const erased: number[] = []
    for (let i = 0; i < total; i++) {
      const bytes = this.packets.get(i)
      if (!bytes) erased.push(i)
      else if (i < need) body.set(bytes, i * chunk)
    }
    // Outer systematic RS protects each column independently. Count all
    // missing parity positions as erasures as well as missing data.
    if (erased[0] < need) {
      const column = new Uint8Array(total)
      for (let j = 0; j < chunk; j++) {
        for (const [index, bytes] of this.packets) column[index] = bytes[j]
        const data = decode(column, total - need, erased)
        if (!data) throw new Error('Could not reconstruct the audio reply. Start listening again.')
        for (const i of erased) if (i < need) body[i * chunk + j] = data[i]
      }
    }
    const result = body.slice(0, size)
    const digest = sha256(result, 'bytes')
    if (id.some((v, i) => v !== digest[i]) || body.subarray(size).some(Boolean))
      throw new Error('Audio checksum failed. Start listening again.')
    return result
  }
}

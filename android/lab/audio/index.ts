import { Transfer } from './packets'
import { RATE, MS, start, period, margin, find, timedStart, demodulate, hardWindow } from './modem'

// Keep at most a pending packet and its acquisition window between calls.
// Positions in next are absolute. Offsets in wait are relative to the retained buffer.
export class AudioReceiver {
  private transfer = new Transfer()
  private buf = new Float32Array(0)
  private received = 0
  private next?: { sample: number; remaining: number }
  private wait?: { offset: number; clock?: number }
  private done = false
  private phase = 0
  private previous = 0

  constructor(
    private rate: number,
    private progress: (have: number, need: number) => void,
    private complete: (bytes: Uint8Array) => void,
  ) {
    if (!Number.isFinite(rate) || rate < 8000 || rate > 384000)
      throw new Error('Unsupported microphone sample rate.')
  }

  // In the usual 48 kHz context the samples pass through unchanged. Carry
  // fractional positions across callbacks for other microphone rates.
  private resample(input: Float32Array) {
    if (this.rate === RATE) return input
    const output = new Float32Array(Math.ceil((input.length * RATE) / this.rate) + 1)
    let count = 0
    while (this.phase < (input.length - 1) * RATE) {
      const i = Math.floor(this.phase / RATE)
      const a = i < 0 ? this.previous : input[i]
      output[count++] = a + (input[i + 1] - a) * (this.phase / RATE - i)
      this.phase += this.rate
    }
    this.phase -= input.length * RATE
    this.previous = input[input.length - 1]
    return output.subarray(0, count)
  }

  push(input: Float32Array) {
    if (this.done || !input.length) return
    const samples = this.resample(input)
    const base = this.received - this.buf.length
    this.received += samples.length
    const x = new Float32Array(this.buf.length + samples.length)
    x.set(this.buf)
    x.set(samples, this.buf.length)
    let p = 0
    while (true) {
      if (!this.wait) {
        const until = x.length - start
        const center = this.next ? this.next.sample - base : Infinity
        const ready = until > center + margin
        const end = ready ? center + margin + 1 : Math.min(until, center - margin)
        if (end <= p) break
        const hit = find(x, p, end)
        if (hit !== null) {
          this.wait = { offset: 0 }
          p = hit
        } else if (ready) {
          p = center - margin
          this.wait = { offset: timedStart(x, center) - p, clock: margin }
        } else {
          p = end
          break
        }
      }
      const { offset, clock } = this.wait
      const latest = clock === undefined ? offset : Math.max(offset, clock + 20 * MS)
      if (p + latest + period - 8 * MS > x.length) break
      const origin = p
      p += offset
      let packet = demodulate(x, p)
      if (clock !== undefined && !packet) {
        // A missing sweep can leave a local maximum away from the original clock.
        if (Math.abs(offset - clock) > MS) {
          p = origin + clock
          packet = demodulate(x, p)
        }
        for (const jump of [-20, 20]) {
          if (packet) break
          p = origin + clock + jump * MS
          packet = hardWindow(x, p)
        }
      }
      this.wait = undefined
      const prev = this.next
      this.next = undefined
      if (packet) {
        if (this.transfer.accept(packet)) {
          this.progress(this.transfer.count, packet.need)
          if (this.transfer.count === packet.need) {
            this.done = true
            this.buf = new Float32Array(0)
            this.complete(this.transfer.assemble())
            return
          }
        }
        const remaining = packet.total - packet.index - 1
        if (remaining) this.next = { sample: base + p + period, remaining }
      } else if (prev && prev.remaining > 1) {
        this.next = { sample: prev.sample + period, remaining: prev.remaining - 1 }
      }
      // A missed scheduled packet could overlap a restart. Search again
      // immediately beyond the checked window to catch the replay.
      p = clock !== undefined && !packet ? origin + clock + margin + 1 : p + period - margin
      if (this.next) p = Math.min(p, this.next.sample - base - margin)
    }
    this.buf = x.slice(p)
  }
}

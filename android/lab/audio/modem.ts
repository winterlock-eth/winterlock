// Six groups of four tones, carrying 12 bits per 24 ms symbol at 48 kHz.
// A sweep, a marker and a guard precede 136 symbols. See CompanionAudio.kt.
import { unpack } from './packets'
export const RATE = 48000,
  MS = 48,
  period = 3380 * MS,
  margin = 32 * MS
const N = 204,
  width = 1.5,
  bins = 24,
  rows = N / width,
  span = 24 * MS,
  hz = 80,
  low = 13
const syncLen = 60 * MS
export const start = 100 * MS
const TAU = 2 * Math.PI
const fade = (i: number, n: number, edge: number) =>
  Math.sin((Math.PI / 2) * Math.min(1, i / edge, (n - 1 - i) / edge)) ** 2
const voiceChirp = Float32Array.from(
  { length: syncLen },
  (_, i) => Math.sin(((TAU * i) / RATE) * (2875 - (937.5 * i) / syncLen)) * fade(i, syncLen, 3 * MS),
)
// Goertzel power estimate, exact bin spacing over the observation interval.
function power(x: Float32Array, p: number, len: number, hz: number) {
  const c = 2 * Math.cos((TAU * hz) / RATE)
  let a = 0,
    b = 0
  for (let i = p; i < p + len; i++) {
    const y = x[i] + c * a - b
    b = a
    a = y
  }
  return a * a + b * b - c * a * b
}

function measure(x: Float32Array, p: number, guardFraction = 0.82, realign: boolean | number = false) {
  const n = RATE / hz
  const offset = p + start + Math.floor((span - n) * guardFraction)
  const scores = new Float64Array(rows * bins),
    energy = new Float64Array(bins)
  function rowAt(r: number, shift: number, target: Float64Array, idx: number) {
    const pos = offset + span * r + shift
    for (let b = 0; b < bins; b++) target[idx + b] = power(x, pos, n, (low + b) * hz)
  }
  if (!realign) {
    for (let r = 0; r < rows; r++) rowAt(r, 0, scores, r * bins)
  } else {
    // Chromium can lose or repeat 128-sample audio quanta. Choose offsets
    // using concentration of tone power across the four bins in each group.
    // Penalize jumps so a noisy symbol cannot move the rest of the packet.
    // A signed step tries a single discontinuity instead of free drift.
    const step = typeof realign === 'number' ? realign : 0
    const limit = step ? 0 : 5,
      states = step ? 2 : 2 * limit + 1
    const shiftOf = (i: number) => (i - limit) * (step || 128)
    const back = new Uint8Array(rows * states)
    let prev = new Float64Array(states).fill(-Infinity)
    prev[limit] = 0
    const temp = new Float64Array(bins)
    for (let r = 0; r < rows; r++) {
      const next = new Float64Array(states).fill(-Infinity)
      for (let i = 0; i < states; i++) {
        const shift = shiftOf(i)
        if (offset + span * r + shift + n > x.length) {
          // A positive jump may leave the last symbol outside the buffer.
          // Treat it as unknown rather than forcing a return to zero shift.
          if (step) {
            next[i] = prev[i]
            back[r * states + i] = i
          }
          continue
        }
        rowAt(r, shift, temp, 0)
        let score = 0
        for (let b = 0; b < bins; b += 4) {
          const sum = temp[b] + temp[b + 1] + temp[b + 2] + temp[b + 3]
          score += Math.max(temp[b], temp[b + 1], temp[b + 2], temp[b + 3]) / (sum + 1e-12)
        }
        score /= bins / 4
        for (let j = 0; j < states; j++) {
          if (step && i < j) continue
          const v = prev[j] + score - (i === j ? 0 : 0.095 + 0.045 * Math.abs(i - j))
          if (v > next[i]) {
            next[i] = v
            back[r * states + i] = j
          }
        }
      }
      prev = next
    }
    let state = prev.indexOf(Math.max(...prev))
    for (let r = rows - 1; r >= 0; r--) {
      if (offset + span * r + shiftOf(state) + n <= x.length) rowAt(r, shiftOf(state), scores, r * bins)
      state = back[r * states + state]
    }
  }
  for (let i = 0; i < scores.length; i++) energy[i % bins] += scores[i]
  return { scores, energy }
}

// Use the relative strength of the runner-up to identify unreliable bytes.
// Vary the equalization floor because some phones have deep spectral notches.
function decide({ scores, energy }: ReturnType<typeof measure>, exponent = 0.5, floor = 0.06) {
  const mean = energy.reduce((s, v) => s + v, 0) / bins
  const gain = energy.map((e) => 1 / Math.pow(e + mean * floor + 1e-14, exponent))
  const word = new Uint8Array(N)
  const confidence = new Float32Array(N).fill(1)
  const group = 4
  for (let r = 0; r < rows; r++) {
    for (let b = 0; b < bins; b += group) {
      let best = 0,
        second = 0,
        winner = 0
      for (let t = 0; t < group; t++) {
        const e = scores[r * bins + b + t] * gain[b + t]
        if (e > best) {
          second = best
          best = e
          winner = t
        } else if (e > second) second = e
      }
      const pair = r * 4 * width + b / 4
      const index = pair >> 2
      const shift = 2 * (pair % 4)
      word[index] |= winner << shift
      confidence[index] *= (best - second) / (best + second + 1e-16)
    }
  }
  return { word, confidence }
}

// Try the ordinary decode first. Each subsequent trial marks a few more of
// the least reliable bytes as unknown. Every trial must pass the frame CRC.
function correct({ word, confidence }: ReturnType<typeof decide>) {
  const hard = unpack(word)
  if (hard) return hard
  const order = Array.from(word.keys()).sort((a, b) => confidence[a] - confidence[b])
  for (const n of [12, 24, 36, 48, 56, 6, 18, 30, 42, 52]) {
    const recovered = unpack(word, order.slice(0, n))
    if (recovered) return recovered
  }
  return null
}

export function hardWindow(x: Float32Array, p: number) {
  return correct(decide(measure(x, p)))
}
export function demodulate(x: Float32Array, p: number) {
  const first = measure(x, p)
  const frame = correct(decide(first))
  if (frame) return frame
  // Several observation windows within the same symbol suppress short disturbances.
  const second = measure(x, p, 0.5)
  const sum = {
    scores: first.scores.map((v, i) => v + second.scores[i]),
    energy: first.energy.map((v, i) => v + second.energy[i]),
  }
  for (const win of [sum, first, second]) {
    for (const [exponent, floor] of [
      [0.5, 0.06],
      [0.77, 0.004],
      [0.24, 0.02],
    ]) {
      const candidate = correct(decide(win, exponent, floor))
      if (candidate) return candidate
    }
  }
  // Also try missing or repeated 128-sample blocks and a single 20 ms jump.
  for (const aligned of [true, 20 * MS, -20 * MS]) {
    const candidate = correct(decide(measure(x, p, aligned === true ? 0.7 : 0.82, aligned)))
    if (candidate) return candidate
  }
  return null
}

const ref = voiceChirp.filter((_, i) => !(i % 4))
const refPower = ref.reduce((s, v) => s + v * v, 0)
function markerAt(x: Float32Array, p: number, correlation: number) {
  const from = p + syncLen + 4 * MS,
    n = 16 * MS
  let energy = 0
  for (let i = from; i < from + n; i++) energy += x[i] * x[i]
  return energy > 1e-7 && (2 * power(x, from, n, 1650)) / (n * energy) >= (correlation >= 0.5 ? 0.07 : 0.28)
}

// Normalized matched filter on a decimated copy of the preamble.
function correlationAt(x: Float32Array, p: number) {
  let sum = 0,
    norm = 0
  for (let j = 0; j < ref.length; j++) {
    const v = x[p + 4 * j]
    sum += v * ref[j]
    norm += v * v
  }
  return Math.abs(sum) / Math.sqrt(norm * refPower + 1e-20)
}
export function find(x: Float32Array, from: number, until: number) {
  let energy = 0
  for (let j = 0; j < syncLen; j += 4) energy += x[from + j] ** 2
  for (let p = from; p < until; p += 4) {
    if (energy > 1e-7) {
      let a = 0
      for (let j = 0; j < ref.length; j++) a += x[p + j * 4] * ref[j]
      if (a * a > energy * refPower * 0.24 ** 2) {
        let correlation = 0,
          pos = p
        for (let q = p; q <= p + MS * 6; q++) {
          const c = correlationAt(x, q)
          if (c > correlation) {
            correlation = c
            pos = q
          }
        }
        if (correlation >= 0.33 && markerAt(x, pos, correlation)) return pos
        // Skip repeated refinements of the same rejected peak.
        const skip = Math.min(2 * MS, Math.floor((until - p - 1) / 4) * 4)
        for (let j = 0; j < skip; j += 4) energy += x[p + j + syncLen] ** 2 - x[p + j] ** 2
        p += skip
      }
    }
    energy += x[p + syncLen] ** 2 - x[p] ** 2
  }
  return null
}

// A verified packet predicts the next sweep even if its marker is lost.
export function timedStart(x: Float32Array, center: number) {
  let best = 0.19,
    pos = center
  for (let i = center - margin; i <= center + margin; i += 2) {
    const c = correlationAt(x, i)
    if (c > best) {
      best = c
      pos = i
    }
  }
  return pos
}

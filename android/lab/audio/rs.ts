// Shortened systematic Reed–Solomon codes over GF(256), roots α^0 ... α^(p-1).
// Corrects 2 × unknown errors + erasures ≤ p. Verify a frame CRC too.
const exp = new Uint8Array(510)
const log = new Uint8Array(256)
for (let i = 0, x = 1; i < 255; i++) {
  exp[i] = exp[i + 255] = x
  log[x] = i
  x <<= 1
  if (x & 256) x ^= 0x11d
}
const mul = (a: number, b: number) => (a && b ? exp[log[a] + log[b]] : 0)
const inv = (a: number) => exp[255 - log[a]] // Nonzero field elements only.

function valid(n: number, p: number) {
  return Number.isInteger(p) && p >= 0 && n > p && n <= 255
}

function syndromes(word: Uint8Array, p: number) {
  const s = new Uint8Array(p)
  for (let i = 0; i < p; i++) {
    let value = 0
    for (let j = 0; j < word.length; j++) value = mul(value, exp[i]) ^ word[j]
    s[i] = value
  }
  return s
}

// Berlekamp–Massey. Locator coefficients and syndromes use ascending order.
function locator(s: Uint8Array) {
  const c = new Uint8Array(s.length + 1)
  let b = new Uint8Array(c.length)
  c[0] = b[0] = 1
  let degree = 0,
    shift = 1,
    previous = 1
  for (let i = 0; i < s.length; i++, shift++) {
    let d = s[i]
    for (let j = 1; j <= degree; j++) d ^= mul(c[j], s[i - j])
    if (!d) continue
    const scale = mul(d, inv(previous))
    const saved = 2 * degree <= i ? c.slice() : null
    for (let j = shift; j < c.length; j++) c[j] ^= mul(scale, b[j - shift])
    if (saved) {
      degree = i + 1 - degree
      if (2 * degree > s.length) return null
      b = saved
      previous = d
      shift = 0
    }
  }
  return c.subarray(0, degree + 1)
}

function evaluate(coeffs: Uint8Array, x: number) {
  let v = 0
  for (let i = coeffs.length - 1; i >= 0; i--) v = mul(v, x) ^ coeffs[i]
  return v
}

// Erasures are distinct zero-based byte indices, including parity bytes.
export function decode(input: Uint8Array, p: number, erasures: number[] = []) {
  if (!input || !valid(input.length, p)) return null
  if (
    !(Array.isArray(erasures) || ArrayBuffer.isView(erasures)) ||
    !Number.isInteger(erasures.length) ||
    erasures.length > p
  )
    return null
  if (erasures.length) {
    const seen = new Uint8Array(input.length)
    for (const i of erasures) {
      if (!Number.isInteger(i) || i < 0 || i >= input.length || seen[i]) return null
      seen[i] = 1
    }
  }
  const word = Uint8Array.from(input)
  const s = syndromes(word, p)
  if (!s.some(Boolean)) return word.subarray(0, word.length - p)

  // Cancel each known location X by forming S[j+1] + X·S[j].
  // The remaining p - erasures.length syndromes locate unknown errors.
  const filtered = erasures.length ? s.slice() : s
  let remaining = p
  for (const i of erasures) {
    const x = exp[word.length - 1 - i]
    remaining--
    for (let j = 0; j < remaining; j++) filtered[j] = filtered[j + 1] ^ mul(filtered[j], x)
  }
  const unknown = locator(filtered.subarray(0, remaining))
  if (!unknown) return null
  // Multiply the unknown locator by each erasure factor (1 + X·z).
  const c = new Uint8Array(unknown.length + erasures.length)
  c.set(unknown)
  let degree = unknown.length - 1
  for (const i of erasures) {
    const x = exp[word.length - 1 - i]
    for (let j = ++degree; j > 0; j--) c[j] ^= mul(c[j - 1], x)
  }

  // Error evaluator Ω = S · C mod x^p, of degree below the error count.
  const count = c.length - 1
  const omega = new Uint8Array(count)
  for (let i = 0; i < count; i++) {
    for (let j = 0; j <= i; j++) omega[i] ^= mul(s[i - j], c[j])
  }

  // Chien search and Forney correction. At an inverse location x, the
  // denominator x · C'(x) contains just the odd terms in characteristic 2.
  let corrected = 0
  for (let i = 0; i < word.length; i++) {
    const x = exp[255 - (word.length - 1 - i)]
    if (evaluate(c, x)) continue
    let denom = 0
    for (let j = count; j > 0; j--) denom = mul(denom ^ (j & 1 ? c[j] : 0), x)
    if (!denom) return null
    word[i] ^= mul(evaluate(omega, x), inv(denom))
    corrected++
  }
  if (corrected !== count || syndromes(word, p).some(Boolean)) return null
  return word.subarray(0, word.length - p)
}

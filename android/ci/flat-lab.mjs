// Interactive local-only FlatSafeOwner rehearsal. The Android prototype owns
// the D6 secret and the reservation journal. Only public replies enter this UI.
import assert from 'node:assert/strict'
import { randomBytes } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { join } from 'node:path'
import { rehearseD6 } from '../../formal/flat-owner/d6.mjs'

const require = createRequire(new URL('../../app/package.json', import.meta.url))
const qrcode = require('qrcode-generator')
const { concatHex, getAddress, keccak256, toHex } = require('viem')
const audioDir = process.argv[2]
assert(audioDir, 'Usage: node android/ci/flat-lab.mjs <bundled browser audio directory>')
const assets = new Map([
  ['', ['text/html', readFileSync(new URL('./flat-lab.html', import.meta.url))]],
  ['ui.js', ['text/javascript', readFileSync(new URL('./flat-lab-ui.mjs', import.meta.url))]],
  ...['microphone.js', 'microphone.worklet.js'].map(name => [name, ['text/javascript', readFileSync(join(audioDir, name))]]),
])
const prefix = '/' + randomBytes(24).toString('hex') + '/'
let host, pending, state, svg, stopping = false
const unhex = s => s.slice(2)
const row = (1n << 64n) + 1n

// Same fixed widths as Context::domain and Device::registration in core.
// Context contains five full ABI words. In the registration the row is u128,
// the Safe is 20 bytes, the start is u64 and the height is u32.
function registration(live, safe, material) {
  assert.equal(live.length, 322)
  assert.equal(BigInt(live.slice(0, 66)), 31337n)
  assert.equal(BigInt('0x' + live.slice(194, 258)), row)
  const domain = keccak256(concatHex([keccak256(toHex('Winterlock.flat.v1')), live.slice(0, 194)]))
  return unhex(keccak256(concatHex([
    toHex('Winterlock.flat.offline.d6.v1'), domain, toHex(row, { size: 16 }),
    '0x' + live.slice(258), safe, toHex(0n, { size: 8 }), toHex(2, { size: 4 }), '0x' + material,
  ])))
}

function receive(step, details, check) {
  if (stopping) throw new Error('Stopped')
  const request = details.request ?? null
  svg = undefined
  if (request) {
    const code = qrcode(0, 'M')
    code.addData(request, 'Alphanumeric')
    code.make()
    svg = code.createSvgTag({ cellSize: 5 })
  }
  state = { step, request, registration: null, error: null, ...details }
  return new Promise((resolve, reject) => {
    pending = { step, check, resolve, reject, busy: false }
  })
}

async function exercise(material, { live, safe, recipient, payment, client, safeRead, mine }) {
  const fingerprint = registration(live, safe, material)
  const details = {
    registration: fingerprint, material, owner: getAddress('0x' + live.slice(90, 130)), safe, chainId: 31337,
  }
  const fields = [material, unhex(live), unhex(safe)].join(':').toUpperCase()
  await receive('bind', { ...details, request: 'WLF1:B:' + fields }, ack => assert.equal(ack, fingerprint))
  const nonce = () => safeRead('nonce')
  const balance = () => client.getBalance({ address: recipient })
  const before = await balance()
  assert.equal(await nonce(), 0n)
  const tx = async (step, amount, n, retry) => {
    const cancel = step === 'cancel'
    const to = cancel ? safe : recipient
    const action = payment(BigInt(amount), BigInt(n), to)
    const request = 'WLF1:T:' + fields + ':' + n + ':' + Buffer.from(action.tx).toString('hex').toUpperCase()
    const signature = await receive(step, { ...details, recipient: to, valueWei: String(amount), nonce: n, request }, async hex => {
      // An exact retry is checked against the already executed envelope. Never
      // submit or simulate it at the next nonce as if it were a new payment.
      if (retry) return assert.equal(hex, retry)
      const proof = Buffer.from(hex, 'hex')
      assert.equal(BigInt('0x' + hex.slice(0, 64)), row)
      assert.equal(BigInt('0x' + hex.slice(64, 128)), cancel ? 1n : 0n)
      const simulated = await client.simulateContract(action.execution(proof))
      assert.equal(simulated.result, true)
    })
    return { signature, execution: action.execution(Buffer.from(signature, 'hex')) }
  }

  const first = await tx('pay', 1, 0)
  await mine(client.writeContract(first.execution))
  assert.equal(await nonce(), 1n)
  assert.equal(await balance(), before + 1n)
  await tx('retry', 1, 0, first.signature)
  const held = await tx('hold', 3, 1)
  assert.equal(await nonce(), 1n)
  const cancel = await tx('cancel', 0, 1)
  await mine(client.writeContract(cancel.execution))
  assert.equal(await nonce(), 2n)
  assert.equal(await balance(), before + 1n)
  await assert.rejects(client.simulateContract(held.execution), /InvalidProof|0x09bde339/)
  return { ...details, recipient, finalNonce: '2', paymentWei: '1', exactRetry: true, cancellation: true, heldRejected: true }
}

async function run() {
  const material = await receive('material', {}, hex => assert(!/^0+$/.test(hex)))
  const result = await rehearseD6({
    create: () => '0x' + material,
    exercise: context => exercise(material, context),
  })
  state = { step: 'done', request: null, error: null, ...result }
}

async function reply(req, send) {
  const input = pending
  if (!input || input.busy) return send(409, { error: 'The current step has changed.' })
  let raw = ''
  for await (const chunk of req) {
    if (raw.length + chunk.length > 4096) return send(413, { error: 'Reply too long.' })
    raw += chunk.toString('utf8')
  }
  let body
  try { body = JSON.parse(raw) } catch { return send(400, { error: 'Expected JSON.' }) }
  if (input !== pending || input.busy || body?.step !== input.step) return send(409, { error: 'Check the current step.' })
  const hex = typeof body.hex === 'string' ? body.hex.trim().replace(/^0x/i, '').toLowerCase() : ''
  const bytes = ['material', 'bind'].includes(input.step) ? 32 : 1704
  if (hex.length !== bytes * 2 || !/^[0-9a-f]+$/.test(hex)) return send(400, { error: 'Expected ' + bytes + ' bytes in hex.' })
  input.busy = true
  try {
    await input.check(hex)
  } catch {
    input.busy = false
    return send(400, { error: 'Reply rejected. Check the phone and retry this same step.' })
  }
  pending = undefined
  svg = undefined
  state = { step: input.step === 'material' ? 'preparing' : 'checking', request: null, error: null }
  input.resolve(hex)
  send(200, { ok: true })
}

const server = createServer(async (req, res) => {
  const send = (code, data, mime = 'application/json') => {
    res.writeHead(code, {
      'Content-Type': mime + '; charset=utf-8', 'Cache-Control': 'no-store', 'Referrer-Policy': 'no-referrer',
      'X-Content-Type-Options': 'nosniff', 'Permissions-Policy': 'microphone=(self), camera=()',
      'Content-Security-Policy': "default-src 'none'; script-src 'self'; worker-src 'self'; connect-src 'self'; img-src 'self'; style-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
    })
    res.end(mime === 'application/json' ? JSON.stringify(data) : data)
  }
  const origin = req.headers.origin
  if (req.headers.host !== host || !req.url.startsWith(prefix) ||
      ((origin !== undefined || req.method === 'POST') && origin !== 'http://' + host))
    return send(403, { error: 'Forbidden' })
  const path = req.url.slice(prefix.length)
  if (req.method === 'GET') {
    if (path === 'state') return send(200, state)
    if (svg && path === state.step + '.svg') return send(200, svg, 'image/svg+xml')
    const asset = assets.get(path)
    if (asset) return send(200, asset[1], asset[0])
  }
  if (req.method === 'POST' && path === 'reply' && /^application\/json(?:;|$)/i.test(req.headers['content-type'] ?? '')) {
    try { await reply(req, send) } catch { if (!res.headersSent) send(400, { error: 'Incomplete reply.' }) }
    return
  }
  send(404, { error: 'Not found' })
})

server.listen(Number(process.env.PORT ?? 0), '127.0.0.1', () => {
  host = '127.0.0.1:' + server.address().port
  console.log('http://' + host + prefix)
  run().catch(error => {
    if (stopping) return
    state = { step: 'failed', request: null, error: 'The local rehearsal failed. Stop this lab and check the local build.' }
    console.error('Flat rehearsal stopped.', error.name, error.shortMessage ?? error.code ?? 'Check local Anvil and contract artifacts.')
  })
})
for (const signal of ['SIGINT', 'SIGTERM']) process.once(signal, () => {
  stopping = true
  pending?.reject(new Error('Stopped'))
  server.close()
  server.closeAllConnections()
})

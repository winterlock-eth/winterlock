// Integration test on Anvil (31337). The phone owns the manager. The phone or browser owns
// the D6 transaction key and journal. The server sees only public replies.
import assert from 'node:assert/strict'
import { randomBytes } from 'node:crypto'
import { readFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { createRequire } from 'node:module'
import { join } from 'node:path'
import { startFlatLocal } from '../../app/scripts/flat-local.mjs'
import { EMPTY_HEAD, flatBootstrap } from '../../app/src/lib/flat-bootstrap.ts'
import { flat_operation_digest, stateless_verify } from '../../app/src/wasm/core.js'
import { deployD6Safe } from '../../formal/flat-owner/d6.mjs'
import { fact, journal } from '../../formal/flat-owner/receipts.mjs'

const require = createRequire(new URL('../../app/package.json', import.meta.url))
const qrcode = require('qrcode-generator')
const { concatHex, encodeAbiParameters, hexToBytes, keccak256, parseAbiParameters, toHex, zeroHash } = require('viem')
const audioDir = process.argv[2]
assert(audioDir, 'Usage: node android/ci/flat-lab.mjs <bundled browser audio directory>')
const assets = new Map([
  ['', ['text/html', readFileSync(new URL('./flat-lab.html', import.meta.url))]],
  ['ui.js', ['text/javascript', readFileSync(new URL('./flat-lab-ui.mjs', import.meta.url))]],
  ['core.js', ['text/javascript', readFileSync(new URL('../../app/src/wasm/core.js', import.meta.url))]],
  ['core_bg.wasm', ['application/wasm', readFileSync(new URL('../../app/src/wasm/core_bg.wasm', import.meta.url))]],
  ...['hot.js', 'microphone.js', 'microphone.worklet.js'].map(name => [name, ['text/javascript', readFileSync(join(audioDir, name))]]),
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
  if (request && (details.cold || step === 'pair')) {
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

async function enroll(local, setup) {
  const { leanSphincsF, d6 } = local.manifest.profiles
  const cold = setup.startsWith('43')
  const manager = setup.slice(2, 66)
  const publicKey = '0x' + manager
  const fixture = await deployD6Safe(local, publicKey)
  const { chain, owner, safe, read, write, context, creation, safeRead } = fixture
  assert.equal(chain, 31337n)
  assert.equal(await safeRead('nonce'), 0n)
  const logs = journal(chain, owner)
  const first = logs.begin(creation, [1n, 0n, leanSphincsF.id, publicKey])
  const bootstrap = flatBootstrap(31337, owner, leanSphincsF.id, publicKey)
  const root = await context(0n)
  assert.equal(bootstrap.stamp, first.stamp)
  assert.equal(toHex(root.slice(128)), first.stamp)
  assert.deepEqual(await read('head', 1n), EMPTY_HEAD)
  assert.equal(await read('active', d6.id), false)
  const details = { cold, manager, root: unhex(toHex(root)), owner, safe, chainId: 31337 }
  const material = cold ? setup.slice(66) : await receive('tree', details, hex => assert(!/^0+$/.test(hex)))
  const key = { profile: d6.id, material: '0x' + material, scope: safe, start: 0n, height: 2, rights: 8 }
  const tuple = [key.profile, key.material, safe, key.start, key.height, key.rights]
  const stamp = bootstrap.grantStamp(row, EMPTY_HEAD, key)
  const expected = concatHex([toHex(root.slice(0, 96)), toHex(row, { size: 32 }), stamp])
  const request = ['WLF2', 'P', cold ? 'C' : 'H', manager, details.root, unhex(safe), material].join(':').toUpperCase()
  const paired = { ...details, material, registration: registration(expected, safe, material) }

  // Check BOTH proofs against locally reconstructed statements and the deployed
  // owner's digest getters before submitting either. The manager grants the D6
  // row directly. No host issuer, secondary owner or reusable payment key.
  const digest = async (op, types, args, expectedDigest) => {
    const body = hexToBytes(encodeAbiParameters(parseAbiParameters(types), args))
    const result = flat_operation_digest(root, op, body)
    assert.equal(toHex(result), await expectedDigest)
    return result
  }
  // The reply is both proofs, then the deadline both name: a big-endian uint64
  // the phone chose by its own clock. Hex offsets: one proof is 4,660 bytes.
  const split = 4660 * 2
  const deadline = hex => BigInt('0x' + hex.slice(2 * split))
  const proofs = await receive('pair', { ...paired, request }, async hex => {
    const until = deadline(hex)
    // Refuse a deadline the next block cannot meet: a phone clock behind, or a stale reply.
    assert(until > (await local.client.getBlock()).timestamp)
    const configure = await digest(0, 'bytes32,bool,uint64', [d6.id, true, until], read('configureDigest', 0n, d6.id, true, until))
    const grant = await digest(1, 'uint128,bytes32,uint64,uint64,bytes32,bytes32,address,uint64,uint8,uint8,uint64',
      [row, zeroHash, 0n, 0n, ...tuple, until], read('editDigest', 0n, row, tuple, false, until))
    const pk = hexToBytes(publicKey)
    assert(stateless_verify(pk, configure, Buffer.from(hex.slice(0, split), 'hex')))
    assert(stateless_verify(pk, grant, Buffer.from(hex.slice(split, 2 * split), 'hex')))
  })
  const signed = (from, to) => ({ deadline: deadline(proofs), proof: '0x' + proofs.slice(from, to) })
  logs.configure(await write('configure', 0n, d6, true, signed(0, split), 0n), d6.id)
  const receipt = await write('edit', 0n, row, tuple, signed(split, 2 * split), '0x', 0n)
  const installed = logs.install(receipt, row, tuple, first.stamp, fact(1, leanSphincsF.id), zeroHash)
  assert.equal(installed.stamp, stamp)
  assert.equal((await read('rowAt', row - 1n)).stamp, zeroHash)
  assert.equal((await read('head', 1n)).writes, 1n)
  const live = toHex(await context(row))
  assert.equal(live, expected)
  assert.equal(registration(live, safe, material), paired.registration)
  return exercise(paired, live, fixture, local.client)
}

async function exercise(details, live, { safe, recipient, payment, safeRead, mine }, client) {
  const fields = [details.material, unhex(live), unhex(safe)].join(':').toUpperCase()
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
  const setup = await receive('material', {}, hex => {
    const cold = hex.startsWith('43')
    assert(cold || hex.startsWith('48'))
    assert(!/^0+$/.test(hex.slice(2, 66)))
    assert.equal(/^0+$/.test(hex.slice(66)), !cold)
  })
  const local = await startFlatLocal()
  try {
    const result = await enroll(local, setup)
    state = { step: 'done', request: null, error: null, ...result }
  } finally {
    local.proc.kill()
  }
}

async function reply(req, send) {
  const input = pending
  if (!input || input.busy) return send(409, { error: 'The current step has changed.' })
  let raw = ''
  for await (const chunk of req) {
    if (raw.length + chunk.length > 19000) return send(413, { error: 'Reply too long.' })
    raw += chunk.toString('utf8')
  }
  let body
  try { body = JSON.parse(raw) } catch { return send(400, { error: 'Expected JSON.' }) }
  if (input !== pending || input.busy || body?.step !== input.step) return send(409, { error: 'Check the current step.' })
  const hex = typeof body.hex === 'string' ? body.hex.trim().replace(/^0x/i, '').toLowerCase() : ''
  const bytes = { material: 65, tree: 32, pair: 9328 }[input.step] ?? 1704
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
      'Content-Type': mime === 'application/wasm' ? mime : mime + '; charset=utf-8', 'Cache-Control': 'no-store', 'Referrer-Policy': 'no-referrer',
      'X-Content-Type-Options': 'nosniff', 'Permissions-Policy': 'microphone=(self), camera=()',
      'Content-Security-Policy': "default-src 'none'; script-src 'self' 'wasm-unsafe-eval'; worker-src 'self'; connect-src 'self'; img-src 'self'; style-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'",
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

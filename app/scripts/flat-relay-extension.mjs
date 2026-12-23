// Sponsored setup and payment in the packaged side panel of the ordinary wallet,
// against a local relayer on loopback Anvil. The relayer's browser check starts
// both and supplies the environment below (see e2e/flat-relay.spec.ts).
//
// Two loopback proxies stand between the panel and its endpoints. One passes
// only RPC reads, so the panel never writes to the chain itself. The other can
// withhold or drop one relayer response. The browser restarts while a payment
// is pending, and the panel then resolves it from the chain or resends the same
// signed bytes. Run with Node's --experimental-transform-types.
import assert from 'node:assert/strict'
import { once } from 'node:events'
import { mkdtempSync, rmSync } from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { expect } from '@playwright/test'
import { createPublicClient, formatEther, getAddress, http, parseAbi, parseEther, parseEventLogs, zeroHash } from 'viem'
import { rowStampSlot } from './flat-local.mjs'
import { buildLocalExtension, el, openSidePanel } from './flat-panel.mjs'

const { VITE_FLAT_RPC: rpc, VITE_FLAT_RELAYER: relayer, FLAT_TEST_SPONSOR, FLAT_TEST_SENDER, FLAT_TEST_RECEIVER } = process.env
for (const url of [rpc, relayer]) assert.match(url ?? '', /^http:\/\/127\.0\.0\.1:[0-9]+$/)
assert.ok(FLAT_TEST_SPONSOR && FLAT_TEST_SENDER && FLAT_TEST_RECEIVER)

const PASSWORD = 'disposable local test'
// Reads only. The relayer signs and sends from its own accounts.
const READS = new Set(['web3_clientVersion', 'eth_chainId', 'eth_getCode', 'eth_call', 'eth_blockNumber',
  'eth_getBalance', 'eth_getStorageAt', 'eth_gasPrice', 'eth_getBlockByNumber', 'eth_getBlockByHash',
  'eth_getTransactionByHash', 'eth_getTransactionReceipt', 'eth_getLogs', 'eth_estimateGas', 'eth_feeHistory',
  'eth_maxPriorityFeePerGas'])
const SKIP = new Set(['host', 'connection', 'content-length', 'content-encoding', 'transfer-encoding', 'keep-alive'])
const CORS = { 'access-control-allow-origin': '*', 'content-type': 'application/json' }
const failures = []
let reads = 0

async function forward(target, req, body) {
  const headers = Object.fromEntries(Object.entries(req.headers).filter(([k]) => !SKIP.has(k)))
  const response = await fetch(target + req.url, {
    method: req.method, headers, redirect: 'manual', body: req.method === 'POST' ? body : undefined,
  })
  return {
    status: response.status,
    headers: Object.fromEntries([...response.headers].filter(([k]) => !SKIP.has(k))),
    body: Buffer.from(await response.arrayBuffer()),
  }
}

function reply(res, { status, headers, body }) {
  res.writeHead(status, headers)
  res.end(body)
}

const lost = error => ({ status: 503, headers: CORS, body: JSON.stringify({ error }) })

async function proxy(handle) {
  const sockets = new Set()
  const server = createServer(async (req, res) => {
    try {
      const chunks = []
      for await (const chunk of req) chunks.push(chunk)
      await handle(req, Buffer.concat(chunks), res)
    } catch (e) {
      failures.push('Proxy: ' + e.message)
      res.destroy()
    }
  })
  server.on('connection', socket => {
    sockets.add(socket)
    socket.on('close', () => sockets.delete(socket))
  })
  server.listen(0, '127.0.0.1')
  await once(server, 'listening')
  return {
    url: 'http://127.0.0.1:' + server.address().port,
    close() {
      for (const socket of sockets) socket.destroy()
      return new Promise(resolve => server.close(resolve))
    },
  }
}

// Only the test talks to Anvil directly: checks and storage edits.
const client = createPublicClient({ transport: http(rpc), cacheTime: 0 })
const dir = mkdtempSync(join(tmpdir(), 'flat-relay-ext-'))
const profile = join(dir, 'profile')
const out = join(dir, 'package')
/** Relayer POSTs the panel made: path, exact body, and the relayer's answer if it got the request. */
const posts = []
/** One-time handling of the next POST to a path: lose the answer, hold it, or never deliver. */
const plan = new Map()
let rpcProxy, relayProxy, browser, panel
try {
  rpcProxy = await proxy(async (req, body, res) => {
    if (req.method === 'POST') {
      for (const { method } of [JSON.parse(String(body))].flat()) {
        if (!READS.has(method)) {
          failures.push('Unexpected browser RPC ' + method)
          return res.destroy()
        }
        reads++
      }
    }
    reply(res, await forward(rpc, req, body))
  })
  relayProxy = await proxy(async (req, body, res) => {
    const path = new URL(req.url, relayer).pathname
    // Preflight requests pass. Only the POST itself takes the planned action.
    const action = req.method === 'POST' ? plan.get(path) : undefined
    if (action) plan.delete(path)
    const post = { path, body: String(body) }
    if (req.method === 'POST') posts.push(post)
    if (action === 'drop') return reply(res, lost('Lost before delivery'))
    const answer = await forward(relayer, req, body)
    if (req.method === 'POST') Object.assign(post, { status: answer.status, json: JSON.parse(String(answer.body)) })
    if (action === 'lose') return reply(res, lost('Lost ' + path + ' response'))
    if (action === 'hold') return // Closed with the browser.
    reply(res, answer)
  })
  const sent = path => posts.filter(p => p.path === path)

  buildLocalExtension(out, { wallet: true, rpc: rpcProxy.url, relayer: relayProxy.url })
  async function open() {
    ({ browser, panel } = await openSidePanel(profile, out))
  }
  async function restart() {
    assert.deepEqual(panel.problems, [])
    panel.close()
    await browser.close()
    await open()
    await panel.until(el('password') + ' !== null', 'locked after restart')
    await set('password', PASSWORD)
    await panel.click('unlock')
  }
  const value = id => panel.eval(el(id) + '.dataset.value')
  const set = (id, text) => panel.eval(`${el(id)}.value = ${JSON.stringify(text)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  const hold = async id => {
    await panel.until(`${el(id)} && !${el(id)}.disabled`, id)
    await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
  }
  const error = text => panel.until(`${el('error')}?.textContent.includes(${JSON.stringify(text)})`, text, 90_000)
  // Each payment signature is a plaintext key-log record (lib/keylog.ts).
  const signatures = () => panel.eval(`new Promise((resolve, reject) => {
    const open = indexedDB.open('winterlock')
    open.onerror = () => reject(open.error)
    open.onsuccess = () => {
      const db = open.result
      const all = db.transaction('stateless').objectStore('stateless').getAll()
      all.onsuccess = () => {
        resolve(all.result.filter(r => r.kind === 'flat-payment').length)
        db.close()
      }
      all.onerror = () => reject(all.error)
    }
  })`)

  // Setup through the relayer. The chain accepts it, but the first answer is lost.
  await open()
  await panel.click('welcome-create')
  await panel.until("location.hash === '#/setup/start/create'", 'creation route')
  await panel.until(el('lock-choice-password') + ' !== null', 'passkey or password')
  await panel.click('lock-choice-password')
  await panel.until(el('password-new') + ' !== null', 'fresh vault')
  for (const id of ['password-new', 'password-again']) await set(id, PASSWORD)
  await panel.click('password-set')
  await panel.until(el('wallet-confirm') + ' !== null', 'review', 90_000)
  const safe = getAddress(await value('wallet-safe'))
  const owner = getAddress(await value('wallet-owner'))
  assert.equal(await client.getCode({ address: safe }), undefined)
  plan.set('/flat/setup', 'lose')
  await hold('wallet-confirm')
  await error('Lost /flat/setup response')
  assert.equal(sent('/flat/setup').length, 1)
  const [{ json: setup }] = sent('/flat/setup')
  assert.equal(setup.safe, safe)
  assert.equal(setup.owner, owner)
  const funding = await client.getTransaction({ hash: setup.txHash })
  assert.equal(getAddress(funding.from), FLAT_TEST_SPONSOR)
  assert.equal(funding.value, parseEther('1'))
  assert.equal((await client.getTransactionReceipt({ hash: setup.txHash })).status, 'success')
  // Reopening reviews the same identity and finds its registration without asking again.
  await panel.eval("window.previousReview = " + el('wallet-confirm') + "; location.hash = '#/'")
  await panel.until(el('wallet-confirm') + ' !== null && ' + el('wallet-confirm') + ' !== window.previousReview', 'resumed review')
  assert.equal(await value('wallet-safe'), safe)
  assert.equal(await value('wallet-owner'), owner)
  await hold('wallet-confirm')
  // the panel over Home ends on "Your wallet is ready." once the wallet is read (screens/ready-over.tsx)
  await panel.until(el('ready-over-done') + ' !== null', 'wallet ready', 90_000)
  await panel.click('ready-over-done')
  await panel.until(el('safe') + ' !== null && ' + el('ready-over') + ' === null', 'wallet home')
  assert.equal(sent('/flat/setup').length, 1)
  assert.equal(await value('balance-figure'), String(parseEther('1')))
  console.log('Sponsored setup in the side panel passed after a lost relayer answer.')

  const to = '0x2222222222222222222222222222222222222222'
  const balance = address => client.getBalance({ address, blockTag: 'latest' })
  const nonce = () => client.readContract({ address: safe, abi: parseAbi(['function nonce() view returns (uint256)']), functionName: 'nonce' })
  async function review(amount) {
    await panel.click('new-transfer')
    await panel.until(el('amount-input') + ' !== null', 'transfer form')
    await set('to-input', to)
    await set('amount-input', amount)
    await panel.click('review')
    await panel.until(el('hold-send') + ' !== null', 'review', 90_000)
    const quote = sent('/quote').at(-1).json
    assert.equal(quote.safe, safe)
    assert.equal(quote.safeTx.refundReceiver, FLAT_TEST_RECEIVER)
    assert.ok(BigInt(quote.total) > 0n)
    // the maximum fee, rounded up for reading, exact in its data-value and title
    assert.equal(await panel.eval(el('relayer-cost') + '.querySelector("[data-value]").dataset.value'), String(BigInt(quote.total)))
    assert.equal(await panel.eval(el('relayer-cost') + '.querySelector("[data-value]").title'), formatEther(BigInt(quote.total)) + ' ETH')
  }
  async function verify(id, amount, before) {
    const hash = await panel.eval(el('done') + '.dataset.hash')
    const receipt = await client.getTransactionReceipt({ hash })
    assert.equal(getAddress(receipt.from), FLAT_TEST_SENDER)
    assert.equal(getAddress(receipt.to), safe)
    assert.equal(receipt.status, 'success')
    const [event, ...others] = parseEventLogs({
      abi: parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)']),
      logs: receipt.logs.filter(l => getAddress(l.address) === safe),
    })
    assert.equal(others.length, 0)
    assert.equal(event.args.txHash, id)
    const fee = event.args.payment
    assert.ok(fee > 0n)
    assert.equal(await panel.eval(el('paid-to') + '.dataset.value'), to)
    assert.equal(await balance(to), before.to + parseEther(amount))
    assert.equal(await balance(FLAT_TEST_RECEIVER), before.fee + fee)
    assert.equal(await balance(safe), before.safe - parseEther(amount) - fee)
    return hash
  }
  const balances = async () => ({ to: await balance(to), fee: await balance(FLAT_TEST_RECEIVER), safe: await balance(safe) })

  // The device row changes after review. Signing rechecks it and refuses before any signature.
  await review('0.2')
  const DEVICE = 1n << 64n
  const ROW_ABI = parseAbi([
    'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
    'struct Row { Key key; bytes32 stamp; uint64 era; uint64 epoch; }',
    'function rowAt(uint128 row) view returns (Row)',
  ])
  const row = () => client.readContract({ address: owner, abi: ROW_ABI, functionName: 'rowAt', args: [DEVICE] })
  const stamp = rowStampSlot(DEVICE)
  const registration = await client.getStorageAt({ address: owner, slot: stamp })
  assert.equal(registration, (await row()).stamp)
  assert.notEqual(registration, zeroHash)
  const setStamp = value => client.request({ method: 'anvil_setStorageAt', params: [owner, stamp, value] })
  await setStamp(zeroHash)
  assert.equal((await row()).stamp, zeroHash)
  await hold('hold-send')
  await error('no longer authorized')
  assert.equal(await signatures(), 0)
  assert.equal(sent('/transactions').length, 0)
  assert.equal(await panel.eval(el('send-pending') + ' === null'), true)
  await setStamp(registration)
  await panel.click('edit-payment')
  await panel.click('review')
  await panel.until(el('hold-send') + ' !== null', 'review again', 90_000)
  console.log('Signing rechecked the device registration after review.')

  // The relayer includes the payment, but the browser closes before the panel
  // hears back. After a restart the panel checks the chain and never resends.
  let before = await balances()
  plan.set('/transactions', 'hold')
  await hold('hold-send')
  await expect.poll(() => sent('/transactions')[0]?.json?.id, { timeout: 90_000 }).toBeTruthy()
  const [first] = sent('/transactions')
  assert.equal(first.status, 200, first.json.error)
  await expect.poll(nonce, { timeout: 90_000 }).toBe(1n)
  await restart()
  await panel.until(el('send-pending') + ' !== null', 'pending payment after restart', 90_000)
  assert.equal(await value('pending-hash'), first.json.id)
  assert.equal(await panel.eval(el('retry-payment') + ' === null'), true)
  await panel.click('check-receipt')
  await panel.until(el('done') + '?.dataset.status === "paid"', 'verified receipt', 90_000)
  const paid = await verify(first.json.id, '0.2', before)
  assert.equal(sent('/transactions').length, 1)
  assert.equal(await signatures(), 1)
  console.log('A payment included while the browser was closed resolved from the chain after a restart.')

  // The request never reaches the relayer. After a restart the chain shows the
  // nonce open, and the panel resends the identical signed bytes.
  before = await balances()
  await review('0.05')
  plan.set('/transactions', 'drop')
  await hold('hold-send')
  await panel.until(el('send-pending') + ' !== null', 'pending payment', 90_000)
  const pending = await value('pending-hash')
  await restart()
  await panel.until(el('send-pending') + ' !== null', 'pending payment after restart', 90_000)
  assert.equal(await value('pending-hash'), pending)
  await panel.click('check-receipt')
  await error('still open')
  assert.equal(await nonce(), 1n)
  await hold('retry-payment')
  await panel.until(`${el('done')}?.dataset.status === "paid" && ${el('done')}.dataset.hash !== ${JSON.stringify(paid)}`, 'resent payment', 90_000)
  const [dropped, resent] = sent('/transactions').slice(1)
  assert.equal(dropped.json, undefined)
  assert.equal(resent.body, dropped.body)
  assert.equal(resent.json.id, pending)
  await verify(pending, '0.05', before)
  assert.equal(await nonce(), 2n)
  assert.equal(await signatures(), 2)
  assert.equal(sent('/transactions').length, 3)
  console.log('A payment lost before delivery was resent with the same signed bytes after a restart.')
  // Activity lists both resolved payments and the sponsor's funding.
  await panel.click('activity-action')
  await panel.until(el('activity-list') + ' !== null', 'activity')
  assert.deepEqual(await panel.eval(`[...document.querySelectorAll('[data-testid="activity-row"]')]
    .map(r => r.dataset.kind + ' ' + r.querySelector('[data-testid="activity-amount"][data-value]').dataset.value)`),
  [`sent ${parseEther('0.05')}`, `sent ${parseEther('0.2')}`, `received ${parseEther('1')}`])

  assert.deepEqual(panel.problems, [])
  assert.deepEqual(failures, [])
  assert.ok(reads > 0)
  console.log('Sponsored side panel setup, payment, restart with a pending payment and its resolution passed.')
} catch (e) {
  if (panel) console.error(panel.problems, failures, await panel.eval('document.body.innerText.slice(0, 1000)').catch(() => 'closed'))
  throw e
} finally {
  panel?.close()
  await browser?.close()
  await relayProxy?.close()
  await rpcProxy?.close()
  rmSync(dir, { recursive: true, force: true })
}

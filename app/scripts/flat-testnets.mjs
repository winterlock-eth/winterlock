// The flat wallet on a test network, end to end without a public network (#273): a loopback Anvil
// with Base Sepolia's chain id and its pinned code at the real addresses (flat-testnet-local.mjs),
// a relayer checkout's testnet mode on it (RELAYER_DIR, flat-testnet-relayer.mjs) with one free
// setup a day and Base Sepolia's first ETH, and the packaged side panel of a development build with
// VITE_FLAT_NETWORKS=testnets.
//
//   1. a new wallet chooses Base Sepolia (preselected), sees the relayer's terms, among them the
//      first ETH and test USDC, and is set up through the relayer: the Safe, empty before, holds
//      exactly the granted wei and 2 test USDC after the setup transaction, and Home lists both;
//      its address shows Base Sepolia on Receive;
//   2. a payment through the relayer, its fee in ETH paid from that first ETH alone; on the
//      pending screen it says it paid, checks again by itself, and once blocks are mined past its
//      confirmation shows it paid without a click;
//   3. a second browser profile finds the day's setups used up: the relayer's 429 shows as one
//      plain sentence, and holding again sends nothing and signs nothing until its Retry-After.
//
// The panel reads the chain through a proxy that passes reads only, and any https request it
// makes fails the run. Run with Node's --experimental-transform-types (npm run flat:testnets).
// Relayer output stays out of the log unless FLAT_TESTNETS_VERBOSE=1. FLAT_TESTNETS_SHOTS=<dir>
// keeps screenshots of Home, the pending screen and the paid payment there.
import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { once } from 'node:events'
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { createServer } from 'node:http'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createInterface } from 'node:readline'
import { expect } from '@playwright/test'
import { getAddress, parseAbi, parseEther, parseEventLogs, toHex } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { buildLocalExtension, el, openSidePanel } from './flat-panel.mjs'
import { startTestnetCopy } from './flat-testnet-local.mjs'

const RELAYER_DIR = process.env.RELAYER_DIR
assert.ok(RELAYER_DIR, 'Set RELAYER_DIR to a relayer checkout with testnet mode.')
const PASSWORD = 'disposable local test'
const CHAIN = 84532
/** The relayer's first ETH, given with one setup a day. Anvil's gas price (its tip alone is 1 gwei)
 * is far above Base Sepolia's, so Base Sepolia's 0.0025 ETH would barely cover one payment's fee
 * here (0.0023 ETH on 2026-12-15): 0.01 ETH covers about four, as the default does there. */
const FIRST_ETH = parseEther('0.01')
/** The payment: what the first ETH covers besides the relayer's fee. */
const PAYMENT = parseEther('0.0001')
/** The relayer's first balance: 2 test USDC (its FIRST_BALANCE_USDC), from the setup account. */
const FIRST_USDC = 2_000_000n
/** The pending screen's own recheck (src/screens/wallet-send.tsx, RECHECK_MS), and some slack. */
const RECHECK_MS = 20_000
const verbose = process.env.FLAT_TESTNETS_VERBOSE === '1'
const SHOTS = process.env.FLAT_TESTNETS_SHOTS
const READS = new Set(['eth_chainId', 'eth_getCode', 'eth_call', 'eth_blockNumber', 'eth_getBalance', 'eth_getStorageAt',
  'eth_gasPrice', 'eth_getBlockByNumber', 'eth_getBlockByHash', 'eth_getTransactionByHash', 'eth_getTransactionReceipt',
  'eth_getLogs', 'eth_estimateGas', 'eth_feeHistory', 'eth_maxPriorityFeePerGas'])
const SKIP = new Set(['host', 'connection', 'content-length', 'content-encoding', 'transfer-encoding', 'keep-alive'])
const failures = []
let reads = 0

async function proxy(target, check) {
  const sockets = new Set()
  const server = createServer(async (req, res) => {
    try {
      const chunks = []
      for await (const chunk of req) chunks.push(chunk)
      const body = Buffer.concat(chunks)
      if (check && !check(req, body)) return res.destroy()
      const headers = Object.fromEntries(Object.entries(req.headers).filter(([k]) => !SKIP.has(k)))
      const answer = await fetch(target + req.url, { method: req.method, headers, redirect: 'manual', body: req.method === 'POST' ? body : undefined })
      const text = Buffer.from(await answer.arrayBuffer())
      server.emit('answered', { req, body, status: answer.status, headers: answer.headers, text })
      res.writeHead(answer.status, Object.fromEntries([...answer.headers].filter(([k]) => !SKIP.has(k))))
      res.end(text)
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
    server, url: 'http://127.0.0.1:' + server.address().port,
    close() {
      for (const socket of sockets) socket.destroy()
      return new Promise(resolve => server.close(resolve))
    },
  }
}

async function freePort() {
  const s = createServer().listen(0, '127.0.0.1')
  await once(s, 'listening')
  const { port } = s.address()
  await new Promise(resolve => s.close(resolve))
  return port
}

/** The relayer checkout's testnet mode on the local copy, until its first line says it listens. */
async function startRelayer(rpc, keys, standIns) {
  const port = await freePort()
  const env = {
    ...Object.fromEntries(Object.entries(process.env).filter(([k]) => !k.startsWith('RELAYER_') && !k.startsWith('VITE_'))),
    RELAYER_DIR, RELAYER_MODE: 'testnet', RELAYER_ENV_FILE: join(dir, 'no-env-file'), RELAYER_HOST: '127.0.0.1',
    RELAYER_PORT: String(port), RELAYER_DB: join(dir, 'relayer', 'relayer.sqlite'),
    [`RELAYER_RPC_${CHAIN}`]: rpc, RELAYER_SENDER_KEY: keys.sender, RELAYER_SETUP_KEY: keys.setup, RELAYER_FEE_ACCOUNT: keys.fee,
    // one free setup a day, so that a second wallet meets the cap; the first ETH comes from the
    // setup account's ETH, and its test USDC from the copy's stand-in at the real address
    [`RELAYER_SETUPS_PER_DAY_${CHAIN}`]: '1', [`RELAYER_FIRST_BALANCES_PER_DAY_${CHAIN}`]: '1',
    [`RELAYER_FIRST_ETH_WEI_${CHAIN}`]: String(FIRST_ETH), [`RELAYER_FIRST_ETH_PER_DAY_${CHAIN}`]: '1',
    ...standIns,
  }
  const child = spawn(process.execPath, ['scripts/flat-testnet-relayer.mjs'], { env, stdio: ['ignore', 'pipe', 'pipe'] })
  const lines = []
  child.stderr.on('data', d => { lines.push(String(d)); if (verbose) process.stderr.write(d) })
  const output = createInterface({ input: child.stdout })
  const ready = (async () => {
    for await (const line of output) {
      lines.push(line)
      if (verbose) console.log('relayer: ' + line)
      if (line.startsWith('relayer on http://127.0.0.1:')) return
    }
    throw new Error('The relayer stopped before it listened')
  })()
  const timeout = new Promise((_, fail) => setTimeout(() => fail(new Error('The relayer did not start in 90 s')), 90_000).unref())
  try {
    await Promise.race([ready, timeout])
  } catch (e) {
    child.kill()
    throw new Error(e.message + (verbose ? '' : ' (FLAT_TESTNETS_VERBOSE=1 shows its output)'))
  }
  // keep reading, so that its output never blocks it
  void ready.then(async () => { for await (const line of output) { lines.push(line); if (verbose) console.log('relayer: ' + line) } }).catch(() => {})
  return { child, url: 'http://127.0.0.1:' + port, lines }
}

const dir = mkdtempSync(join(tmpdir(), 'flat-testnets-'))
const out = join(dir, 'package')
let chain, relayer, rpcProxy, relayProxy, browser, panel
try {
  chain = await startTestnetCopy(CHAIN)
  const { client } = chain
  const keys = { sender: generatePrivateKey(), setup: generatePrivateKey(), fee: getAddress(toHex(crypto.getRandomValues(new Uint8Array(20)))) }
  const setupAccount = privateKeyToAccount(keys.setup).address
  const senderAccount = privateKeyToAccount(keys.sender).address
  for (const address of [setupAccount, senderAccount])
    await client.request({ method: 'anvil_setBalance', params: [address, toHex(parseEther('100'))] })
  // the setup account's test USDC, for one first balance and more
  await chain.giveUsdc(setupAccount, 10n * FIRST_USDC)
  relayer = await startRelayer(chain.url, keys, chain.relayerEnv)

  // The panel's endpoints: chain reads only, and the relayer with each POST and answer recorded.
  rpcProxy = await proxy(chain.url, (req, body) => {
    if (req.method !== 'POST') return true
    for (const { method } of [JSON.parse(String(body))].flat()) {
      if (!READS.has(method)) {
        failures.push('Unexpected browser RPC ' + method)
        return false
      }
      reads++
    }
    return true
  })
  relayProxy = await proxy(relayer.url)
  const posts = []
  relayProxy.server.on('answered', ({ req, body, status, headers, text }) => {
    if (req.method === 'POST') posts.push({ path: req.url, body: String(body), status, retryAfter: headers.get('retry-after'), json: JSON.parse(String(text)) })
  })
  const sent = path => posts.filter(p => p.path === path)

  // A development build for the test networks: the relayer and Base Sepolia's RPC on loopback; the
  // other networks' RPCs point at a closed port, so nothing reaches a public endpoint.
  buildLocalExtension(out, {
    wallet: true, rpc: '', relayer: relayProxy.url,
    env: { VITE_FLAT_NETWORKS: 'testnets', VITE_FLAT_RPC_84532: rpcProxy.url, VITE_FLAT_RPC_421614: 'http://127.0.0.1:9', VITE_FLAT_RPC_11155111: 'http://127.0.0.1:9' },
  })
  const manifest = JSON.parse(readFileSync(join(out, 'manifest.json'), 'utf8'))
  assert.equal(manifest.name, 'Winterlock (Test networks)')
  assert.equal(manifest.key, undefined)
  assert.equal(manifest.content_scripts, undefined)
  assert.deepEqual(JSON.parse(readFileSync(join(out, 'networks.json'), 'utf8')), { testnets: [], mainnets: [], ids: [], flatTestnets: true })

  /** With FLAT_TESTNETS_SHOTS: the whole panel, below its fold too, as <dir>/<name>.png. */
  const shot = async name => {
    if (!SHOTS) return
    mkdirSync(SHOTS, { recursive: true })
    const { cssContentSize: size } = await panel.send('Page.getLayoutMetrics')
    const { data } = await panel.send('Page.captureScreenshot', {
      format: 'png', captureBeyondViewport: true, clip: { x: 0, y: 0, width: size.width, height: size.height, scale: 1 },
    })
    writeFileSync(join(SHOTS, name + '.png'), Buffer.from(data, 'base64'))
  }
  const value = id => panel.eval(el(id) + '.dataset.value')
  const text = id => panel.eval(el(id) + '.textContent')
  const lines = id => panel.eval(`[...${el(id)}.querySelectorAll('p')].map(p => p.textContent)`)
  // this build has no provider for sites: no screen speaks of connecting one
  const noSites = async where => assert.ok(!(await panel.eval('document.body.innerText')).includes('Could not connect'), `a site connection error on ${where}`)
  const set = (id, input) => panel.eval(`${el(id)}.value = ${JSON.stringify(input)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  const hold = async id => {
    await panel.until(`${el(id)} && !${el(id)}.disabled`, id)
    await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
  }
  const error = (words, timeout = 90_000) => panel.until(`${el('error')}?.textContent.includes(${JSON.stringify(words)})`, words, timeout)
  const keylog = kind => panel.eval(`new Promise((resolve, reject) => {
    const open = indexedDB.open('winterlock')
    open.onerror = () => reject(open.error)
    open.onsuccess = () => {
      const all = open.result.transaction('stateless').objectStore('stateless').getAll()
      all.onsuccess = () => { resolve(all.result.filter(r => ${JSON.stringify(kind)}.includes(r.kind)).length); open.result.close() }
      all.onerror = () => reject(all.error)
    }
  })`)
  async function open(profile) {
    ({ browser, panel } = await openSidePanel(join(dir, profile), out))
    await panel.route('https://*', route => {
      failures.push('Public request from the panel: ' + route.request().url())
      return route.fulfill({ status: 599, body: '' })
    })
  }
  async function start(profile) {
    await open(profile)
    await panel.click('welcome-create')
    await panel.until("location.hash === '#/setup/start/create'", 'creation route')
    await panel.until(el('lock-choice-password') + ' !== null', 'passkey or password')
    await panel.click('lock-choice-password')
    await panel.until(el('password-new') + ' !== null', 'fresh vault')
    for (const id of ['password-new', 'password-again']) await set(id, PASSWORD)
    await panel.click('password-set')
    await panel.until(el('network-choice') + ' !== null', 'network choice', 90_000)
    assert.deepEqual(await panel.eval(`[...document.querySelectorAll('[data-testid="network-option"]')].map(o => [o.dataset.chain, o.checked])`),
      [['84532', true], ['421614', false], ['11155111', false]])
    await panel.until(`${el('setup-terms')}?.dataset.state !== 'reading'`, 'relayer terms')
  }
  async function close() {
    assert.deepEqual(panel.problems, [])
    panel.close()
    await browser.close()
    panel = browser = undefined
  }

  // 1. Setup through the relayer on Base Sepolia, with its terms shown first.
  await start('first')
  const terms = ['Setup is free: 1 of 1 left today on Base Sepolia.', 'A new wallet comes with 0.01 test ETH for fees and 2 test USDC (1 left today).']
  assert.deepEqual(await lines('setup-terms'), terms)
  await panel.click('network-continue')
  await panel.until(el('wallet-confirm') + ' !== null', 'review', 90_000)
  assert.equal(await text('setup-network'), 'Base Sepolia · Test funds only')
  await panel.until(`${el('setup-terms')}?.dataset.state === 'open'`, 'terms on the review')
  assert.deepEqual(await lines('setup-terms'), terms)
  const safe = getAddress(await value('wallet-safe'))
  const owner = getAddress(await value('wallet-owner'))
  assert.equal(await client.getCode({ address: safe }), undefined)
  // Nothing funds the Safe but the relayer's first ETH.
  assert.equal(await client.getBalance({ address: safe }), 0n)
  await hold('wallet-confirm')
  // the panel over Home ends on "Your wallet is ready." once the wallet is read (screens/ready-over.tsx)
  await panel.until(el('ready-over-done') + ' !== null', 'wallet ready', 90_000)
  await panel.click('ready-over-done')
  await panel.until(el('safe') + ' !== null && ' + el('ready-over') + ' === null', 'wallet home')
  const [setup] = sent('/flat/setup')
  assert.equal(setup.status, 200, JSON.stringify(setup.json))
  assert.equal(setup.json.safe, safe)
  assert.equal(setup.json.owner, owner)
  assert.equal(JSON.parse(setup.body).chainId, CHAIN)
  const setupTx = await client.getTransaction({ hash: setup.json.txHash })
  assert.equal(getAddress(setupTx.from), setupAccount)
  assert.deepEqual(await client.readContract({ address: safe, abi: parseAbi(['function getOwners() view returns (address[])']), functionName: 'getOwners' }), [owner])
  // The first ETH is the setup transaction's value, which MultiSendCallOnly forwards to the Safe:
  // the Safe holds exactly that after the setup's block and nothing before it.
  assert.equal(setupTx.value, FIRST_ETH)
  assert.equal(await client.getBalance({ address: safe, blockNumber: setupTx.blockNumber - 1n }), 0n)
  assert.equal(await client.getBalance({ address: safe, blockNumber: setupTx.blockNumber }), FIRST_ETH)
  assert.equal(await value('balance-figure'), String(FIRST_ETH))
  const served = (await (await fetch(relayer.url + '/')).json()).chains.find(c => c.chainId === CHAIN)
  assert.deepEqual(served.grant, { usdc: String(FIRST_USDC), perDay: 1, leftToday: 0, eth: { wei: String(FIRST_ETH), perDay: 1, leftToday: 0 } })
  // The test USDC came in the setup, at the address the relayer gives it and the wallet lists it
  // (the send form's list): Home shows it beside the ETH, as the chain has it.
  assert.equal(getAddress(served.currencies.USDC), chain.usdc)
  const usdcOf = address => client.readContract({ address: chain.usdc, abi: parseAbi(['function balanceOf(address) view returns (uint256)']), functionName: 'balanceOf', args: [address] })
  assert.equal(await usdcOf(safe), FIRST_USDC)
  const usdcRow = `document.querySelector('[data-testid="held-token"][data-token="${chain.usdc}"]')`
  await panel.until(usdcRow + ' !== null', 'the test USDC on Home')
  assert.equal(await panel.eval(usdcRow + `.querySelector('[data-value]').dataset.value`), String(FIRST_USDC))
  assert.equal(await panel.eval(usdcRow + `.querySelector('.token-row__amount').textContent`), '2 USDC')
  assert.deepEqual(await panel.eval(`[...document.querySelectorAll('[data-testid="token-row"] .list-row__title')].map(t => t.textContent)`), ['ETH', 'USDC'])
  await shot('home')
  assert.ok((await panel.eval('document.body.innerText')).includes('Base Sepolia · Test funds only'))
  await noSites('the home')
  await panel.click('go-receive')
  await panel.until(el('receive-address') + ' !== null', 'receive')
  assert.equal(await value('receive-address'), safe)
  assert.equal(await text('receive-network'), 'Send only on Base Sepolia.')
  await panel.eval("location.hash = '#/'")
  await panel.until(el('safe') + ' !== null', 'home again')
  console.log('Setup through the relayer on a local copy of Base Sepolia passed.')

  // 2. A payment through the relayer, its fee in ETH paid from the first ETH alone.
  const to = '0x2222222222222222222222222222222222222222'
  const balance = address => client.getBalance({ address, blockTag: 'latest' })
  const before = { to: await balance(to), fee: await balance(keys.fee), safe: await balance(safe) }
  assert.equal(before.safe, FIRST_ETH)
  await panel.click('new-transfer')
  await panel.until(el('amount-input') + ' !== null', 'transfer form')
  await set('to-input', to)
  await set('amount-input', '0.0001')
  await panel.click('review')
  await panel.until(el('hold-send') + ' !== null', 'payment review', 90_000)
  assert.equal(await text('send-network'), 'Base Sepolia · Safe nonce 0')
  const quote = sent('/quote').at(-1).json
  assert.equal(quote.safe, safe)
  assert.equal(quote.currency, 'ETH')
  assert.equal(getAddress(quote.safeTx.refundReceiver), keys.fee)
  await hold('hold-send')
  // Base Sepolia records an outcome once its block is under the chain's safe block
  // (src/lib/flat-chain-params.ts): the payment waits on the pending screen until then.
  await panel.until(el('pending-included') + ' !== null', 'included, waiting for confirmation', 120_000)
  assert.equal(sent('/transactions').length, 1)
  await noSites('the pending screen')
  // one sentence: paid in its block, and waiting for the network; nothing says it may still execute
  const [ran] = await client.getLogs({
    address: safe, event: parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)'])[0],
    args: { txHash: sent('/transactions')[0].json.id }, fromBlock: setupTx.blockNumber,
  })
  const inBlock = ran.blockNumber
  assert.equal(await text('pending-included'), `Paid in block ${inBlock}. Waiting for the network to confirm it, usually within 15 minutes.`)
  assert.equal(await panel.eval(el('pending-kind') + ' === null'), true)
  assert.ok(!(await panel.eval('document.body.innerText')).includes('may still execute'))
  await shot('pending')
  // The screen checks the receipt again by itself (RECHECK_MS): while the block isn't final it stays,
  // and says nothing more.
  await new Promise(resolve => setTimeout(resolve, RECHECK_MS + 2_000))
  assert.equal(await panel.eval(el('send-pending') + ' !== null && ' + el('done') + ' === null && ' + el('error') + ' === null'), true)
  // Once the payment's block is final, the screen shows it paid without a click, and nothing more
  // went to the relayer.
  await client.request({ method: 'anvil_mine', params: [toHex(3_001)] })
  await panel.until(el('done') + '?.dataset.status === "paid"', 'paid by the screen’s own check', 3 * RECHECK_MS)
  await shot('paid')
  const receipt = await client.getTransactionReceipt({ hash: await panel.eval(el('done') + '.dataset.hash') })
  assert.equal(getAddress(receipt.from), senderAccount)
  assert.equal(getAddress(receipt.to), safe)
  const [event, ...others] = parseEventLogs({
    abi: parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)']),
    logs: receipt.logs.filter(l => getAddress(l.address) === safe),
  })
  assert.equal(others.length, 0)
  assert.equal(event.args.txHash, sent('/transactions')[0].json.id)
  const fee = event.args.payment
  assert.ok(fee > 0n && fee <= BigInt(quote.total))
  assert.equal(await balance(to), before.to + PAYMENT)
  assert.equal(await balance(keys.fee), before.fee + fee)
  // the fee came out of the first ETH: what is left of it is the Safe's whole balance
  assert.equal(await balance(safe), FIRST_ETH - PAYMENT - fee)
  console.log(`The fee, ${fee} wei, came out of the ${FIRST_ETH} wei of first ETH.`)
  assert.equal(sent('/transactions').length, 1)
  assert.equal(sent('/flat/setup').length, 1)
  await close()
  console.log('A payment through the relayer on a local copy of Base Sepolia, paid from the first ETH, passed.')

  // 3. The day's one free setup is used: a second wallet's setup is refused in plain words.
  await start('second')
  const used = /^Today’s free setups on Base Sepolia are used up\. They reset at \d\d:\d\d your time\.$/
  assert.match(await text('setup-terms'), used)
  await panel.click('network-continue')
  await panel.until(el('wallet-confirm') + ' !== null', 'second review', 90_000)
  await panel.until(`${el('setup-terms')}?.dataset.state === 'closed'`, 'used-up terms on the review')
  await hold('wallet-confirm')
  await error('Today’s free setups on Base Sepolia are used up.')
  assert.match(await text('error'), used)
  const refused = sent('/flat/setup')
  assert.equal(refused.length, 2)
  assert.equal(refused[1].status, 429)
  assert.equal(refused[1].json.code, 'setup_daily_cap')
  assert.ok(Number(refused[1].retryAfter) > 0)
  const signed = await keylog(['flat-grant', 'flat-possession'])
  assert.equal(signed, 2)
  // Holding again waits for Retry-After: nothing is sent and no key signs.
  await panel.eval(`window.firstRefusal = ${el('error')}`)
  await hold('wallet-confirm')
  await panel.until(`${el('error')} && ${el('error')} !== window.firstRefusal`, 'the second refusal')
  assert.match(await text('error'), used)
  assert.equal(sent('/flat/setup').length, 2)
  assert.equal(await keylog(['flat-grant', 'flat-possession']), signed)
  await close()
  console.log('The daily cap showed as one sentence, and a second try sent and signed nothing.')

  assert.deepEqual(failures, [])
  assert.ok(reads > 0)
  console.log('Flat wallet on a local copy of Base Sepolia passed: setup with first ETH and payment through the relayer in testnet mode, and its daily cap.')
} catch (e) {
  if (panel) console.error(panel.problems, failures, await panel.eval('document.body.innerText.slice(0, 1500)').catch(() => 'closed'))
  else if (failures.length) console.error(failures)
  if (relayer && !verbose) console.error('The relayer said nothing here: FLAT_TESTNETS_VERBOSE=1 shows its output.')
  throw e
} finally {
  panel?.close()
  await browser?.close()
  await relayProxy?.close()
  await rpcProxy?.close()
  if (relayer) {
    relayer.child.kill('SIGTERM')
    await Promise.race([once(relayer.child, 'exit'), new Promise(resolve => setTimeout(resolve, 5_000))])
  }
  chain?.proc.kill()
  rmSync(dir, { recursive: true, force: true })
}

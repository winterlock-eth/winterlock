// The flat wallet on a test network itself, through the hosted relayer (#273): a development build
// with VITE_FLAT_WALLET=1 VITE_FLAT_NETWORKS=testnets and no endpoint of its own, so that the side
// panel reads the network through chains.ts's public RPC and sets up and pays through the default
// relayer. Run by hand, never in CI (npm run flat:live): it spends one of the relayer's free setups
// with its first ETH, and each payment's fee. Base Sepolia, or the FLAT_LIVE_CHAIN named: 11155111
// for Sepolia. One payment, or two with FLAT_LIVE_PAYMENTS=2. With FLAT_LIVE_STATE=<file> it uses
// the relayer of one's own that wrote it (flat-live-relayer.mjs) instead of the hosted one, counts
// nothing in the ledger, and pays 0.001 ETH back to the test account behind that relayer.
//
//   0. The relayer's GET /: the network served, setups left today, and first ETH left today with a
//      setup account that can give it. Without the first ETH it waits up to 20 minutes, checking
//      every 2; anything else stops the run before the browser starts.
//   1. A new wallet on the network through the panel. On chain: the Safe exists, owned by the
//      wallet's member, and received the first ETH in the setup transaction (and the test USDC if
//      the relayer gave them); the payment key's row has the type a new wallet's key gets
//      (NEW_PAYMENT_KEY).
//   2. 0.0001 ETH to 0x…dEaD through the panel. The pending screen until the payment is final (the
//      network's safe block: about 2 minutes on Base Sepolia, longer on Sepolia), which it checks
//      again by itself: nothing is pressed there. Then `done` says paid. On chain: the fee came out
//      of the first ETH, and the relayer had one payment more. The log has the quote's gas, the
//      receipt's and what the Safe refunded. A second payment is one after the Safe's first nonce.
//
// Guards: the panel's requests to the RPC must be reads, and any other is failed before it leaves;
// one setup request a run, at most two in all as counted in a ledger kept across runs
// (FLAT_LIVE_LEDGER, default <tmpdir>/flat-live-ledger.json). The script itself only reads the
// network: the transactions are the relayer's setup and the Safe's payment. The browser profile,
// with the wallet's keys, is in a temporary directory that is trashed (gio trash) at the end, and
// nothing of it is printed. FLAT_LIVE_SHOTS=<dir> keeps a screenshot of each screen there.
// FLAT_LIVE_DRY=1 stops at the setup review, before anything is sent: a rehearsal of the build,
// the panel and its reads of the network and the relayer.
// Run with Node's --experimental-transform-types: the panel driver is TypeScript.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { randomBytes } from 'node:crypto'
import { existsSync, mkdirSync, mkdtempSync, readFileSync, writeFileSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createPublicClient, formatEther, formatUnits, getAddress, http, parseAbi, parseEther, parseEventLogs } from 'viem'
import { chainById } from '../src/lib/chains.ts'
import { buildLocalExtension, el, openSend, openSidePanel } from './flat-panel.mjs'

const CHAIN = Number(process.env.FLAT_LIVE_CHAIN || 84532)
/** By network, the relayer's gas cap for a setup (its config.ts): it gives first ETH only while the
 * setup account holds the grant and this gas at twice today's price. */
const SETUP_MAX_GAS = { 84532: 2_150_000n, 11155111: 6_600_000n }[CHAIN]
assert.ok(SETUP_MAX_GAS, 'FLAT_LIVE_CHAIN is 84532 (Base Sepolia) or 11155111 (Sepolia)')
const PAYMENTS = Number(process.env.FLAT_LIVE_PAYMENTS || 1)
assert.ok(PAYMENTS === 1 || PAYMENTS === 2, 'FLAT_LIVE_PAYMENTS is 1 or 2')
const { defaultRpc: RPC, explorer: EXPLORER, name: NETWORK } = chainById(CHAIN)
/** The relayer a test networks build takes when it names none (flat-relay.ts, HOSTED_RELAYER). */
const OWN = process.env.FLAT_LIVE_STATE ? JSON.parse(readFileSync(process.env.FLAT_LIVE_STATE, 'utf8')) : undefined
const RELAYER = OWN ? OWN.url : /HOSTED_RELAYER = '([^']+)'/.exec(readFileSync(new URL('../src/lib/flat-relay.ts', import.meta.url), 'utf8'))?.[1]
assert.ok(RELAYER?.startsWith(OWN ? 'http://127.0.0.1:' : 'https://'), 'no relayer: a hosted one in flat-relay.ts, or one of your own on this machine')
/** The type a new wallet's payment key gets (flat-owner.ts), and its profile's id on chain. */
const read = path => readFileSync(new URL(path, import.meta.url), 'utf8')
const KEY_TYPE = /NEW_PAYMENT_KEY: PaymentType = '([^']+)'/.exec(read('../src/lib/flat-owner.ts'))?.[1]
const KEY_PROFILE = {
  leanSphincsF: JSON.parse(read('../../contracts/flat-owner.json')).profiles.leanSphincsF.id,
  leanSphincs160: JSON.parse(read('../../contracts/flat-leansphincs-160.json')).profile.id,
}[KEY_TYPE]
assert.ok(KEY_PROFILE, 'flat-owner.ts names no known type for a new payment key')
const ROW_ABI = parseAbi([
  'struct Key { bytes32 profile; bytes32 material; address scope; uint64 start; uint8 height; uint8 rights; }',
  'struct Row { Key key; bytes32 stamp; uint64 era; uint64 epoch; }',
  'function rowAt(uint128 row) view returns (Row)',
])
const TO = getAddress(OWN ? OWN.funder : '0x000000000000000000000000000000000000dEaD')
const AMOUNT = OWN ? '0.001' : '0.0001'
const PAYMENT = parseEther(AMOUNT)
const WAIT_FOR_ETH_MS = 20 * 60_000
const RECHECK_MS = 2 * 60_000
const LEDGER = process.env.FLAT_LIVE_LEDGER || join(tmpdir(), 'flat-live-ledger.json')
const SETUPS_IN_ALL = 2
const SHOTS = process.env.FLAT_LIVE_SHOTS
const DRY = process.env.FLAT_LIVE_DRY === '1'
/** What the panel may ask the RPC: reads only. */
const READS = new Set(['eth_chainId', 'eth_getCode', 'eth_call', 'eth_blockNumber', 'eth_getBalance', 'eth_getStorageAt',
  'eth_gasPrice', 'eth_getBlockByNumber', 'eth_getBlockByHash', 'eth_getTransactionByHash', 'eth_getTransactionReceipt',
  'eth_getLogs', 'eth_estimateGas', 'eth_feeHistory', 'eth_maxPriorityFeePerGas', 'eth_getTransactionCount'])

const client = createPublicClient({ transport: http(RPC, { retryCount: 3, fetchOptions: { redirect: 'error' } }) })
const link = (kind, x) => `${EXPLORER}/${kind}/${x}`
const started = Date.now()
const times = []
let mark = Date.now()
/** Records how long the step since the last mark took. */
function took(step) {
  const now = Date.now()
  times.push([step, (now - mark) / 1000])
  console.log(`[${((now - started) / 1000).toFixed(0)} s] ${step}: ${((now - mark) / 1000).toFixed(1)} s`)
  mark = now
}
class Stop extends Error {}
class Rehearsed extends Error {}
const stop = message => { throw new Stop(message) }
const notes = []
const note = text => {
  notes.push(text)
  console.log('NOTE: ' + text)
}
const sleep = ms => new Promise(resolve => setTimeout(resolve, ms))

/** The relayer's terms for the network, and whether its setup account can give the first ETH now. */
async function terms() {
  const answer = await fetch(RELAYER + '/', { redirect: 'error', cache: 'no-store', signal: AbortSignal.timeout(20_000) })
  if (!answer.ok) stop(`The relayer's GET / answered ${answer.status}.`)
  const all = await answer.json()
  if (all.mode !== 'testnet') stop(`The relayer at ${RELAYER} isn't in testnet mode.`)
  const c = all.chains?.find(x => x.chainId === CHAIN)
  if (!c) stop(`The relayer doesn't list ${NETWORK}.`)
  if (c.served !== true) stop(`The relayer doesn't serve ${NETWORK} now: ${c.notServed ?? 'no reason given'}.`)
  if (!c.freeSetups || !(c.setups?.leftToday > 0)) stop(`No free setups are left today on ${NETWORK} (they reset at ${c.setups?.resetsAt ?? '?'}).`)
  const eth = c.grant?.eth
  if (!eth || !/^\d+$/.test(eth.wei) || BigInt(eth.wei) === 0n) stop(`The relayer gives no first ETH on ${NETWORK}.`)
  const setup = getAddress(all.accounts.setup)
  const [held, price] = await Promise.all([client.getBalance({ address: setup }), client.getGasPrice()])
  const affordable = held >= BigInt(eth.wei) + SETUP_MAX_GAS * price * 2n
  return { all, c, eth: { ...eth, wei: BigInt(eth.wei) }, setup, held, ready: eth.leftToday > 0 && affordable }
}

/** A second DevTools connection to the panel: its requests to the RPC must be reads, a setup
 * request is counted in the ledger first and refused past the budget, and the relayer's answers are
 * kept. */
async function watchPanel(url, budget) {
  const ws = new WebSocket(url)
  await new Promise((ok, fail) => {
    ws.onopen = ok
    ws.onerror = () => fail(new Error('no second DevTools connection to the panel'))
  })
  let next = 1
  const waiting = new Map()
  const send = (method, params = {}) => {
    const id = next++
    ws.send(JSON.stringify({ id, method, params }))
    return new Promise((ok, fail) => waiting.set(id, { ok, fail }))
  }
  const seen = { relayer: [], refused: [], hosts: new Set(), reads: 0, problems: [] }
  const rpc = new URL(RPC)
  async function body(p) {
    if (typeof p.request.postData === 'string') return p.request.postData
    if (p.request.postDataEntries) return Buffer.concat(p.request.postDataEntries.map(e => Buffer.from(e.bytes ?? '', 'base64'))).toString()
    if (!p.request.hasPostData || !p.networkId) return ''
    return (await send('Network.getRequestPostData', { requestId: p.networkId })).postData
  }
  async function paused(p) {
    const u = new URL(p.request.url)
    if (p.responseStatusCode !== undefined || p.responseErrorReason !== undefined) {
      const entry = { method: p.request.method, path: u.pathname, status: p.responseStatusCode ?? p.responseErrorReason }
      if (p.responseStatusCode !== undefined && p.request.method !== 'OPTIONS') {
        try {
          const b = await send('Fetch.getResponseBody', { requestId: p.requestId })
          entry.json = JSON.parse(b.base64Encoded ? Buffer.from(b.body, 'base64').toString() : b.body)
        } catch {}
      }
      seen.relayer.push(entry)
      return send('Fetch.continueRequest', { requestId: p.requestId })
    }
    if (u.protocol === 'https:') seen.hosts.add(u.host)
    let refuse
    if (u.host === rpc.host && p.request.method === 'POST') {
      let methods
      try {
        methods = [JSON.parse(await body(p))].flat().map(x => x?.method)
      } catch {
        methods = ['(unreadable)']
      }
      const writes = methods.filter(m => !READS.has(m))
      if (writes.length) refuse = `an RPC request that isn't a read: ${writes.join(', ')}`
      else seen.reads += methods.length
    } else if (u.origin === RELAYER && p.request.method === 'POST' && u.pathname === '/flat/setup') {
      refuse = budget()
    }
    if (refuse) {
      seen.refused.push(refuse)
      console.error('REFUSED in the panel: ' + refuse)
      return send('Fetch.failRequest', { requestId: p.requestId, errorReason: 'BlockedByClient' })
    }
    return send('Fetch.continueRequest', { requestId: p.requestId })
  }
  ws.onmessage = ev => {
    const m = JSON.parse(String(ev.data))
    if (m.id) {
      const w = waiting.get(m.id)
      waiting.delete(m.id)
      if (m.error) w?.fail(new Error(m.error.message))
      else w?.ok(m.result)
    } else if (m.method === 'Fetch.requestPaused') {
      paused(m.params).catch(e => {
        seen.problems.push('watch: ' + e.message)
        send('Fetch.failRequest', { requestId: m.params.requestId, errorReason: 'Failed' }).catch(() => {})
      })
    }
  }
  await send('Network.enable')
  await send('Fetch.enable', { patterns: [{ urlPattern: '*', requestStage: 'Request' }, { urlPattern: RELAYER + '/*', requestStage: 'Response' }] })
  const answers = (method, path) => seen.relayer.filter(r => r.method === method && r.path === path)
  return { seen, answers, close: () => ws.close() }
}

const ledger = existsSync(LEDGER) ? JSON.parse(readFileSync(LEDGER, 'utf8')) : { setups: [] }
let setupsThisRun = 0
/** Counts a setup request before it leaves, or says why it may not. */
function spendSetup() {
  if (setupsThisRun >= 1) return 'a second setup request in one run'
  if (OWN) return void setupsThisRun++
  if (ledger.setups.length >= SETUPS_IN_ALL) return `a setup past the ${SETUPS_IN_ALL} allowed in all (${LEDGER})`
  setupsThisRun++
  ledger.setups.push({ at: new Date().toISOString(), chainId: CHAIN })
  writeFileSync(LEDGER, JSON.stringify(ledger, null, 2) + '\n')
  return undefined
}

let dir, browser, panel, watcher, step = 'the relayer’s terms'
/** Says where the run stopped and what the panel and the relayer said. */
async function failed(e) {
  console.error(`\nFAILED at ${step}: ${e.message}`)
  if (panel) console.error('The panel: ' + String(await panel.eval('document.body.innerText').catch(() => '(closed)')).replace(/\n{2,}/g, '\n').slice(0, 1500))
  if (watcher) console.error('Relayer answers: ' + JSON.stringify(watcher.seen.relayer.map(({ method, path, status, json }) => ({ method, path, status, ...json?.code ? { code: json.code, error: json.error } : {} }))))
  process.exitCode = 1
}

const report = { payments: [] }
try {
  if (!OWN && ledger.setups.length >= SETUPS_IN_ALL)
    stop(`${ledger.setups.length} setups are recorded in ${LEDGER} already: the live run allows ${SETUPS_IN_ALL} in all.`)
  assert.equal(await client.getChainId(), CHAIN)

  // 0. The relayer's terms, waiting for its first ETH if need be.
  let t = await terms()
  const until = Date.now() + WAIT_FOR_ETH_MS
  while (!t.ready) {
    const why = t.eth.leftToday > 0
      ? `its setup account ${t.setup} holds ${formatEther(t.held)} ETH, too little for the grant and the setup's gas`
      : 'none is left today'
    if (Date.now() + RECHECK_MS > until) stop(`The relayer's first ETH on ${NETWORK} isn't available after 20 minutes: ${why}.`)
    console.log(`No first ETH on ${NETWORK} yet (${why}): checking again in 2 minutes.`)
    await sleep(RECHECK_MS)
    t = await terms()
  }
  const { c, eth, all } = t
  const usdc = getAddress(c.currencies.USDC)
  const usdcLeft = c.grant?.usdc !== undefined && c.grant.leftToday > 0
  console.log(`${NETWORK}: ${c.setups.leftToday} of ${c.setups.perDay} setups left today; first ETH ${formatEther(eth.wei)} (${eth.leftToday} left)` +
    (c.grant?.usdc ? `; ${formatUnits(BigInt(c.grant.usdc), 6)} USDC (${c.grant.leftToday} left)` : '') + `; setup account holds ${formatEther(t.held)} ETH.`)
  took('the relayer’s terms')

  // 1. A development build with no endpoint of its own: chains.ts's RPC and the hosted relayer.
  step = 'the build'
  dir = mkdtempSync(join(tmpdir(), 'flat-live-'))
  const out = join(dir, 'package')
  buildLocalExtension(out, {
    wallet: true, rpc: '', relayer: OWN ? RELAYER : '',
    env: { VITE_FLAT_NETWORKS: 'testnets', VITE_FLAT_RPC_84532: '', VITE_FLAT_RPC_421614: '', VITE_FLAT_RPC_11155111: '' },
  })
  assert.equal(JSON.parse(readFileSync(join(out, 'manifest.json'), 'utf8')).description, 'Wallet for Sepolia, Arbitrum Sepolia and Base Sepolia.')
  took('the build')

  step = 'opening the side panel'
  const opened = await openSidePanel(join(dir, 'profile'), out)
  browser = opened.browser
  panel = opened.panel
  watcher = await watchPanel(opened.ws, spendSetup)
  if (SHOTS) mkdirSync(SHOTS, { recursive: true })
  let shot = 0
  /** The panel's text, for the log (it shows no key), and a screenshot if asked. */
  async function show(what) {
    const text = await panel.eval('document.body.innerText').catch(() => '(closed)')
    console.log(`--- the panel: ${what} ---\n${String(text).replace(/\n{2,}/g, '\n').trim().slice(0, 1500)}\n---`)
    if (SHOTS) await panel.screenshot(join(SHOTS, `${String(++shot).padStart(2, '0')}-${what.replace(/[^a-z0-9]+/gi, '-')}.png`)).catch(() => {})
  }
  const value = id => panel.eval(el(id) + '.dataset.value')
  const text = id => panel.eval(el(id) + '.textContent')
  const lines = id => panel.eval(`[...${el(id)}.querySelectorAll('p')].map(p => p.textContent)`)
  const set = (id, input) => panel.eval(`${el(id)}.value = ${JSON.stringify(input)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  const hold = async id => {
    await panel.until(`${el(id)} && !${el(id)}.disabled`, id)
    await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
  }
  /** Waits for `testid` or the screen's error; a shown error stops the run with its text. */
  async function either(testid, what, timeout) {
    await panel.until(`${el(testid)} !== null || !!${el('error')}?.textContent`, what, timeout)
    const error = await panel.eval(`${el('error')}?.textContent ?? ''`)
    if (error && !await panel.eval(`${el(testid)} !== null`)) {
      await show(`error at ${what}`)
      stop(`The panel showed an error at ${what}: ${error}`)
    }
  }

  step = 'the new wallet’s password and network'
  await panel.click('welcome-create')
  await panel.until("location.hash === '#/setup/start/create'", 'creation route')
  await panel.until(el('password-new') + ' !== null', 'fresh vault')
  const password = randomBytes(18).toString('base64')
  for (const id of ['password-new', 'password-again']) await set(id, password)
  await panel.click('password-set')
  await panel.until(el('network-choice') + ' !== null', 'network choice', 120_000)
  const options = await panel.eval(`[...document.querySelectorAll('[data-testid="network-option"]')].map(o => [o.dataset.chain, o.checked])`)
  assert.ok(options.some(([chain]) => chain === String(CHAIN)))
  if (!options.some(([chain, on]) => on && chain === String(CHAIN))) {
    const option = `document.querySelector('[data-testid="network-option"][data-chain="${CHAIN}"]')`
    await panel.eval(option + '.click()')
    await panel.until(option + '.checked', `${NETWORK} chosen`)
  }
  await panel.until(`${el('setup-terms')}?.dataset.state !== 'reading'`, 'relayer terms', 60_000)
  report.terms = await lines('setup-terms')
  await show('network choice')
  if (await panel.eval(`${el('setup-terms')}.dataset.state`) !== 'open') stop(`The panel's terms say no setup now: ${report.terms.join(' ')}`)
  if (!report.terms.some(l => l.includes(`${formatEther(eth.wei)} ETH for fees`))) note(`The terms don't name the first ETH: ${report.terms.join(' / ')}`)
  took('password, network choice and the relayer’s terms in the panel')

  step = 'the setup review'
  await panel.click('network-continue')
  await either('wallet-confirm', 'the setup review', 180_000)
  await panel.until(`${el('setup-terms')}?.dataset.state === 'open'`, 'terms on the review', 60_000)
  const safe = getAddress(await value('wallet-safe'))
  const owner = getAddress(await value('wallet-owner'))
  report.safe = safe
  assert.equal(await client.getCode({ address: safe }), undefined, 'the Safe exists before its setup')
  const empty = await client.getBalance({ address: safe })
  if (empty !== 0n) note(`The new Safe's address held ${formatEther(empty)} ETH before its setup.`)
  await show('setup review')
  took('the setup review (keys made)')
  // the rehearsal ends here, through the clean-up below
  if (DRY) throw new Rehearsed()

  // 1. The setup through the relayer.
  step = 'the setup'
  const before = await client.getBlockNumber()
  await hold('wallet-confirm')
  // the panel over Home ends on "Your wallet is ready." once the wallet is read (screens/ready-over.tsx)
  await either('ready-over-done', 'the setup', 300_000)
  took('the setup, from the hold to the wallet’s home')
  await show('home after setup')
  await panel.click('ready-over-done')
  const [setupAnswer, ...more] = watcher.answers('POST', '/flat/setup')
  assert.equal(more.length, 0)
  assert.equal(setupAnswer?.status, 200, `the relayer's setup answer: ${JSON.stringify(setupAnswer)}`)
  assert.equal(setupAnswer.json.safe, safe)
  assert.equal(setupAnswer.json.owner, owner)
  const setupHash = setupAnswer.json.txHash
  report.setup = setupHash
  const [setupTx, setupReceipt] = await Promise.all([client.getTransaction({ hash: setupHash }), client.getTransactionReceipt({ hash: setupHash })])
  assert.equal(setupReceipt.status, 'success')
  assert.ok(setupReceipt.blockNumber > before)
  assert.equal(getAddress(setupTx.from), getAddress(all.accounts.setup))
  assert.deepEqual(await client.readContract({ address: safe, abi: parseAbi(['function getOwners() view returns (address[])']), functionName: 'getOwners' }), [owner])
  const { key } = await client.readContract({ address: owner, abi: ROW_ABI, functionName: 'rowAt', args: [1n << 64n] })
  assert.equal(key.profile, KEY_PROFILE, `the payment key's row has another type than ${KEY_TYPE}`)
  assert.equal(getAddress(key.scope), safe)
  console.log(`The payment key on chain is of the type ${KEY_TYPE}.`)
  const block = setupReceipt.blockNumber
  const setupBlock = await client.getBlock({ blockNumber: block })
  console.log(`Setup ${setupHash} in block ${block}: ${setupReceipt.gasUsed} gas, value ${formatEther(setupTx.value)} ETH.`)
  if (setupTx.value === 0n) stop('The relayer set up the wallet without first ETH: the Safe has nothing to pay the fee with, and no other account may fund it.')
  assert.equal(setupTx.value, eth.wei, 'the setup transaction carries another amount than the first ETH of GET /')
  const [then, now] = await Promise.all([client.getBalance({ address: safe, blockNumber: block - 1n }), client.getBalance({ address: safe, blockNumber: block })])
  assert.equal(now - then, eth.wei, 'the Safe received another amount in the setup')
  report.firstEth = eth.wei
  const transfers = parseEventLogs({ abi: parseAbi(['event Transfer(address indexed from, address indexed to, uint256 value)']), logs: setupReceipt.logs })
    .filter(l => getAddress(l.address) === usdc && getAddress(l.args.to) === safe)
  if (transfers.length) {
    assert.equal(transfers.length, 1)
    assert.equal(transfers[0].args.value, BigInt(c.grant.usdc))
    const held = await client.readContract({ address: usdc, abi: parseAbi(['function balanceOf(address) view returns (uint256)']), functionName: 'balanceOf', args: [safe], blockNumber: block })
    assert.equal(held, BigInt(c.grant.usdc))
    report.usdc = held
    console.log(`The Safe received ${formatUnits(held, 6)} test USDC in the setup.`)
  } else note(`The setup gave no test USDC${usdcLeft ? ' although GET / had some left today' : ''}.`)
  const shown = await value('balance-figure').catch(() => undefined)
  if (shown !== String(now)) note(`Home shows a balance of ${shown} wei; the Safe holds ${now} wei.`)
  console.log(`Setup confirmed on chain: the Safe exists and received ${formatEther(eth.wei)} ETH (block time ${new Date(Number(setupBlock.timestamp) * 1000).toISOString()}).`)

  // 2. The payments, their fees from the first ETH.
  for (let n = 1; n <= PAYMENTS; n++) {
    step = 'the payment form'
    await panel.eval("location.hash = '#/'")
    await openSend(panel)
    await set('to-input', TO)
    await set('amount-input', AMOUNT)
    await show('transfer form')
    mark = Date.now()
    step = 'the payment review'
    await panel.click('review')
    await either('hold-send', 'the payment review', 180_000)
    await show('payment review')
    took('the payment review (quote)')
    const quote = watcher.answers('POST', '/quote').at(-1)?.json
    assert.equal(quote?.safe, safe)
    assert.equal(quote.currency, 'ETH')
    console.log(`Quote: at most ${formatEther(BigInt(quote.total))} ETH (gas estimate ${quote.estimate?.gas}, price ${quote.estimate?.gasPrice} wei).`)
    const paying = await client.getBalance({ address: safe })

    step = 'the payment'
    await hold('hold-send')
    // a second payment's screens may still show the first one's outcome
    const over = `(${el('done')} !== null && ${el('done')}.dataset.hash !== ${JSON.stringify(report.payments.at(-1) ?? '')})`
    await panel.until(`${el('pending-included')} !== null || ${over} || !!${el('error')}?.textContent`, 'the payment included', 240_000)
    if (!await panel.eval(`${el('send-pending')} !== null || ${over}`)) {
      await show('error at the payment')
      stop(`The panel showed an error at the payment: ${await text('error')}`)
    }
    took('the payment, from the hold to its inclusion')
    await show('pending')
    step = 'the payment’s confirmation'
    // The screen checks the receipt again by itself (src/screens/wallet-send.tsx, every 20 s): nothing
    // here presses Check receipt or anything else on it.
    const deadline = Date.now() + 15 * 60_000
    while (!await panel.eval(`${over} && !!${el('done')}.dataset.status`)) {
      if (Date.now() > deadline) {
        await show('still pending')
        stop('The payment wasn’t final after 15 minutes on the pending screen.')
      }
      await sleep(5_000)
    }
    took('the payment’s confirmation, by the screen’s own checks')
    await show('done')
    const status = await panel.eval(`${el('done')}.dataset.status`)
    if (status !== 'paid') stop(`The panel says the payment is ${status}: ${await text('done')}`)
    const payHash = await panel.eval(`${el('done')}.dataset.hash`)
    report.payments.push(payHash)
    const receipt = await client.getTransactionReceipt({ hash: payHash })
    assert.equal(receipt.status, 'success')
    assert.equal(getAddress(receipt.to), safe)
    assert.equal(getAddress(receipt.from), getAddress(all.accounts.sender))
    const [event, ...others] = parseEventLogs({
      abi: parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)']),
      logs: receipt.logs.filter(l => getAddress(l.address) === safe),
    })
    assert.equal(others.length, 0)
    const relayed = watcher.answers('POST', '/transactions')
    assert.equal(relayed.length, n)
    assert.equal(event.args.txHash, relayed.at(-1).json.id)
    const fee = event.args.payment
    assert.ok(fee > 0n && fee <= BigInt(quote.total))
    const [pre, post] = await Promise.all([
      client.getBalance({ address: safe, blockNumber: receipt.blockNumber - 1n }), client.getBalance({ address: safe, blockNumber: receipt.blockNumber }),
    ])
    assert.equal(pre - post, PAYMENT + fee, 'the Safe paid another amount than the payment and its fee')
    assert.equal(pre, paying)
    report.fee = (report.fee ?? 0n) + fee
    report.left = post
    console.log(`Paid ${AMOUNT} ETH to ${TO} in ${payHash} (block ${receipt.blockNumber}); fee ${formatEther(fee)} ETH of at most ${formatEther(BigInt(quote.total))}; the Safe has ${formatEther(post)} ETH of its ${formatEther(eth.wei)} first ETH left.`)
    const cost = receipt.gasUsed * receipt.effectiveGasPrice + BigInt(receipt.l1Fee ?? 0)
    console.log(`Gas of payment ${n}: quoted ${quote.estimate?.gas} at ${quote.estimate?.gasPrice} wei, used ${receipt.gasUsed} at ${receipt.effectiveGasPrice} wei; the Safe refunded ${fee} wei. ` +
      `The relayer's sender ${fee < cost ? 'lost' : 'kept'} ${formatEther(fee < cost ? cost - fee : fee - cost)} ETH.`)
  }

  assert.deepEqual(watcher.seen.refused, [])
  assert.deepEqual(watcher.seen.problems, [])
  if (panel.problems.length) note('The panel reported: ' + panel.problems.join(' | '))
  const hosts = [...watcher.seen.hosts].filter(h => h !== new URL(RPC).host && h !== new URL(RELAYER).host)
  if (hosts.length) note('The panel also reached: ' + hosts.join(', '))
  console.log('\nThe live run on ' + NETWORK + ' passed.')
} catch (e) {
  if (e instanceof Rehearsed) console.log('\nRehearsal: stopped at the setup review; nothing was sent.')
  else await failed(e)
} finally {
  watcher?.close()
  panel?.close()
  await browser?.close().catch(() => {})
  if (dir) {
    try {
      execFileSync('gio', ['trash', dir])
    } catch {
      console.error(`Couldn't trash the temporary directory with the wallet's keys: trash ${dir} by hand.`)
    }
  }
  if (watcher) {
    const asked = watcher.seen.relayer.map(r => `${r.method} ${r.path} ${r.status}`)
    const counts = [...new Set(asked)].map(a => `${a}${asked.filter(x => x === a).length > 1 ? ` ×${asked.filter(x => x === a).length}` : ''}`)
    console.log(`\nThe panel: ${watcher.seen.reads} RPC reads, ${watcher.seen.refused.length} refused requests; the relayer answered ${counts.join(', ') || 'nothing'}.`)
  }
  console.log('Times (s): ' + times.map(([s, t]) => `${s} ${t.toFixed(1)}`).join('; '))
  if (report.safe) console.log(`Safe: ${report.safe} ${link('address', report.safe)}`)
  if (report.setup) console.log(`Setup: ${report.setup} ${link('tx', report.setup)}`)
  for (const hash of report.payments) console.log(`Payment: ${hash} ${link('tx', hash)}`)
  if (report.fee !== undefined) console.log(`Fee: ${formatEther(report.fee)} ETH`)
  if (notes.length) console.log('Notes:\n- ' + notes.join('\n- '))
  if (!OWN) console.log(`Setups recorded in ${LEDGER}: ${ledger.setups.length} of ${SETUPS_IN_ALL}.`)
}

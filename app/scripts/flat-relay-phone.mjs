// A wallet whose keys the offline phone holds, against a local relayer on loopback Anvil: the
// sponsored setup, payments that carry the relayer's fee, a site's transaction and a cancellation,
// each signed by the signer app's own core (flat-phone-core.mjs). The relayer's browser check
// starts it, as flat-relay-extension.mjs (see e2e/flat-relay.spec.ts).
import assert from 'node:assert/strict'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { createPublicClient, getAddress, http, parseAbi, parseEther, parseEventLogs } from 'viem'
import { buildLocalExtension, el, openSidePanel } from './flat-panel.mjs'
import { phoneCore } from './flat-phone-core.mjs'
import { relayProxies } from './flat-relay-proxies.mjs'

const { VITE_FLAT_RPC: rpc, VITE_FLAT_RELAYER: relayer, FLAT_TEST_SENDER, FLAT_TEST_RECEIVER } = process.env
for (const url of [rpc, relayer]) assert.match(url ?? '', /^http:\/\/127\.0\.0\.1:[0-9]+$/)
assert.ok(FLAT_TEST_SENDER && FLAT_TEST_RECEIVER)

const PASSWORD = 'disposable local test'
const AGAIN = 'already approved something else'
const to = getAddress('0x2222222222222222222222222222222222222222')
const client = createPublicClient({ transport: http(rpc), cacheTime: 0 })
const dir = mkdtempSync(join(tmpdir(), 'flat-relay-phone-'))
let proxies, browser, panel
try {
  const phone = await phoneCore(join(dir, 'phone'), () => panel)
  // a site's review runs the transaction to show its balance changes
  proxies = await relayProxies(rpc, relayer, ['eth_simulateV1', 'debug_traceCall'])
  const { posts, plan, failures } = proxies
  const sent = path => posts.filter(p => p.path === path)
  const out = join(dir, 'package')
  buildLocalExtension(out, { wallet: true, rpc: proxies.rpc, relayer: proxies.relay })
  let page
  ;({ browser, page, panel } = await openSidePanel(join(dir, 'profile'), out))
  const set = (id, text) => panel.eval(`${el(id)}.value = ${JSON.stringify(text)}\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  const hold = async id => {
    await panel.until(`${el(id)} && !${el(id)}.disabled`, id, 90_000)
    await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
  }
  const shows = (id, text) => panel.until(`[...document.querySelectorAll('[data-testid="${id}"]')].some(e => e.textContent.includes(${JSON.stringify(text)}))`, text, 90_000)
  const another = () => panel.eval(el('signer-another') + ' !== null')

  // Setup. The chain accepts it, but the relayer's answer is lost: no second approval, no second request.
  await panel.until(el('welcome-create') + ' !== null', 'welcome')
  await panel.eval("location.hash = '#/setup/device/phone'")
  await panel.until(el('lock-choice-password') + ' !== null', 'passkey or password')
  await panel.click('lock-choice-password')
  await panel.until(el('password-new') + ' !== null', 'fresh vault')
  for (const id of ['password-new', 'password-again']) await set(id, PASSWORD)
  await panel.click('password-set')
  await phone.pair()
  await panel.until(el('wallet-confirm') + ' !== null', 'review', 90_000)
  const safe = getAddress(await panel.eval(el('wallet-safe') + '.dataset.value'))
  assert.equal(await client.getCode({ address: safe }), undefined)
  plan.set('/flat/setup', 'lose')
  await hold('wallet-confirm')
  await phone.approve()
  await shows('error', 'Lost /flat/setup response')
  await hold('wallet-confirm')
  await panel.until(el('ready-over-done') + ' !== null', 'wallet ready', 90_000)
  await panel.click('ready-over-done')
  await panel.until(`${el('safe')} !== null && ${el('ready-over')} === null`, 'home')
  assert.equal(sent('/flat/setup').length, 1)
  assert.equal(sent('/flat/setup')[0].json.safe, safe)
  console.log('Sponsored setup with the phone passed after a lost relayer answer.')

  const balance = address => client.getBalance({ address, blockTag: 'latest' })
  const nonce = () => client.readContract({ address: safe, abi: parseAbi(['function nonce() view returns (uint256)']), functionName: 'nonce' })
  /** The transaction in `hash`: the relayer sent it, and the Safe paid it a fee. */
  async function relayed(hash) {
    const receipt = await client.getTransactionReceipt({ hash })
    assert.equal(receipt.status, 'success')
    assert.equal(getAddress(receipt.from), FLAT_TEST_SENDER)
    const [event, ...others] = parseEventLogs({ abi: parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)']), logs: receipt.logs })
    assert.equal(others.length, 0)
    assert.ok(event.args.payment > 0n)
    return event.args.payment
  }
  async function review(amount) {
    await panel.click('new-transfer')
    await panel.until(el('amount-input') + ' !== null', 'transfer form')
    await set('to-input', to)
    await set('amount-input', amount)
    await panel.click('review')
    await panel.until(el('hold-send') + ' !== null', 'review', 90_000)
  }
  const done = async status => {
    await panel.until(`${el('done')}?.dataset.status === ${JSON.stringify(status)}`, status, 90_000)
    return panel.eval(el('done') + '.dataset.hash')
  }

  // The phone approves, but its reply is never read. The same review asks for the same bytes.
  await review('0.2')
  await hold('hold-send')
  const first = await phone.scan()
  const stale = phone.sign(first)
  assert.equal(await another(), false)
  await panel.click('signer-cancel')
  await shows('error', 'Phone request cancelled')
  const quotes = sent('/quote').length
  await hold('hold-send')
  const same = await phone.scan()
  assert.equal(same.bytes, first.bytes)
  assert.equal(await another(), false)
  phone.sign(same)
  assert.equal(phone.warnings(), '')
  await panel.click('signer-cancel')
  await shows('error', 'Phone request cancelled')
  assert.equal(sent('/quote').length, quotes)
  // Another amount takes a new quote. The wallet says that the phone may warn, and it does. The
  // reply to the closed request is refused.
  await panel.click('edit-payment')
  await panel.until(el('amount-input') + ' !== null', 'transfer form')
  await set('amount-input', '0.1')
  await panel.click('review')
  await hold('hold-send')
  const changed = await phone.scan()
  assert.notEqual(changed.bytes, first.bytes)
  assert.equal(await another(), true)
  await phone.read(stale)
  await shows('error', 'different request')
  assert.equal(sent('/transactions').length, 0)
  const before = { to: await balance(to), fee: await balance(FLAT_TEST_RECEIVER), safe: await balance(safe) }
  await phone.read(phone.sign(changed))
  assert.ok(phone.warnings().includes(AGAIN))
  await phone.closed()
  const fee = await relayed(await done('paid'))
  assert.equal(await balance(to), before.to + parseEther('0.1'))
  assert.equal(await balance(FLAT_TEST_RECEIVER), before.fee + fee)
  assert.equal(await balance(safe), before.safe - parseEther('0.1') - fee)
  assert.equal(await nonce(), 1n)
  assert.equal(sent('/transactions').length, 1)
  console.log('A payment with the relayer’s fee passed, after a closed request that the phone had approved.')

  // A site's transaction.
  const site = proxies.rpc + '/test'
  await page.route(site, route => route.fulfill({ contentType: 'text/html', body: '<title>Local dapp</title>' }))
  await page.goto(site)
  await page.evaluate(() => {
    window.addEventListener('eip6963:announceProvider', e => {
      if (e.detail.info.rdns === 'eth.winterlock') window.wallet = e.detail.provider
    })
    window.dispatchEvent(new Event('eip6963:requestProvider'))
  })
  await page.waitForFunction(() => !!window.wallet)
  const ask = (method, params = []) => page.evaluate(async args => {
    try { return await window.wallet.request(args) } catch (e) { return e.message }
  }, { method, params })
  const joined = ask('eth_requestAccounts')
  await panel.until(el('dapp-origin') + ' !== null', 'connection request')
  await panel.click('site-bar-next')
  await panel.click('site-bar-grant')
  assert.deepEqual(await joined, [safe])
  const paying = ask('eth_sendTransaction', [{ from: safe, to, value: '0x7' }])
  await hold('flat-site-approve')
  await phone.approve()
  const hash = await paying
  assert.match(hash, /^0x[0-9a-f]{64}$/)
  await relayed(hash)
  assert.equal(await balance(to), before.to + parseEther('0.1') + 7n)
  assert.equal(await nonce(), 2n)
  console.log('A site’s transaction with the relayer’s fee passed.')

  // A payment the relayer never got waits, and the phone cancels it.
  await panel.until(el('flat-site') + ' === null', 'site request done')
  await panel.eval("location.hash = '#/'")
  await panel.until(el('new-transfer') + ' !== null', 'home')
  plan.set('/transactions', 'drop')
  await review('0.05')
  await hold('hold-send')
  await phone.approve()
  await panel.until(el('send-pending') + ' !== null', 'pending payment', 90_000)
  await panel.click('review-cancel')
  await hold('hold-cancel')
  const cancelled = await phone.scan()
  assert.equal(await another(), true)
  // Closed, the cancellation's review stays, and asks for the same bytes.
  await panel.click('signer-cancel')
  await shows('error', 'Phone request cancelled')
  assert.equal(await panel.eval(el('cancel-review') + ' !== null'), true)
  await hold('hold-cancel')
  assert.equal(await phone.approve(), cancelled.bytes)
  assert.ok(phone.warnings().includes(AGAIN))
  await relayed(await done('cancelled'))
  assert.equal(await balance(to), before.to + parseEther('0.1') + 7n)
  assert.equal(await nonce(), 3n)
  console.log('A waiting payment was cancelled with the phone, for the relayer’s fee.')

  assert.deepEqual(panel.problems, [])
  assert.deepEqual(failures, [])
} catch (e) {
  if (panel) console.error(panel.problems, proxies?.failures, await panel.eval('document.body.innerText.slice(0, 1500)').catch(() => 'closed'))
  throw e
} finally {
  panel?.close()
  await browser?.close()
  await proxies?.close()
  rmSync(dir, { recursive: true, force: true })
}

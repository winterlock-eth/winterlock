// Exercise the real Web Workers, encrypted profile and local Safe from Chromium.
import assert from 'node:assert/strict'
import { spawnSync } from 'node:child_process'
import { fileURLToPath } from 'node:url'
import { chromium } from '@playwright/test'
import { createServer } from 'vite'
import { createPublicClient, http, formatEther, getAddress, parseEther, parseAbi, parseEventLogs, zeroAddress } from 'viem'
import { generatePrivateKey, privateKeyToAccount } from 'viem/accounts'
import { startFlatLocal } from './flat-local.mjs'

const paid = process.argv.includes('--relay')
const { VITE_FLAT_RPC, VITE_FLAT_RELAYER, FLAT_TEST_SPONSOR, FLAT_TEST_SENDER, FLAT_TEST_RECEIVER } = process.env
if (paid) {
  assert.match(VITE_FLAT_RELAYER, /^http:\/\/127\.0\.0\.1:[0-9]+$/)
  assert.match(VITE_FLAT_RPC, /^http:\/\/127\.0\.0\.1:[0-9]+$/)
  assert.ok(FLAT_TEST_SPONSOR && FLAT_TEST_SENDER && FLAT_TEST_RECEIVER)
  // The relayer's browser check starts this script. Select the packaged side
  // panel exercise against the same relayer with FLAT_RELAY_EXERCISE=extension,
  // or =phone for a wallet whose keys the offline phone holds.
  const exercise = process.env.FLAT_RELAY_EXERCISE
  if (exercise === 'extension' || exercise === 'phone') {
    const script = fileURLToPath(new URL(`flat-relay-${exercise}.mjs`, import.meta.url))
    const run = spawnSync(process.execPath, ['--experimental-transform-types', script], {
      cwd: fileURLToPath(new URL('..', import.meta.url)), stdio: 'inherit',
    })
    process.exit(run.status ?? 1)
  }
}
const { proc, client, url } = paid
  ? { client: createPublicClient({ transport: http(VITE_FLAT_RPC), cacheTime: 0 }), url: VITE_FLAT_RPC }
  : await startFlatLocal()
let server, browser
try {
  server = await createServer({
    server: { host: '127.0.0.1', port: 0 },
    define: {
      'import.meta.env.VITE_FLAT_RPC': JSON.stringify(url),
      'import.meta.env.VITE_FLAT_RELAYER': JSON.stringify(paid ? VITE_FLAT_RELAYER : ''),
    },
  })
  await server.listen()
  browser = await chromium.launch()
  const context = await browser.newContext({ viewport: { width: 420, height: 800 } })
  const page = await context.newPage()
  page.setDefaultTimeout(90_000)
  const by = id => page.getByTestId(id)
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  const home = server.resolvedUrls.local[0]
  const setups = []
  const payments = []
  if (paid) {
    // All wallet access to Anvil must work with a read-only RPC. The relayer
    // signs and submits from separate accounts outside this browser context.
    const allowed = new Set(['web3_clientVersion', 'eth_chainId', 'eth_getCode', 'eth_call', 'eth_blockNumber',
      'eth_getBalance', 'eth_getStorageAt', 'eth_gasPrice', 'eth_getBlockByNumber', 'eth_getTransactionByHash',
      'eth_getTransactionReceipt', 'eth_getLogs', 'eth_estimateGas', 'eth_feeHistory', 'eth_maxPriorityFeePerGas'])
    await page.route(url + '/**', async route => {
      const body = route.request().postDataJSON()
      for (const { method } of [body].flat()) {
        if (!allowed.has(method)) {
          errors.push('Unexpected browser RPC ' + method)
          return route.abort()
        }
      }
      await route.continue()
    })
    await page.route(VITE_FLAT_RELAYER + '/transactions', async route => {
      const response = await route.fetch()
      const answer = await response.json()
      assert.equal(response.status(), 200, answer.error)
      payments.push(answer)
      if (payments.length === 1) {
        await route.fulfill({ response, status: 503, json: { error: 'Lost payment response' } })
      } else await route.fulfill({ response })
    })
    await page.route(VITE_FLAT_RELAYER + '/flat/setup', async route => {
      const response = await route.fetch()
      const answer = await response.json()
      if (!response.ok()) throw new Error('Setup failed ' + answer.error)
      setups.push(answer)
      if (setups.length === 1) {
        // The chain accepted the transaction, but the client never got its receipt.
        await route.fulfill({ response, status: 503, json: { error: 'Lost setup response' } })
      } else await route.fulfill({ response })
    })
  }
  await page.goto(paid ? home : home + '#/flat')
  if (paid) await by('welcome-create').click()
  async function reopen() {
    await page.goto(home, { waitUntil: 'domcontentloaded' })
    await page.reload()
    await by('password').fill('local test password')
    await by('unlock').click()
    await by('welcome-flat-open').click()
    await by('flat-open').click()
  }
  await by('lock-choice-password').click()
  await by('password-new').fill('local test password')
  await by('password-again').fill('local test password')
  await by('password-set').click()
  await by('flat-open').click()
  if (paid) {
    await page.getByText(/Lost setup response/).waitFor()
    await reopen()
    await by('flat-sponsored').waitFor()
    assert.equal(await by('flat-fund').count(), 0)
  } else await by('flat-fund').click()
  await by('flat-balance').filter({ hasText: '1 ETH' }).waitFor()
  const safe = getAddress(await by('flat-safe').getAttribute('data-value'))
  async function checkSetup(index, value) {
    assert.equal(setups.length, index + 1)
    const result = setups[index]
    assert.equal(result.safe, safe)
    assert.equal(result.owner, getAddress(await by('flat-owner').getAttribute('data-value')))
    const tx = await client.getTransaction({ hash: result.txHash })
    assert.equal(getAddress(tx.from), FLAT_TEST_SPONSOR)
    assert.equal(tx.value, value)
    assert.equal((await client.getTransactionReceipt({ hash: tx.hash })).status, 'success')
  }
  if (paid) await checkSetup(0, parseEther('1'))
  const recipient = '0x0000000000000000000000000000000000001234'
  async function pay(amount, index) {
    const balance = address => client.getBalance({ address, blockTag: 'latest' })
    const before = await balance(safe)
    const recipientBefore = await balance(recipient)
    const feeBefore = paid && await balance(FLAT_TEST_RECEIVER)
    await by('flat-to').fill(recipient)
    await by('flat-amount').fill(amount)
    const quote = paid && page.waitForResponse(VITE_FLAT_RELAYER + '/quote')
    await by('flat-review').click()
    if (paid) {
      const q = await (await quote).json()
      assert.equal(q.safe, safe)
      assert.equal(q.safeTx.refundReceiver, FLAT_TEST_RECEIVER)
      assert.equal(await by('flat-fee').getAttribute('data-value'), q.total)
      assert.ok(BigInt(q.total) > 0n)
      await by('flat-relayer').waitFor()
    }
    await by('flat-send').click()
    if (paid && index === 0) {
      await by('flat-pending').waitFor()
      await reopen()
      assert.equal(await by('flat-pending-hash').getAttribute('data-value'), payments[0].id)
      assert.equal(await by('flat-review').count(), 0)
      await by('flat-resume').click()
    }
    await by('flat-done').waitFor()
    let fee = 0n
    if (paid) {
      assert.equal(payments.length, index + 1)
      const tx = payments[index]
      const hash = await by('flat-tx').getAttribute('data-value')
      const receipt = await client.getTransactionReceipt({ hash })
      assert.equal(getAddress(receipt.from), FLAT_TEST_SENDER)
      assert.equal(getAddress(receipt.to), safe)
      assert.equal(receipt.status, 'success')
      const events = parseEventLogs({
        abi: parseAbi(['event ExecutionSuccess(bytes32 indexed txHash, uint256 payment)']),
        logs: receipt.logs.filter(l => getAddress(l.address) === safe),
      })
      assert.equal(events.length, 1)
      assert.equal(events[0].args.txHash, tx.id)
      fee = events[0].args.payment
      assert.ok(fee > 0n)
      assert.equal(await balance(FLAT_TEST_RECEIVER), feeBefore + fee)
      console.log('Relayed', amount, 'ETH. Safe refund in wei', fee.toString())
    }
    const expected = before - parseEther(amount) - fee
    await by('flat-balance').filter({ hasText: formatEther(expected) + ' ETH' }).waitFor()
    assert.equal(await balance(recipient), recipientBefore + parseEther(amount))
    assert.equal(await balance(safe), expected)
    return expected
  }
  if (paid) {
    // Change the quoted payment before review. No submit action should be available.
    await page.route(VITE_FLAT_RELAYER + '/quote', async route => {
      const response = await route.fetch()
      const json = await response.json()
      json.safeTx.value = '999'
      await route.fulfill({ response, json })
    }, { times: 1 })
    await by('flat-to').fill(recipient)
    await by('flat-amount').fill('0.2')
    await by('flat-review').click()
    await page.getByText('The relayer changed the payment or misreported the refund.').waitFor()
    assert.equal(await by('flat-send').count(), 0)
  }
  const remaining = await pay('0.2', 0)
  if (paid) await reopen()
  else {
    await page.reload()
    await by('password').fill('local test password')
    await by('unlock').click()
    await by('flat-open').click()
  }
  await by('flat-balance').filter({ hasText: formatEther(remaining) + ' ETH' }).waitFor()
  assert.equal(await by('flat-safe').getAttribute('data-value'), safe)
  await by('flat-message').fill('Hello from Anvil')
  await by('flat-sign').click()
  await by('flat-verified').waitFor()
  const owner = await by('flat-owner').getAttribute('data-value')
  assert.ok(owner)
  async function enroll(index) {
    await by('flat-enroll-tree').click()
    await by('flat-tree').waitFor()
    if (paid) await checkSetup(index, 0n)
    return by('flat-tree').getAttribute('data-value')
  }
  async function hold() {
    await by('flat-to').fill(recipient)
    await by('flat-amount').fill('0.01')
    await by('flat-review').click()
    await by('flat-review-scheme').filter({ hasText: 'D6' }).waitFor()
    await by('flat-hold').click()
    await by('flat-held').waitFor()
    const data = await page.evaluate(async () => {
      const { heldCall } = await import('/test/flat-d6.browser.ts')
      return heldCall('local test password')
    })
    const simulate = async () => client.call({ to: safe, data, gasPrice: await client.getGasPrice() })
    assert.equal(BigInt((await simulate()).data), 1n)
    return simulate
  }
  const firstTree = await enroll(1)
  const canceled = await hold()
  await by('flat-cancel').click()
  await by('flat-send').click()
  await by('flat-done').filter({ hasText: 'Cancellation confirmed' }).waitFor()
  await assert.rejects(canceled, /revert|GS0/)
  const previous = await hold()
  const heldHash = await by('flat-held-hash').getAttribute('data-value')
  if (paid) await reopen()
  else {
    await page.reload()
    await by('password').fill('local test password')
    await by('unlock').click()
    await by('flat-open').click()
  }
  assert.equal(await by('flat-held-hash').getAttribute('data-value'), heldHash)
  const nonce = () => client.readContract({ address: safe, abi: parseAbi(['function nonce() view returns (uint256)']), functionName: 'nonce' })
  const beforeRetirement = await nonce()
  assert.equal(beforeRetirement, 2n)
  console.log('D6 signed approval, Safe cancellation and reopening a held payment passed.')
  await by('flat-replace').click()
  await by('flat-replace-confirm').click()
  await by('flat-replaced').waitFor()
  if (paid) {
    await checkSetup(2, 0n)
    assert.notEqual(setups[0].device, setups[2].device)
    console.log('Sponsored setup, lost response, reopen and device replacement passed.')
  }
  assert.equal(await by('flat-owner').getAttribute('data-value'), owner)
  assert.equal(await by('flat-safe').getAttribute('data-value'), safe)
  await by('flat-message').fill('Hello from Anvil')
  await by('flat-sign').click()
  await by('flat-verified').waitFor()
  assert.equal(await nonce(), beforeRetirement)
  await assert.rejects(previous, /revert|GS0/)
  const freshTree = await enroll(3)
  assert.ok(firstTree && freshTree && firstTree !== freshTree)
  await assert.rejects(previous, /revert|GS0/)
  assert.equal(await nonce(), beforeRetirement)
  await pay('0.05', 2)
  assert.equal(await nonce(), beforeRetirement + 1n)
  console.log('Old D6 approval rejected at unchanged nonce, fresh tree paid on the same Safe.')
  if (!paid) {
    // Separate pages and workers share only the origin's Web Locks and
    // IndexedDB. Competing payments cannot consume the cancellation leaf.
    const other = await context.newPage()
    await other.goto(home + '#/flat')
    await other.getByTestId('password').fill('local test password')
    await other.getByTestId('unlock').click()
    await other.getByTestId('flat-open').click()
    const tabs = [page, other]
    await Promise.all(tabs.map(async (tab, i) => {
      await tab.getByTestId('flat-to').fill(recipient)
      await tab.getByTestId('flat-amount').fill(i ? '0.003' : '0.004')
      await tab.getByTestId('flat-review').click()
      await tab.getByTestId('flat-hold').waitFor()
    }))
    await Promise.all(tabs.map(tab => tab.getByTestId('flat-hold').click()))
    const won = await Promise.all(tabs.map(tab => Promise.race([
      tab.getByTestId('flat-held').waitFor().then(() => true),
      tab.getByText('The second leaf is reserved for cancellation.').waitFor().then(() => false),
    ])))
    assert.equal(won.filter(Boolean).length, 1)
    const winner = tabs[won.indexOf(true)]
    const before = await client.getBalance({ address: recipient })
    await winner.getByTestId('flat-send-held').click()
    await winner.getByTestId('flat-tree-expired').waitFor()
    assert.equal(await client.getBalance({ address: recipient }), before + parseEther(won[0] ? '0.004' : '0.003'))
    await other.close()
    console.log('Concurrent Chromium tabs preserved cancellation and sent only the held approval.')
  }
  if (!paid) {
    // Simulate permanent refusal after the signed bytes left the wallet.
    // The local gas payer is blocked only for the chosen transfer.
    const refuse = async route => {
      const body = route.request().postDataJSON()
      if (body.method !== 'eth_sendTransaction') return route.continue()
      return route.fulfill({ json: { jsonrpc: '2.0', id: body.id, error: { code: -32000, message: 'Refused payment' } } })
    }
    await page.reload()
    await by('password').fill('local test password')
    await by('unlock').click()
    await by('flat-open').click()
    const balance = await client.getBalance({ address: recipient })
    const before = await nonce()
    for (const action of ['cancel', 'retire']) {
      await page.route(url + '/**', refuse)
      await by('flat-to').fill(recipient)
      await by('flat-amount').fill('0.01')
      await by('flat-review').click()
      await by('flat-send').click()
      await by('flat-check').waitFor()
      await page.unroute(url + '/**', refuse)
      await by('flat-check').click()
      await by('error').filter({ hasText: 'nonce is still open' }).waitFor()
      await by('flat-pending-' + action).click()
      if (action === 'cancel') {
        await by('flat-send').click()
        await by('flat-done').filter({ hasText: 'Cancellation confirmed' }).waitFor()
      } else {
        await by('flat-replace-confirm').click()
        await by('flat-outcome').filter({ hasText: 'retired' }).waitFor()
      }
      assert.equal(await nonce(), before + 1n)
      assert.equal(await client.getBalance({ address: recipient }), balance)
    }
    console.log('Verified cancellation and device retirement after refused execution.')

    // Add a second owner with a test-only device vote, outside the request
    // UI. The independent EOA signs the Safe's digest outside Chromium.
    const eoa = privateKeyToAccount(generatePrivateKey())
    await page.evaluate(async second => {
      const { pairTestSafe } = await import('/test/flat-pair.ts')
      const { connectFlat } = await import('/src/lib/flat-owner.ts')
      const { openDb } = await import('/src/lib/db.ts')
      const { activeProfile } = await import('/src/lib/profiles.ts')
      const { unlock } = await import('/src/lib/vault.ts')
      const { core } = await import('/src/core/client.ts')
      const db = await openDb(indexedDB, (await activeProfile(indexedDB)).db)
      try {
        await unlock(db, 'local test password')
        await pairTestSafe({ db, core: core() }, await connectFlat(), second)
      } finally {
        db.close()
      }
    }, eoa.address)
    const value = parseEther('0.005')
    const n = await nonce()
    const hash = await client.readContract({
      address: safe, functionName: 'getTransactionHash',
      abi: parseAbi(['function getTransactionHash(address,uint256,bytes,uint8,uint256,uint256,uint256,address,address,uint256) view returns (bytes32)']),
      args: [recipient, value, '0x', 0, 0n, 0n, 0n, zeroAddress, zeroAddress, n],
    })
    const raw = JSON.stringify({
      method: 'eth_sendTransaction', params: [{ from: safe, to: recipient, value: String(value), chainId: await client.getChainId() }],
      cosigner: eoa.address, signature: await eoa.sign({ hash }),
    })
    await by('flat-request').fill(raw)
    await by('flat-import').click()
    assert.equal(await by('flat-request-hash').getAttribute('data-value'), hash)
    assert.equal(await by('flat-cosigner').getAttribute('data-value'), eoa.address)
    await page.route(url + '/**', refuse)
    await by('flat-send').click()
    await by('flat-resume').waitFor()
    await page.unroute(url + '/**', refuse)
    await page.reload()
    await by('password').fill('local test password')
    await by('unlock').click()
    await by('flat-open').click()
    await by('flat-resume').waitFor()
    assert.equal(await by('flat-pending-cancel').count(), 0)
    await by('flat-resume').click()
    await by('flat-done').waitFor()
    assert.equal(await nonce(), n + 1n)
    assert.equal(await client.getBalance({ address: recipient }), balance + value)
    await by('flat-request').fill(raw)
    await by('flat-import').click()
    await by('error').filter({ hasText: 'co-signature' }).waitFor()
    console.log('Independent EOA plus scoped device paid through a 2-of-2 Safe after a reload and refused replay.')
  }
  assert.deepEqual(errors, [])
  console.log('Flat browser setup, payment, reload, unlock, device replacement, Safe messages and second payment passed.')
} finally {
  proc?.kill()
  await browser?.close()
  await server?.close()
}

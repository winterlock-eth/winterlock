// Exercise the real Web Workers, encrypted profile and local Safe from Chromium.
import assert from 'node:assert/strict'
import { chromium } from '@playwright/test'
import { createServer } from 'vite'
import { formatEther, getAddress, parseEther, parseAbi, parseEventLogs } from 'viem'
import { setupFlatLocal, startFlatLocal } from './flat-local.mjs'

const paid = process.argv.includes('--relay')
const { VITE_FLAT_RPC, VITE_FLAT_RELAYER, FLAT_TEST_SENDER, FLAT_TEST_RECEIVER } = process.env
if (paid) {
  assert.match(VITE_FLAT_RELAYER, /^http:\/\/127\.0\.0\.1:[0-9]+$/)
  assert.ok(VITE_FLAT_RPC && FLAT_TEST_SENDER && FLAT_TEST_RECEIVER)
}
const { proc, client, url } = paid ? await setupFlatLocal(VITE_FLAT_RPC) : await startFlatLocal()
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
  const page = await browser.newPage({ viewport: { width: 420, height: 800 } })
  page.setDefaultTimeout(45_000)
  const by = id => page.getByTestId(id)
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  await page.goto(server.resolvedUrls.local[0] + '#/flat')
  await by('password-new').fill('local test password')
  await by('password-again').fill('local test password')
  await by('password-set').click()
  await by('flat-open').click()
  await by('flat-fund').click()
  await by('flat-balance').filter({ hasText: '1 ETH' }).waitFor()
  const safe = getAddress(await by('flat-safe').getAttribute('data-value'))
  const recipient = '0x0000000000000000000000000000000000001234'
  async function pay(amount) {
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
    const submission = paid && page.waitForResponse(VITE_FLAT_RELAYER + '/transactions')
    await by('flat-send').click()
    await by('flat-done').waitFor()
    let fee = 0n
    if (paid) {
      const tx = await (await submission).json()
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
  const remaining = await pay('0.2')
  await page.reload()
  await by('password').fill('local test password')
  await by('unlock').click()
  await by('flat-open').click()
  await by('flat-balance').filter({ hasText: formatEther(remaining) + ' ETH' }).waitFor()
  assert.equal(await by('flat-safe').getAttribute('data-value'), safe)
  await by('flat-message').fill('Hello from Anvil')
  await by('flat-sign').click()
  await by('flat-verified').waitFor()
  const owner = await by('flat-owner').getAttribute('data-value')
  assert.ok(owner)
  await by('flat-replace').click()
  await by('flat-replace-confirm').click()
  await by('flat-replaced').waitFor()
  assert.equal(await by('flat-owner').getAttribute('data-value'), owner)
  assert.equal(await by('flat-safe').getAttribute('data-value'), safe)
  await by('flat-message').fill('Hello from Anvil')
  await by('flat-sign').click()
  await by('flat-verified').waitFor()
  await pay('0.05')
  if (!paid) {
    await page.evaluate(async () => {
      const { checkD6 } = await import('/test/flat-d6.browser.ts')
      await checkD6('local test password')
    })
    console.log('Chromium D6 reservations, retry, third refusal and Safe execution passed.')
  }
  assert.deepEqual(errors, [])
  console.log('Flat browser setup, payment, reload, unlock, device replacement, Safe messages and second payment passed.')
} finally {
  proc?.kill()
  await browser?.close()
  await server?.close()
}

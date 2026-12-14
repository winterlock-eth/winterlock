// Exercise the real Web Workers, encrypted profile and local Safe from Chromium.
import assert from 'node:assert/strict'
import { chromium } from '@playwright/test'
import { createServer } from 'vite'
import { parseEther } from 'viem'
import { startFlatLocal } from './flat-local.mjs'

const { proc, client, url } = await startFlatLocal()
let server, browser
try {
  server = await createServer({
    server: { host: '127.0.0.1', port: 0 },
    define: { 'import.meta.env.VITE_FLAT_RPC': JSON.stringify(url) },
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
  const safe = await by('flat-safe').getAttribute('data-value')
  const recipient = '0x0000000000000000000000000000000000001234'
  await by('flat-to').fill(recipient)
  await by('flat-amount').fill('0.2')
  await by('flat-review').click()
  await by('flat-send').click()
  await by('flat-done').waitFor()
  await by('flat-balance').filter({ hasText: '0.8 ETH' }).waitFor()
  assert.equal(await client.getBalance({ address: recipient }), parseEther('0.2'))
  await page.reload()
  await by('password').fill('local test password')
  await by('unlock').click()
  await by('flat-open').click()
  await by('flat-balance').filter({ hasText: '0.8 ETH' }).waitFor()
  assert.equal(await by('flat-safe').getAttribute('data-value'), safe)
  await by('flat-message').fill('Hello from Anvil')
  await by('flat-sign').click()
  await by('flat-verified').waitFor()
  const owner = await by('flat-owner').getAttribute('data-value')
  assert.ok(owner && safe)
  await by('flat-replace').click()
  await by('flat-replace-confirm').click()
  await by('flat-replaced').waitFor()
  assert.equal(await by('flat-owner').getAttribute('data-value'), owner)
  assert.equal(await by('flat-safe').getAttribute('data-value'), safe)
  await by('flat-message').fill('Hello from Anvil')
  await by('flat-sign').click()
  await by('flat-verified').waitFor()
  assert.deepEqual(errors, [])
  console.log('Flat browser setup, payment, reload, unlock, device replacement and Safe messages passed.')
} finally {
  proc.kill()
  await browser?.close()
  await server?.close()
}

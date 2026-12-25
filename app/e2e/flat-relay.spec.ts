import { spawnSync } from 'node:child_process'
import { expect, test } from '@playwright/test'
import { buildPhone } from '../scripts/flat-phone-core.mjs'

// Run only from a reviewed trusted checkout. Neither private source nor
// relayer console output belongs in Playwright reports or public CI logs.
function relayerCheck(exercise?: string) {
  const cwd = process.env.RELAYER_DIR
  if (!cwd) throw new Error('Missing RELAYER_DIR.')
  const env = { ...process.env, FLAT_RELAY_EXERCISE: exercise ?? '' }
  const result = spawnSync('npm', ['run', 'flat:browser'], { cwd, env, stdio: 'ignore', timeout: 280_000 })
  expect(result.status, 'Run the private browser check in the reviewed relayer checkout to diagnose a failure.').toBe(0)
}

// Before the checks' own time limit starts: the first build of the phone's core takes minutes.
test.beforeAll(() => {
  test.setTimeout(900_000)
  buildPhone()
})

test('sponsored setup, payment, loss of a response and replay checks on loopback Anvil', () => {
  relayerCheck()
})

test('sponsored setup and payment in the extension side panel, with a restart while the payment is pending', () => {
  relayerCheck('extension')
})

test('sponsored setup, payments with a fee, a site’s transaction and a cancellation, signed by the offline phone’s core', () => {
  relayerCheck('phone')
})

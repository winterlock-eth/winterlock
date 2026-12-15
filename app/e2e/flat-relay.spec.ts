import { spawnSync } from 'node:child_process'
import { expect, test } from '@playwright/test'

// Run only from a reviewed trusted checkout. Neither private source nor
// relayer console output belongs in Playwright reports or public CI logs.
test('sponsored setup, payment, loss of a response and replay checks on loopback Anvil', () => {
  const cwd = process.env.RELAYER_DIR
  if (!cwd) throw new Error('Missing RELAYER_DIR.')
  const result = spawnSync('npm', ['run', 'flat:browser'], {
    cwd, stdio: 'ignore', timeout: 280_000,
  })
  expect(result.status, 'Run the private browser check in the reviewed relayer checkout to diagnose a failure.').toBe(0)
})

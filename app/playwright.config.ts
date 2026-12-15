import { defineConfig } from '@playwright/test'

// Each spec owns a fresh profile and any Anvil processes it starts. Never
// start the saved-state server or inherit a configured RPC from the caller.
for (const name of Object.keys(process.env)) {
  if (/^(VITE_FLAT_|FLAT_TEST_|CHAINS_ON$|MAINNETS_ON$|VIRTUAL_BOARD$|RELAYER_URL$)/.test(name)) delete process.env[name]
}

export default defineConfig({
  testDir: 'e2e',
  timeout: 300_000,
  expect: { timeout: 30_000 },
  workers: 1,
  projects: [{ name: 'local', testMatch: /flat-.*\.spec\.ts$/, use: { browserName: 'chromium' } }],
})

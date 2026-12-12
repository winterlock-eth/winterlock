import { defineConfig } from '@playwright/test'

// Installed extension tests (e2e/extension*.spec.ts) launch their own Chromium or Firefox
// with the package loaded (EXTENSION_DIR, FIREFOX_EXTENSION_DIR),
// no dev server. No traces or videos. Like the other specs, they run on the saved copy of Sepolia
// (e2e/sepolia-state.ts) unless E2E_FORK_URL names an RPC URL to fork.
process.env.E2E_FORK_URL ||= 'state'

export default defineConfig({
  testDir: 'e2e',
  testMatch: /(?:^|[\\/])extension(?:-[\w-]+)?\.spec\.ts$/,
  timeout: 10 * 60_000,
  workers: 1,
  globalSetup: './e2e/sepolia-state.ts',
  reporter: 'list',
  outputDir: process.env.E2E_DIR ? `${process.env.E2E_DIR}/test-results` : 'test-results',
  use: { trace: 'off', video: 'off', screenshot: 'off' },
})

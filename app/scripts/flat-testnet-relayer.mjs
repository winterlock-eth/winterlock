// Runs a relayer checkout's testnet mode (its `serve` command) from RELAYER_DIR for the test
// networks' exercise (flat-testnets.mjs), with its settings from the environment only. The
// relayer's imports of this repository resolve to this checkout, the code under test. Vite loads
// its TypeScript and JSON as the relayer's own development scripts do. Stop it with SIGTERM.
import { fileURLToPath } from 'node:url'
import { createServer } from 'vite'

const dir = process.env.RELAYER_DIR
if (!dir) throw new Error('Missing RELAYER_DIR')
if (process.env.RELAYER_MODE !== 'testnet') throw new Error('Expected RELAYER_MODE=testnet')
const checkout = fileURLToPath(new URL('../../', import.meta.url))
const loader = await createServer({
  root: dir, configFile: false, appType: 'custom', logLevel: 'error',
  server: { middlewareMode: true, hmr: false, watch: null },
  optimizeDeps: { noDiscovery: true },
  resolve: { dedupe: ['viem'], alias: [{ find: /^\.\.\/winterlock\//, replacement: checkout }] },
})
const { run } = await loader.ssrLoadModule('/src/serve.ts')
await run('serve')
if (process.exitCode) {
  await loader.close()
  process.exit(process.exitCode)
}

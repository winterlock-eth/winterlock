import { execFileSync, spawnSync } from 'node:child_process'
import { existsSync, readFileSync, readdirSync } from 'node:fs'
import { join } from 'node:path'
import { expect, test } from '@playwright/test'

const vite = 'node_modules/vite/bin/vite.js'

for (const mode of ['production', 'development']) {
  test('an unconfigured ' + mode + ' build opens no signer, profile, network or provider', async ({ page }, info) => {
    const out = info.outputPath('extension')
    const env = { ...process.env, NODE_ENV: mode }
    execFileSync(process.execPath, [vite, 'build', '--mode', mode, '--outDir', out, '--emptyOutDir'], { env })
    execFileSync(process.execPath, ['scripts/build-extension.mjs', out], { env })
    const json = (file: string) => JSON.parse(readFileSync(join(out, file), 'utf8'))
    expect(json('networks.json').ids).toEqual([])
    expect(json('manifest.json').content_scripts).toBeUndefined()
    for (const file of ['content.js', 'inpage.js']) expect(existsSync(join(out, file))).toBe(false)
    expect(readdirSync(join(out, 'assets')).filter(f => /worker|\.wasm|flat-wallet/.test(f))).toEqual([])

    const requests: string[] = []
    const home = 'http://127.0.0.1:8123/'
    await page.route('**/*', route => {
      const url = new URL(route.request().url())
      if (url.origin + '/' === home && (url.pathname === '/' || url.pathname.startsWith('/assets/'))) {
        return route.fulfill({ path: join(out, url.pathname === '/' ? 'index.html' : url.pathname) })
      }
      requests.push(url.href)
      return route.abort()
    })
    for (const path of ['/', '/flat', '/setup/start/create', '/flat/guardian', '/admin']) {
      await page.goto(home + '#' + path)
      await expect(page.getByTestId('wallet-unavailable')).toContainText('Public networks are disabled')
    }
    expect(await page.evaluate(() => indexedDB.databases())).toEqual([])
    expect(page.workers()).toHaveLength(0)
    expect(requests).toEqual([])
  })
}

test('release builds reject local wallet flags and public deployment overrides', async ({}, info) => {
  const build = (flags: Record<string, string>, reason: string) => {
    const run = spawnSync(process.execPath, [vite, 'build', '--outDir', info.outputPath('refused')], {
      encoding: 'utf8', env: { ...process.env, NODE_ENV: 'production', ...flags },
    })
    expect(run.status).toBe(1)
    expect(run.stderr).toContain(reason)
  }
  build({ VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: 'http://127.0.0.1:8545' }, 'requires a development build')
  build({ MAINNETS_ON: '1', RELAYER_URL: 'https://relay.invalid' }, 'Public deployment is disabled')
})

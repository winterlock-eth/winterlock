// The actual packages must remain closed even if a site supplies a wallet URL.
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { chromium, expect, test, type Page } from '@playwright/test'
import { Marionette } from './marionette'

const FIREFOX_ID = 'winterlock@citizentech.de'
const FIREFOX_UUID = '6f1f2a7e-3c4b-4d5e-8f90-1a2b3c4d5e6f'

function packagePath(name: string) {
  const dir = process.env[name]
  if (!dir) throw new Error('Missing ' + name)
  const json = (file: string) => JSON.parse(readFileSync(join(dir, file), 'utf8'))
  expect(json('manifest.json').content_scripts).toBeUndefined()
  expect(json('networks.json').ids).toEqual([])
  return dir
}

async function closed(page: Page, origin: string) {
  const remote: string[] = []
  await page.route(/^https?:/, route => {
    remote.push(route.request().url())
    return route.abort()
  })
  for (const path of ['/', '/setup/start/create', '/flat']) {
    await page.goto(origin + '/index.html#' + path)
    await expect(page.getByTestId('wallet-unavailable')).toContainText('Public networks are disabled')
  }
  expect(remote).toEqual([])
  expect(await page.evaluate(() => indexedDB.databases())).toEqual([])
}

test('the installed Chromium package has no wallet or site provider', async () => {
  const dir = packagePath('EXTENSION_DIR')
  const ctx = await chromium.launchPersistentContext('', {
    channel: 'chromium', headless: true,
    args: [`--disable-extensions-except=${dir}`, `--load-extension=${dir}`],
  })
  try {
    const sw = ctx.serviceWorkers()[0] ?? await ctx.waitForEvent('serviceworker', { timeout: 15_000 })
    await closed(await ctx.newPage(), 'chrome-extension://' + new URL(sw.url()).host)
  } finally {
    await ctx.close()
  }
})

test('the installed Firefox package has no wallet or site provider', async () => {
  // Playwright's Firefox cannot navigate to moz-extension pages.
  const browser = await Marionette.launch({ 'extensions.webextensions.uuids': JSON.stringify({ [FIREFOX_ID]: FIREFOX_UUID }) })
  try {
    expect(await browser.installAddon(packagePath('FIREFOX_EXTENSION_DIR'))).toBe(FIREFOX_ID)
    await browser.openTab(`moz-extension://${FIREFOX_UUID}/index.html#/`)
    for (const hash of ['/', '/setup/start/create', '/flat']) {
      await browser.go(hash)
      expect(await browser.run("return await wl.text('wallet-unavailable')")).toContain('Public networks are disabled')
    }
    expect(await browser.run('return await indexedDB.databases()')).toEqual([])
  } finally {
    await browser.close()
  }
})

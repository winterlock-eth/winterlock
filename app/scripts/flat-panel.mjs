// A disposable development build packaged as an unpacked extension, and its
// real side panel driven over the DevTools protocol. Run with Node's
// --experimental-transform-types: the panel driver is TypeScript.
import { execFileSync } from 'node:child_process'
import { readFileSync } from 'node:fs'
import { join } from 'node:path'
import { chromium, expect } from '@playwright/test'
import { Raw } from '../e2e/ext.ts'

/** Build into `out`. Both endpoints must be loopback; the build refuses others. `env` adds
 * settings, such as the test networks' (flat-testnets.mjs). */
export function buildLocalExtension(out, { wallet, rpc, relayer = '', env = {} }) {
  execFileSync(process.execPath, ['node_modules/vite/bin/vite.js', 'build', '--outDir', out, '--emptyOutDir', '--mode', 'development'], {
    env: { ...process.env, NODE_ENV: 'development', VITE_FLAT_WALLET: wallet ? '1' : '', VITE_FLAT_RPC: rpc, VITE_FLAT_RELAYER: relayer, MAINNETS_ON: '', CHAINS_ON: '', ...env },
  })
  execFileSync(process.execPath, ['scripts/build-extension.mjs', out])
}

/** Launch Chromium on `profile` with the package in `out` and open its side
 * panel. The same profile and package reopen the same extension storage.
 * `ws` is the panel's DevTools address, for a second connection to it. */
export async function openSidePanel(profile, out) {
  const browser = await chromium.launchPersistentContext(profile, {
    channel: 'chromium', headless: true, viewport: null,
    args: [`--disable-extensions-except=${out}`, `--load-extension=${out}`, '--remote-debugging-port=0'],
  })
  try {
    const worker = browser.serviceWorkers()[0] ?? await browser.waitForEvent('serviceworker')
    const extension = new URL('index.html', worker.url()).href
    const page = browser.pages()[0] ?? await browser.newPage()
    await page.goto(extension)
    const target = (await (await browser.newCDPSession(page)).send('Target.getTargetInfo')).targetInfo.targetId
    await page.evaluate(async () => {
      const { id } = await chrome.windows.getCurrent()
      const open = document.createElement('button')
      open.id = 'open-panel'
      open.textContent = 'Open'
      open.onclick = () => chrome.sidePanel.open({ windowId: id })
      document.body.prepend(open)
    })
    await page.click('#open-panel')
    const port = readFileSync(join(profile, 'DevToolsActivePort'), 'utf8').split('\n')[0]
    let ws
    await expect.poll(async () => {
      const pages = await (await fetch(`http://127.0.0.1:${port}/json/list`)).json()
      ws = pages.find(p => p.type === 'page' && p.id !== target && p.url.startsWith(extension))?.webSocketDebuggerUrl
      return ws
    }, { timeout: 15_000 }).toBeTruthy()
    return { browser, page, panel: await Raw.open(ws), ws }
  } catch (e) {
    await browser.close()
    throw e
  }
}

/** The selector for a test ID, as an expression in the panel. */
export const el = id => `document.querySelector('[data-testid="${id}"]')`

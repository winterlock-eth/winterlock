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

/** Setup's words step in the panel: the words read off the screen, "written down", then the check's
 * three questions answered with them (screens/own-words.tsx). */
export async function writeDownWords(panel) {
  await panel.until(el('words-written') + ' !== null', 'recovery words', 90_000)
  const words = await panel.eval(`[...document.querySelectorAll('.word-grid__word')].map(w => w.textContent)`)
  await panel.click('words-written')
  for (let i = 1; i <= 3; i++) {
    await panel.until(`${el('word-check')}?.textContent.includes('${i} of 3')`, `question ${i}`)
    const at = Number(await panel.eval(el('word-check') + '.dataset.position'))
    await panel.eval(`[...document.querySelectorAll('[data-testid="check-choice"]')].find(b => b.textContent === ${JSON.stringify(words[at - 1])}).click()`)
  }
  await panel.click('words-next')
}

/** What the panel may ask of the public services it uses on a test network: Safe's service for the
 * queue, and token prices. Here they are away. */
const AWAY = /^https:\/\/(api\.safe\.global|coins\.llama\.fi)\//

/** Lets no https request leave the panel. One to any other service is a failure. */
export const keepLocal = (panel, failures) => panel.route('https://*', route => {
  const request = route.request()
  if (request.method() !== 'GET' || !AWAY.test(request.url())) failures.push('Public request from the panel: ' + request.url())
  return route.fulfill({ status: 503, body: '' })
})

/** The wallet's Send on a test network from its home, as far as the form for `token` (none: ETH). */
export async function openSend(panel, token) {
  await panel.click('new-transfer')
  const row = `[...document.querySelectorAll('[data-testid="send-token"]')].find(r => (r.dataset.token ?? '') === ${JSON.stringify(token ?? '')})`
  await panel.until(row + ' !== undefined', 'the token to send')
  await panel.eval(`(${row}.closest('a') ?? ${row}.querySelector('a')).click()`)
  await panel.until(el('amount-input') + ' !== null', 'transfer form')
}

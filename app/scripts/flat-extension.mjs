// Exercise a disposable development build with the installed extension, a
// real side panel and a local page. Nothing is written to the release package.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, expect } from '@playwright/test'
import { hashMessage, hashTypedData, parseAbi } from 'viem'
import { Raw } from '../e2e/ext.ts'
import { startFlatLocal } from './flat-local.mjs'

const dir = mkdtempSync(join(tmpdir(), 'flat-ext-'))
const profile = join(dir, 'profile')
const out = join(dir, 'package')
const { proc, url, client } = await startFlatLocal()
let browser, panel
try {
  execFileSync(process.execPath, ['node_modules/vite/bin/vite.js', 'build', '--outDir', out, '--emptyOutDir'], {
    env: { ...process.env, NODE_ENV: 'development', VITE_FLAT_RPC: url, VITE_FLAT_RELAYER: '', MAINNETS_ON: '', CHAINS_ON: '' },
  })
  execFileSync(process.execPath, ['scripts/build-extension.mjs', out])
  browser = await chromium.launchPersistentContext(profile, {
    channel: 'chromium', headless: true, viewport: null,
    args: [`--disable-extensions-except=${out}`, `--load-extension=${out}`, '--remote-debugging-port=0'],
  })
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
  panel = await Raw.open(ws)
  const el = id => `document.querySelector('[data-testid="${id}"]')`
  await panel.eval("location.hash = '#/flat'")
  await panel.until(el('password-new') + ' !== null', 'fresh vault')
  for (const id of ['password-new', 'password-again']) {
    await panel.eval(`${el(id)}.value = 'disposable local test'\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  }
  await panel.click('password-set')
  await panel.click('flat-open')
  await panel.until(el('flat-safe') + ' !== null', 'local Safe', 90_000)
  const safe = await panel.eval(el('flat-safe') + '.dataset.value')
  const site = url + '/test'
  await page.route(site, route => route.fulfill({ contentType: 'text/html', body: '<title>Local dapp</title>' }))
  async function visit() {
    await page.goto(site)
    await page.evaluate(() => {
      window.addEventListener('eip6963:announceProvider', e => {
        if (e.detail.info.rdns === 'eth.winterlock') window.wallet = e.detail.provider
      })
      window.dispatchEvent(new Event('eip6963:requestProvider'))
    })
    await page.waitForFunction(() => !!window.wallet)
  }
  const request = (method, params = []) => page.evaluate(async args => {
    try { return await window.wallet.request(args) } catch (e) { return e.code }
  }, { method, params }).catch(e => e.message)
  async function approve() {
    await panel.until(el('flat-origin') + ' !== null', 'request')
    assert.equal(await panel.eval(el('flat-origin') + '.textContent'), url)
    await panel.eval(el('flat-site-approve') + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
    await panel.until(el('flat-site') + ' === null', 'approval')
  }
  await visit()
  await expect.poll(() => request('eth_chainId')).toBe('0x7a69')
  assert.deepEqual(await request('eth_accounts'), [])
  assert.equal(await request('personal_sign', ['test', safe]), 4100)
  const joinSite = request('eth_requestAccounts')
  await approve()
  assert.deepEqual(await joinSite, [safe])
  const no = request('personal_sign', ['Reject me', safe])
  await panel.click('flat-site-reject')
  assert.equal(await no, 4001)
  const data = {
    types: { Mail: [{ name: 'text', type: 'string' }] },
    primaryType: 'Mail', message: { text: 'Read this local mail' }, domain: { chainId: 31337 },
  }
  const text = 'Sign in locally'
  for (const [method, params, body, hash] of [
    ['personal_sign', [text, safe], text, hashMessage(text)],
    ['eth_signTypedData_v4', [safe, JSON.stringify(data)], data.message.text, hashTypedData(data)],
  ]) {
    const signature = request(method, params)
    await panel.until(`${el('flat-site-message')}?.textContent.includes(${JSON.stringify(body)})`, 'message')
    await approve()
    const magic = await client.readContract({
      address: safe, abi: parseAbi(['function isValidSignature(bytes32,bytes) view returns (bytes4)']),
      functionName: 'isValidSignature', args: [hash, await signature],
    })
    assert.equal(magic, '0x1626ba7e')
  }
  assert.equal(await request('eth_signTypedData_v4', [safe, { ...data, domain: { chainId: 1 } }]), -32602)
  assert.equal(await request('eth_sendTransaction', []), 4200)
  await visit()
  assert.deepEqual(await request('eth_accounts'), [])
  assert.deepEqual(panel.problems, [])
  console.log('Flat extension passed. The local Safe verified both messages and the page lost access on navigation.')
} catch (e) {
  if (panel) console.error(panel.problems, await panel.eval('document.body.innerText.slice(0, 1000)').catch(() => 'closed'))
  throw e
} finally {
  panel?.close()
  await browser?.close()
  proc.kill()
  rmSync(dir, { recursive: true, force: true })
}

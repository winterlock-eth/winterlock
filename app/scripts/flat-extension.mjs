// Exercise a disposable development build with the installed extension, a
// real side panel and a local page. Nothing is written to the release package.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, expect } from '@playwright/test'
import { hashMessage, hashTypedData, keccak256, parseAbi, parseEther, toHex, zeroHash } from 'viem'
import { Raw } from '../e2e/ext.ts'
import { startFlatLocal } from './flat-local.mjs'
import { exerciseWalletTransfer } from './flat-transfer.mjs'

const ordinary = process.argv.includes('--wallet')
const dir = mkdtempSync(join(tmpdir(), 'flat-ext-'))
const profile = join(dir, 'profile')
const out = join(dir, 'package')
const { proc, url, client, account } = await startFlatLocal()
let browser, panel
try {
  execFileSync(process.execPath, ['node_modules/vite/bin/vite.js', 'build', '--outDir', out, '--emptyOutDir', '--mode', 'development'], {
    env: { ...process.env, NODE_ENV: 'development', VITE_FLAT_WALLET: ordinary ? '1' : '', VITE_FLAT_RPC: url, VITE_FLAT_RELAYER: '', MAINNETS_ON: '', CHAINS_ON: '' },
  })
  execFileSync(process.execPath, ['scripts/build-extension.mjs', out])
  if (ordinary) {
    const manifest = JSON.parse(readFileSync(join(out, 'manifest.json'), 'utf8'))
    assert.equal(manifest.key, undefined)
    for (const script of manifest.content_scripts) assert.deepEqual(script.matches, ['http://127.0.0.1/*'])
    assert.deepEqual(JSON.parse(readFileSync(join(out, 'networks.json'), 'utf8')).ids, [31337])
  }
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
  // The target may exist before the panel has mounted its router.
  // Enter through the visible control in both profiles.
  await panel.click('welcome-create')
  const creation = ordinary ? '#/setup/start/create' : '#/flat'
  await panel.until(`location.hash === ${JSON.stringify(creation)}`, 'creation route')
  await panel.until(el('password-new') + ' !== null', 'fresh vault')
  for (const id of ['password-new', 'password-again']) {
    await panel.eval(`${el(id)}.value = 'disposable local test'\n${el(id)}.dispatchEvent(new Event('input', { bubbles: true }))`)
  }
  await panel.click('password-set')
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
  let safe
  if (ordinary) {
    const value = id => panel.eval(el(id) + '.dataset.value')
    await panel.until(el('wallet-confirm') + ' !== null', 'review', 90_000)
    const badge = id => panel.eval(el(id) + ".closest('.addr, .receive__address').querySelector('.addr-pic__cue') !== null")
    safe = await value('wallet-safe')
    assert.equal(await badge('wallet-safe'), false)
    const owner = await value('wallet-owner')
    const before = await client.getBlockNumber()
    assert.equal(await client.getCode({ address: safe }), undefined)
    assert.equal(await client.getCode({ address: owner }), undefined)
    await panel.eval("window.previousReview = " + el('wallet-confirm') + "; location.hash = '#/'")
    await panel.until(el('wallet-confirm') + ' !== null && ' + el('wallet-confirm') + ' !== window.previousReview', 'resume review')
    assert.equal(await value('wallet-safe'), safe)
    assert.equal(await value('wallet-owner'), owner)
    assert.equal(await client.getBlockNumber(), before)
    await panel.eval(el('wallet-confirm') + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
    await panel.until(el('safe') + ' !== null', 'wallet home', 90_000)
    assert.equal(await badge('wallet-safe'), true)
    const deployed = await client.getBlockNumber()
    assert.deepEqual(await client.readContract({
      address: safe, abi: parseAbi(['function getOwners() view returns (address[])']), functionName: 'getOwners',
    }), [owner])
    await panel.click('go-receive')
    await panel.until(el('receive-address') + ' !== null', 'Safe receive address')
    assert.equal(await value('receive-address'), safe)
    assert.equal(await badge('receive-address'), true)
    await panel.eval("location.hash = '#/'")
    await panel.until(el('safe') + ' !== null', 'back home')
    await panel.click('bar-menu-button')
    await panel.click('menu-settings')
    await panel.click('lock-now')
    await panel.until(el('password') + ' !== null', 'locked')
    await visit()
    assert.equal(await request('eth_chainId'), '0x7a69')
    assert.deepEqual(await request('eth_accounts'), [])
    await panel.eval(`${el('password')}.value = 'disposable local test'\n${el('password')}.dispatchEvent(new Event('input', { bubbles: true }))`)
    await panel.click('unlock')
    await panel.until(el('lock-panel') + ' !== null', 'return to settings')
    await panel.eval("location.hash = '#/'")
    await panel.until(el('safe') + ' !== null', 'reopened home')
    assert.equal(await value('wallet-safe'), safe)
    assert.equal(await client.getBlockNumber(), deployed)
    assert.equal(await panel.eval(`new Promise(resolve => {
      const open = indexedDB.open('winterlock')
      open.onsuccess = () => {
        const db = open.result
        const tx = db.transaction(['settings', 'device'])
        const saved = tx.objectStore('settings').get('flat-owner.v1')
        const count = tx.objectStore('device').count()
        tx.oncomplete = () => {
          resolve(count.result === 0 && !!saved.result?.sealed && !('value' in saved.result))
          db.close()
        }
      }
    })`), true)
  } else {
    await panel.click('flat-open')
    await panel.until(el('flat-safe') + ' !== null', 'local Safe', 90_000)
    safe = await panel.eval(el('flat-safe') + '.dataset.value')
  }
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
  if (ordinary) {
    await exerciseWalletTransfer({ panel, el, client, safe, account })
    // Read only: Activity lists the payment and the ETH that funded it, and ETH's page its balance.
    const wei = id => panel.eval(`${el(id)}.dataset.value`)
    assert.equal(await wei('balance-figure'), String(parseEther('0.9')))
    await panel.click('activity-action')
    await panel.until(el('activity-list') + ' !== null', 'activity')
    assert.deepEqual(await panel.eval(`[...document.querySelectorAll('[data-testid="activity-row"]')]
      .map(r => r.dataset.kind + ' ' + r.querySelector('[data-testid="activity-amount"] [data-value]').dataset.value)`),
    [`sent ${parseEther('0.1')}`, `received ${parseEther('1')}`])
    await panel.eval("location.hash = '#/'")
    await panel.until(el('token-row') + ' !== null', 'tokens')
    await panel.click('token-row')
    await panel.until(el('token-amount') + ' !== null', 'ETH page')
    assert.equal(await wei('token-amount'), String(parseEther('0.9')))
    await panel.eval("location.hash = '#/'")
    await panel.until(el('safe') + ' !== null', 'home after the token page')
    const guard = keccak256(toHex('guard_manager.guard.address'))
    await client.request({ method: 'anvil_setStorageAt', params: [safe, guard, toHex(1, { size: 32 })] })
    await panel.click('go-receive')
    await panel.until(el('error') + '?.textContent.includes("Safe guard")', 'refuse unexpected guard')
    assert.equal(await panel.eval(el('receive-address') + ' === null'), true)
    await client.request({ method: 'anvil_setStorageAt', params: [safe, guard, zeroHash] })
    await panel.eval("location.hash = '#/'")
    await panel.until(el('safe') + ' !== null', 'recheck restored Safe')
    await client.request({ method: 'anvil_setCode', params: [safe, '0x00'] })
    await panel.click('go-receive')
    await panel.until(el('error') + '?.textContent.includes("Safe proxy")', 'refuse changed Safe runtime')
    for (const id of ['receive-address', 'wallet-safe', 'safe', 'welcome-create', 'flat-open'])
      assert.equal(await panel.eval(el(id) + ' === null'), true)
  }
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

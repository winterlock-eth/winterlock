// Driven by FlatLabTest.kt over stdin/out. No test hooks in the extension.
// Chromium opens a real extension page and microphone worklet. Replace only
// the incoming PCM stream with the Android encoder's packets at 48 kHz.
import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { fileURLToPath } from 'node:url'
import { chromium } from 'playwright'
import { startFlatLocal } from './flat-local.mjs'

const cold = process.argv[3] === 'cold'
const input = process.stdin[Symbol.asyncIterator]()
let pending = Buffer.alloc(0)
async function read(size) {
  while (pending.length < size) {
    const { done, value } = await input.next()
    assert(!done, 'Phone test stopped')
    pending = Buffer.concat([pending, value])
  }
  const bytes = pending.subarray(0, size)
  pending = pending.subarray(size)
  return bytes
}
const integer = async () => (await read(4)).readUInt32BE()

const dir = mkdtempSync(join(tmpdir(), 'phone-extension-'))
const out = join(dir, 'extension')
const root = fileURLToPath(new URL('../', import.meta.url))
const { proc, url, client } = await startFlatLocal()
const recipient = '0x0000000000000000000000000000000000000777'
const password = 'disposable local phone test'
let browser, page
const el = id => page.getByTestId(id)
const click = id => el(id).click()
const hold = async id => {
  await el(id).focus()
  await page.keyboard.down('Enter')
  await page.waitForTimeout(1700)
  await page.keyboard.up('Enter')
}

async function open(restart = false) {
  await browser?.close()
  browser = await chromium.launchPersistentContext(join(dir, 'profile'), {
    channel: 'chromium', headless: true, viewport: { width: 360, height: 800 },
    args: [`--disable-extensions-except=${out}`, `--load-extension=${out}`,
      '--use-fake-device-for-media-stream', '--use-fake-ui-for-media-stream'],
  })
  const worker = browser.serviceWorkers()[0] ?? await browser.waitForEvent('serviceworker')
  page = browser.pages()[0] ?? await browser.newPage()
  page.on('pageerror', e => console.error(e.message))
  page.setDefaultTimeout(15000)
  await page.goto(new URL('index.html', worker.url()).href)
  await page.evaluate(() => {
    window.AudioWorkletNode = class extends AudioWorkletNode {
      constructor(...args) {
        super(...args)
        Object.defineProperty(this.port, 'onmessage', { set: f => { window.pushPacket = f } })
      }
    }
  })
  if (restart) {
    await el('password').fill(password)
    await click('unlock')
  } else {
    await click('welcome-phone')
    await el('password-new').fill(password)
    await el('password-again').fill(password)
    await click('password-set')
  }
}

async function scan() {
  return page.locator('.qr-frame__svg').evaluate(svg => {
    const width = svg.viewBox.baseVal.width - 8
    const bits = Array(width * width).fill('0')
    const cells = svg.querySelector('path').getAttribute('d')
    for (const [, x, y] of cells.matchAll(/M(\d+) (\d+)h1v1h-1z/g))
      bits[(Number(y) - 4) * width + Number(x) - 4] = '1'
    return bits.join('')
  })
}

async function audio() {
  await page.evaluate(() => { delete window.pushPacket })
  await click('phone-listen')
  await page.waitForFunction(() => !!window.pushPacket)
  const expected = await read(await integer())
  const count = await integer()
  assert.equal(count, { 65: 4, 9328: 88, 1704: 17 }[expected.length])
  for (let i = 0; i < count; i++) {
    const pcm = await read(await integer())
    if (i === (count === 4 ? 0 : 5)) continue
    await page.evaluate(data => {
      const samples = new Int16Array(Uint8Array.from(atob(data), c => c.charCodeAt(0)).buffer)
      window.pushPacket({ data: Float32Array.from(samples, x => x / 32768) })
    }, pcm.toString('base64'))
  }
}

try {
  execFileSync(process.execPath, ['node_modules/vite/bin/vite.js', 'build', '--outDir', out, '--emptyOutDir', '--mode', 'development'], {
    cwd: root, env: { ...process.env, NODE_ENV: 'development', VITE_FLAT_WALLET: '1', VITE_FLAT_RPC: url,
      VITE_FLAT_RELAYER: '', MAINNETS_ON: '', CHAINS_ON: '' },
  })
  execFileSync(process.execPath, ['scripts/build-extension.mjs', out], { cwd: root })
  await open()
  await audio()
  await click('phone-prepare')
  const safe = await el('phone-safe').getAttribute('data-value')
  const first = await scan()
  await open(true)
  assert.equal(await scan(), first)
  console.log((await el('phone-registration').getAttribute('data-value')).slice(2))
  console.log(first)
  await audio()
  await hold('phone-install')
  await el('error').waitFor()
  assert.equal(await client.getCode({ address: safe }), undefined)
  await page.getByRole('button', { name: 'Listen again' }).click()
  await audio()
  await hold('phone-install')
  await el('phone-balance').waitFor()
  assert.match(await el('phone-profile').innerText(), cold ? /payments on Android/ : /Payments in this browser/)
  await click('phone-fund')
  await el('phone-fund').waitFor({ state: 'detached' })
  assert.equal(await client.getBalance({ address: safe }), 10n ** 18n)
  const before = await client.getBalance({ address: recipient })
  await open(true)
  for (const amount of [1, 3]) {
    await el('phone-to').fill(recipient)
    await el('phone-amount').fill('0.00000000000000000' + amount)
    await click('phone-review')
    await click('phone-request')
    if (cold) {
      const request = await scan()
      console.log(request)
      if (amount === 1) {
        // The phone signed, but its first reply was lost.
        await read(await integer())
        const count = await integer()
        for (let i = 0; i < count; i++) await read(await integer())
        await open(true)
        assert.equal(await scan(), request)
        console.log(request)
      }
      await audio()
      if (amount === 3) {
        await el('error').waitFor()
        assert.equal(await el('phone-send').count(), 0)
        assert.equal(await scan(), request)
        await audio()
      }
    } else await hold('phone-sign')
    await el('phone-send').waitFor()
    await open(true)
    await el('phone-send').waitFor()
    if (amount === 3) {
      await click('phone-cancel')
      await hold('phone-confirm-cancel')
      if (cold) { console.log(await scan()); await audio() }
      else await hold('phone-sign')
    }
    await hold('phone-send')
    await el('phone-outcome').waitFor()
    assert.equal(await el('phone-outcome').innerText(), amount === 1 ? 'Payment confirmed' : 'Cancellation confirmed')
    assert.equal(await client.getBalance({ address: recipient }), before + 1n)
  }
  await el('phone-exhausted').waitFor()
  assert.equal(await el('phone-review').count(), 0)
  console.log('done')
} catch (error) {
  console.error('Phone rehearsal failed', error.message.slice(0, 400))
  if (page && !page.isClosed()) console.error((await page.locator('body').innerText()).slice(-400))
  process.exitCode = 1
} finally {
  await browser?.close()
  proc.kill()
  process.stdin.destroy()
  rmSync(dir, { recursive: true, force: true })
}

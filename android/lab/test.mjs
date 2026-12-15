// Feed the real Kotlin encoder into the browser decoder at a simulated 8 kHz.
// Only public data and signed replies cross stdin. stdout carries QR text.
import assert from 'node:assert/strict'
import { spawn } from 'node:child_process'
import { createRequire } from 'node:module'
import { once } from 'node:events'
import { createInterface } from 'node:readline'
import { setTimeout as sleep } from 'node:timers/promises'
import { pathToFileURL } from 'node:url'

const assets = process.argv[2]
const cold = process.argv[3] === 'cold'
const { chromium } = createRequire(new URL('../../app/package.json', import.meta.url))('playwright')
const { AudioReceiver } = await import(pathToFileURL(assets + '/receiver.mjs'))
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
async function receive() {
  const expected = await read(await integer())
  const count = await integer()
  assert.equal(count, { 65: 4, 9320: 88, 1704: 17 }[expected.length])
  let decoded
  const receiver = new AudioReceiver(8000, () => {}, bytes => { decoded = Buffer.from(bytes) })
  for (let i = 0; i < count; i++) {
    const pcm = await read(await integer())
    // Lose a whole packet, including the first one on the short exchanges.
    if (i === (count === 4 ? 0 : 5)) continue
    receiver.push(Float32Array.from({ length: pcm.length / 12 }, (_, j) => pcm.readInt16LE(j * 12) / 32768))
  }
  assert.deepEqual(decoded, expected)
  return decoded.toString('hex')
}

const lab = spawn(process.execPath, ['../ci/flat-lab.mjs', assets], {
  env: { ...process.env, PORT: '0' }, stdio: ['ignore', 'pipe', 'inherit'],
})
process.once('SIGTERM', () => { lab.kill(); process.exit(1) })
let browser
try {
  const [base] = await once(createInterface({ input: lab.stdout }), 'line')
  const origin = new URL(base).origin
  const post = (step, hex) => fetch(base + 'reply', {
    method: 'POST', headers: { origin, 'content-type': 'application/json' },
    body: JSON.stringify({ step, hex }),
  })
  browser = await chromium.launch()
  const page = await browser.newPage()
  page.setDefaultTimeout(15000)
  page.on('pageerror', error => console.error(error.message))
  await page.goto(base)
  const actions = { pay: 'Sign and send 1 wei', retry: 'Repeat the signature', hold: 'Sign and hold 3 wei', cancel: 'Sign and send cancellation' }
  for (const step of ['material', ...(cold ? [] : ['tree']), 'pair', ...Object.keys(actions), 'done']) {
    let state
    do {
      await sleep(75)
      state = await (await fetch(base + 'state')).json()
    } while (['preparing', 'checking'].includes(state.step))
    assert.equal(state.step, step)
    if (step === 'done') {
      assert.equal(state.finalNonce, '2')
      assert(state.exactRetry && state.cancellation && state.heldRejected)
      await page.getByText('Rehearsal complete', { exact: true }).waitFor()
      console.log('done')
      break
    }
    if (step !== 'material') assert.equal(state.cold, cold)
    if (!cold && (step === 'tree' || actions[step])) {
      const button = step === 'tree' ? page.locator('#create-tree') : page.getByRole('button', { name: actions[step], exact: true })
      const [response] = await Promise.all([
        page.waitForResponse(r => r.url() === base + 'reply' && r.request().method() === 'POST'),
        button.click(),
      ])
      assert.equal(response.status(), 200)
      continue
    }
    if (step !== 'material') {
      await page.waitForFunction(step => document.querySelector('#qr').src.endsWith(step + '.svg') &&
        document.querySelector('#qr').naturalWidth > 0, step)
      if (step === 'pair') console.log(state.registration)
      console.log(state.request)
    }
    const hex = await receive()
    if (step === 'pay' || step === 'pair') {
      const bad = hex.slice(0, -1) + (hex.endsWith('0') ? '1' : '0')
      assert.equal((await post(step, bad)).status, 400)
    }
    assert.equal((await post(step, hex)).status, 200)
  }
} finally {
  lab.kill()
  process.stdin.destroy()
  await browser?.close()
}

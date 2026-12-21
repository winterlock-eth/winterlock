// The offline signer phone, both ways, on the local chain's test page: the page's animated request
// is collected as a phone would, a stand-in answers it, and Chromium's fake camera films the
// animated reply for the page's reader.
import { mkdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { type Page, expect, test } from '@playwright/test'
import { type ViteDevServer, createServer } from 'vite'
import { startFlatLocal } from '../scripts/flat-local.mjs'

const dir = join(import.meta.dirname, '../test-results/signer-camera')
const film = join(dir, `reply-${process.pid}.y4m`)
test.use({
  permissions: ['camera'],
  launchOptions: { args: ['--use-fake-device-for-media-stream', `--use-file-for-fake-video-capture=${film}`] },
})

let chain: Awaited<ReturnType<typeof startFlatLocal>>
let server: ViteDevServer
let home: string
let admin: typeof import('../src/wasm/admin.js')
let phone: typeof import('../test/signer-phone')
let request: typeof import('../src/lib/signer-request')
let helpers: typeof import('../test/flat-helpers')

test.beforeAll(async () => {
  mkdirSync(dir, { recursive: true })
  chain = await startFlatLocal()
  process.env.VITE_FLAT_WALLET = '1'
  process.env.VITE_FLAT_RPC = chain.url
  server = await createServer({ mode: 'development', server: { host: '127.0.0.1', port: 0 } })
  await server.listen()
  home = server.resolvedUrls!.local[0]
  // through Vite, for the build's flags
  admin = await server.ssrLoadModule('/src/wasm/admin.js') as typeof admin
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
  helpers = await server.ssrLoadModule('/test/flat-helpers.ts') as typeof helpers
  phone = await server.ssrLoadModule('/test/signer-phone.ts') as typeof phone
  request = await server.ssrLoadModule('/src/lib/signer-request.ts') as typeof request
})

test.afterAll(async () => {
  delete process.env.VITE_FLAT_WALLET
  delete process.env.VITE_FLAT_RPC
  chain?.proc.kill()
  await server?.close()
  rmSync(film, { force: true })
})

function codes(message: Uint8Array, spare = 6): string[] {
  const code = new admin.RequestCode(message)
  return Array.from({ length: code.parts() + spare }, () => code.next())
}

/** The codes as a camera sees them (Y4M, 12 frames a second), each for 3 frames: the phone's 4 a second. */
function filmCodes(texts: string[]) {
  const [w, h] = [640, 480]
  const video = [Buffer.from(`YUV4MPEG2 W${w} H${h} F12:1 Ip A1:1 C420jpeg\n`)]
  for (const text of texts) {
    const m = admin.qrModules(text)
    const n = m[0]
    const scale = Math.floor((h - 40) / (n + 8))
    const [x0, y0] = [Math.floor((w - n * scale) / 2), Math.floor((h - n * scale) / 2)]
    const grey = Buffer.alloc(w * h, 235)
    for (let y = 0; y < n * scale; y++) for (let x = 0; x < n * scale; x++)
      if (m[1 + Math.floor(y / scale) * n + Math.floor(x / scale)] === 1) grey[(y0 + y) * w + x0 + x] = 20
    const frame = Buffer.concat([Buffer.from('FRAME\n'), grey, Buffer.alloc((w * h) / 2, 128)])
    video.push(frame, frame, frame)
  }
  writeFileSync(film, Buffer.concat(video))
}

/** Collects the page's animated request, and answers it. */
async function answer(page: Page, key: ReturnType<typeof phone.testKey>): Promise<Uint8Array> {
  const scanned = new admin.Answer()
  const shown = page.getByTestId('signer-request')
  await expect.poll(async () => JSON.parse(scanned.take((await shown.getAttribute('data-value'))!)).done, { intervals: [100], timeout: 60_000 }).toBe(true)
  const bytes = `0x${Buffer.from(scanned.bytes()).toString('hex')}` as const
  const asked = request.signerRequest(phone.readRequest(bytes, key.public))
  expect(asked.bytes).toBe(bytes)
  return phone.phoneReply(helpers.directCore(), asked, [key])
}

test('the page reads a filmed reply, refuses another request’s, and a cancel or a lock ends the request', async ({ page }) => {
  const by = (id: string) => page.getByTestId(id)
  const paste = async (reader: string, text: string) => {
    await by(reader).locator('summary').click()
    await by(reader).getByTestId('reader-paste').fill(text)
    await by(reader).getByTestId('reader-paste-read').click()
  }
  const key = phone.testKey(helpers.wasm, 'leanSphincsF', 1)
  await page.goto(home + '#/flat')
  await by('password-new').fill('a disposable test password')
  await by('password-again').fill('a disposable test password')
  await by('password-set').click()

  await by('signer-setup').click()
  await paste('signer-setup-reader', codes(Buffer.from('574c5331' + key.public.slice(2), 'hex')).join('\n'))
  await expect(by('signer-manager')).toHaveAttribute('data-value', key.public)

  await by('signer-ask').click()
  const cancelled = await answer(page, key)
  await by('signer-cancel').click()
  await expect(page.getByText('Phone request cancelled. Nothing submitted.')).toBeVisible()
  await expect(by('signer-request')).toHaveCount(0)

  // a deadline is in seconds: the next request differs once the second has passed
  await page.waitForTimeout(1_100)
  await by('signer-ask').click()
  const reply = await answer(page, key)
  await paste('signer-reader', codes(cancelled).join('\n'))
  await expect(by('reader-refused')).toContainText('different request')
  await expect(by('signer-verified')).toHaveCount(0)

  filmCodes(codes(reply))
  await by('reader-camera').click()
  await expect(by('reader-progress')).toContainText('parts', { timeout: 60_000 })
  await expect(by('signer-verified')).toHaveAttribute('data-value', /^0x[\da-f]{64}$/, { timeout: 120_000 })
  await expect(by('signer-request')).toHaveCount(0)

  await by('signer-ask').click()
  await expect(by('signer-request')).toBeVisible()
  await page.evaluate(() => { location.hash = '#/' })
  await expect(by('signer-request')).toHaveCount(0)
})

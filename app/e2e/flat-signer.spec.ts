// The offline signer phone, both ways, on the local chain's test page: the page's animated request
// is collected and signed by the phone's own core (android/testtool/examples/signer_phone.rs), and
// Chromium's fake camera films the animated reply for the page's reader.
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { type Page, expect, test } from '@playwright/test'
import { type ViteDevServer, createServer } from 'vite'
import { startFlatLocal } from '../scripts/flat-local.mjs'

const dir = join(import.meta.dirname, '../test-results/signer-camera')
const film = join(dir, `reply-${process.pid}.y4m`)
test.use({
  channel: 'chromium', // the headless shell has no camera
  permissions: ['camera'],
  launchOptions: { args: ['--use-fake-device-for-media-stream', `--use-file-for-fake-video-capture=${film}`] },
})

let chain: Awaited<ReturnType<typeof startFlatLocal>>
let server: ViteDevServer
let home: string
let admin: typeof import('../src/wasm/admin.js')
let phone: string
const root = join(import.meta.dirname, '../..')
const run = (mode: string, input = '') => spawnSync(join(root, 'target/release/examples/signer_phone'), [mode, phone], { input, encoding: 'utf8' })

test.beforeAll(async () => {
  test.setTimeout(900_000) // the first build of the phone's core
  mkdirSync(dir, { recursive: true })
  phone = mkdtempSync(join(dir, 'phone-'))
  execFileSync('cargo', ['build', '--locked', '--quiet', '--release', '-p', 'winterlock-admin-tool', '--example', 'signer_phone', '--features', 'winterlock-admin/flat-prototype'], { cwd: root, stdio: 'inherit' })
  chain = await startFlatLocal()
  process.env.VITE_FLAT_RPC = chain.url
  server = await createServer({ mode: 'development', server: { host: '127.0.0.1', port: 0 } })
  await server.listen()
  home = server.resolvedUrls!.local[0]
  admin = await import('../src/wasm/admin.js')
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
})

test.afterAll(async () => {
  delete process.env.VITE_FLAT_RPC
  chain?.proc.kill()
  await server?.close()
  rmSync(film, { force: true })
  rmSync(phone, { recursive: true, force: true })
})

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

/** The page's animated request, until the phone's own reader has it all, and the phone's reply. */
async function answer(page: Page): Promise<string[]> {
  const seen = new Set<string>()
  const scanned = new admin.Answer()
  const shown = page.getByTestId('signer-request')
  await expect.poll(async () => {
    const text = (await shown.getAttribute('data-value'))!
    seen.add(text)
    return JSON.parse(scanned.take(text)).done
  }, { intervals: [100], timeout: 60_000 }).toBe(true)
  const { status, stdout, stderr } = run('sign', [...seen].join('\n'))
  expect(stderr).toBe('')
  expect(status).toBe(0)
  return stdout.trim().split('\n')
}

test.use({ actionTimeout: 45_000 })
test('the phone’s core pairs and signs, the page films each reply, and a cancel or another route ends a request', async ({ page }) => {
  const by = (id: string) => page.getByTestId(id)
  const paste = async (reader: string, lines: string[]) => {
    await by(reader).locator('summary').click()
    await by(reader).getByTestId('reader-paste').fill(lines.join('\n'))
    await by(reader).getByTestId('reader-paste-read').click()
  }
  const filmed = async (what: string, reply: string[], proofs: number) => {
    filmCodes(reply)
    await by('reader-camera').click()
    await expect(by('reader-progress')).toBeVisible({ timeout: 60_000 })
    await expect(by('signer-verified')).toHaveAttribute('data-what', what, { timeout: 120_000 })
    expect((await by('signer-verified').getAttribute('data-value'))!.split(' ')).toHaveLength(proofs)
    await expect(by('signer-request')).toHaveCount(0)
  }
  await page.goto(home + '#/flat')
  await by('password-new').fill('a disposable test password')
  await by('password-again').fill('a disposable test password')
  await by('password-set').click()

  await by('signer-setup').click()
  await paste('signer-setup-reader', run('setup').stdout.trim().split('\n'))
  await expect(by('signer-manager')).toHaveAttribute('data-value', /^0x[\da-f]{64}$/)

  await by('signer-ask-pairing').click()
  const cancelled = await answer(page)
  await by('signer-cancel').click()
  await expect(page.getByText('Phone request cancelled. Nothing submitted.')).toBeVisible()
  await expect(by('signer-request')).toHaveCount(0)
  await expect(by('signer-ask-payment')).toHaveCount(0)

  // a grant with the new key's possession; the deadline makes it another request than the first
  await page.waitForTimeout(1_100)
  await by('signer-ask-pairing').click()
  const paired = await answer(page)
  await paste('signer-reader', cancelled)
  await expect(page.getByRole('dialog').getByTestId('error')).toContainText('different request')
  await expect(by('signer-verified')).toHaveCount(0)
  await filmed('pairing', paired, 2)

  for (const what of ['payment', 'message', 'typed']) {
    await by(`signer-ask-${what}`).click()
    await filmed(what, await answer(page), 1)
  }

  await by('signer-ask-payment').click()
  await expect(by('signer-request')).toBeVisible()
  await page.evaluate(() => { location.hash = '#/' })
  await expect(by('signer-request')).toHaveCount(0)
})

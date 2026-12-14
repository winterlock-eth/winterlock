// The three primary choices on the redesigned welcome screen. More options uses a different route.
import { readFileSync } from 'node:fs'
import { chromium, expect, test, type Page } from '@playwright/test'
import { getAddress } from 'viem'
import { soloSafe } from '../src/lib/solo'
import { initSync, scan } from '../src/wasm/admin.js'
import { deviceRecord, pickWord, tid, useRelayer } from './admin'
import { FakeService } from './fake-service'
import { startGrantRelayer, usdcBalance } from './grant'
import { BOB, LocalChain, useLocalRpc } from './local'
import { TestRelayer, haveRelayerBuild } from './relayer'

// Decode the rendered image, independently of the adjacent address and the SVG's label.
async function receiveCode(page: Page) {
  const png = await tid(page, 'receive').locator('svg[role="img"]').screenshot()
  const { grey, width, height } = await page.evaluate(async data => {
    const img = new Image()
    img.src = 'data:image/png;base64,' + data
    await img.decode()
    const canvas = document.createElement('canvas')
    const width = canvas.width = img.naturalWidth
    const height = canvas.height = img.naturalHeight
    const ctx = canvas.getContext('2d')!
    ctx.drawImage(img, 0, 0)
    const rgba = ctx.getImageData(0, 0, width, height).data
    return { grey: Array.from(rgba.filter((_, i) => i % 4 === 1)), width, height }
  }, png.toString('base64'))
  initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
  return scan(grey, width, height)
}

for (const intent of ['create', 'wallet', 'safe']) {
  test(`Chromium welcome: ${intent} reaches its own destination after the backup check`, async () => {
    const dir = process.env.EXTENSION_DIR
    test.skip(!dir || !haveRelayerBuild(), 'needs the packaged extension and relayer')
    const chain = new LocalChain()
    const relayer = new TestRelayer()
    const ctx = await chromium.launchPersistentContext('', {
      channel: 'chromium', headless: true, viewport: { width: 320, height: 720 },
      args: [`--disable-extensions-except=${dir}`, `--load-extension=${dir}`],
    })
    try {
      await ctx.route(/^https?:\/\/(?!localhost|127\.0\.0\.1)/, r => r.abort())
      await chain.fork('state')
      if (intent === 'create') await startGrantRelayer(chain, relayer)
      else await relayer.start(chain)
      const sw = ctx.serviceWorkers()[0] ?? await ctx.waitForEvent('serviceworker')
      const base = `chrome-extension://${new URL(sw.url()).host}/index.html?`
      const p = await ctx.newPage()
      p.setDefaultTimeout(30_000)
      await new FakeService(chain.client() as any, await chain.client().getBlockNumber()).install(p)
      await useLocalRpc(p, base, chain.url)
      await useRelayer(p, base, relayer.url)
      await p.goto(`${base}/#/`)
      await tid(p, 'welcome-' + intent).click()
      // "I have a wallet" and "I have a Safe" say what happens first; Next goes on to the password
      if (intent !== 'create') await tid(p, 'intro-next').click()
      await expect(tid(p, 'admin-words')).toBeVisible({ timeout: 30_000 })
      const words = (await tid(p, 'admin-words').getAttribute('data-value'))!.split(' ')
      expect(words.length).toBe(12)
      await tid(p, 'admin-words-written').click()
      await expect(tid(p, 'admin-words')).toHaveCount(0)
      // one word at a time: the first of three asked, the next one not yet
      await expect(tid(p, 'check-word-0')).toBeVisible()
      await expect(tid(p, 'check-word-1')).toHaveCount(0)
      for (let i = 0; i < 3; i++) await pickWord(p, i, words)
      const owner = getAddress((await tid(p, 'owner-address').getAttribute('data-value'))!)
      await tid(p, 'key-next').click()
      if (intent === 'safe') {
        await expect(tid(p, 'join-safe-input')).toBeVisible({ timeout: 90_000 })
        const safe = await chain.createSafe([owner], 2n)
        await tid(p, 'join-safe-input').fill(safe)
        await tid(p, 'join-check').click()
        await expect(tid(p, 'join-state')).toHaveAttribute('data-state', 'ready', { timeout: 30_000 })
        await expect(tid(p, 'join-target')).toHaveAttribute('data-safe', safe)
      } else {
        const wallet = soloSafe(owner)
        if (intent === 'create') {
          await expect(tid(p, 'go-receive')).toBeVisible({ timeout: 90_000 })
          await tid(p, 'go-receive').click()
        }
        await expect(tid(p, 'receive-address')).toHaveAttribute('data-value', wallet, { timeout: 90_000 })
        await expect(tid(p, 'receive-network')).toContainText('Sepolia')
        expect(await receiveCode(p)).toEqual([wallet])
        await expect(tid(p, 'receive-move')).toHaveCount(intent === 'wallet' ? 1 : 0)
        if (intent === 'create') {
          // Follow the store reviewer's first payment all the way to the recipient's balance.
          await p.getByRole('link', { name: 'Back', exact: true }).click()
          await tid(p, 'create-now').click()
          await expect(tid(p, 'safe-balance')).toHaveAttribute('data-usdc', '10000000', { timeout: 120_000 })
          const before = await usdcBalance(chain, BOB)
          await tid(p, 'new-transfer').click()
          await expect(tid(p, 'asset')).toHaveValue('usdc', { timeout: 30_000 })
          await tid(p, 'to-input').fill(BOB)
          await expect(tid(p, 'to-address')).toHaveAttribute('data-value', BOB)
          await tid(p, 'amount-input').fill('0.5')
          await tid(p, 'review').click()
          await expect(tid(p, 'relayer-cost')).toContainText('USDC', { timeout: 60_000 })
          await tid(p, 'sign-send').click()
          await expect(tid(p, 'done')).toContainText('The relayer sent it: executed', { timeout: 120_000 })
          expect(await usdcBalance(chain, BOB)).toBe(before + 500_000n)
        } else {
          await tid(p, 'receive-done').click()
          await expect(tid(p, 'safe-address')).toHaveAttribute('data-value', wallet)
        }
      }
      expect(getAddress((await deviceRecord(p)).owner)).toBe(owner)
    } finally {
      relayer.stop()
      chain.stop()
      await ctx.close()
    }
  })
}

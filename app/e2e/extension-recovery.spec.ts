// Restore into an empty Chromium profile. Only the words and the local chain and relayer
// survive closing the first browser. No storage is copied between profiles.
import { chromium, expect, test, type BrowserContext, type Page } from '@playwright/test'
import { parseEther } from 'viem'
import { soloSafe } from '../src/lib/solo'
import { deviceRecord, haveWords, newWords, pairHere, settingOf, sendToken, tid, useRelayer } from './admin'
import { FakeService } from './fake-service'
import { BOB, LocalChain, useLocalRpc } from './local'
import { TestRelayer, haveRelayerBuild } from './relayer'

test('Chromium recovers a funded Safe from words before its first payment and again after deployment', async () => {
  const dir = process.env.EXTENSION_DIR
  test.skip(!dir || !haveRelayerBuild(), 'needs the packaged extension and relayer')
  const chain = new LocalChain()
  const relayer = new TestRelayer()
  let ctx: BrowserContext | undefined

  async function freshProfile() {
    ctx = await chromium.launchPersistentContext('', {
      channel: 'chromium', headless: true, viewport: { width: 360, height: 720 },
      args: [`--disable-extensions-except=${dir}`, `--load-extension=${dir}`],
    })
    await ctx.route(/^https?:\/\/(?!localhost|127\.0\.0\.1)/, r => r.abort())
    const sw = ctx.serviceWorkers()[0] ?? await ctx.waitForEvent('serviceworker')
    const base = `chrome-extension://${new URL(sw.url()).host}/index.html?`
    const page = await ctx.newPage()
    page.setDefaultTimeout(60_000)
    await new FakeService(chain.client() as any, await chain.client().getBlockNumber()).install(page)
    await useLocalRpc(page, base, chain.url)
    await useRelayer(page, base, relayer.url)
    return { page, base, browser: ctx }
  }

  async function pay(page: Page, amount: string, nonce: number) {
    await tid(page, 'new-transfer').click()
    await sendToken(page)
    await tid(page, 'to-input').fill(BOB)
    await tid(page, 'amount-input').fill(amount)
    await tid(page, 'review').click()
    if (nonce === 0) await tid(page, 'create-safe').click()
    await expect(tid(page, 'relayer-cost')).toHaveAttribute('data-nonce', String(nonce), { timeout: 120_000 })
    await tid(page, 'sign-send').click()
    await expect(tid(page, 'done')).toContainText('The relayer sent it: executed', { timeout: 120_000 })
  }

  try {
    await chain.fork('state')
    await relayer.start(chain)
    const first = await freshProfile()
    const { owner, words } = await newWords(first.page, first.base)
    await pairHere(first.page, 1)
    const safe = soloSafe(owner)
    await chain.setBalance(safe, parseEther('0.05'))
    await tid(first.page, 'make-own').click()
    await expect(tid(first.page, 'safe-address')).toHaveAttribute('data-value', safe)
    await expect(tid(first.page, 'safe-balance')).toHaveAttribute('data-wei', parseEther('0.05').toString(), { timeout: 30_000 })
    const before = await chain.client().getBalance({ address: BOB })
    expect(await chain.client().getCode({ address: owner })).toBeUndefined()
    expect(await chain.client().getCode({ address: safe })).toBeUndefined()
    await first.browser.close()

    const second = await freshProfile()
    expect(await haveWords(second.page, second.base, words)).toBe(owner)
    await pairHere(second.page, 2)
    await tid(second.page, 'make-own').click()
    await expect(tid(second.page, 'safe-address')).toHaveAttribute('data-value', safe)
    await expect(tid(second.page, 'safe-balance')).toHaveAttribute('data-wei', parseEther('0.05').toString(), { timeout: 30_000 })
    await pay(second.page, '0.01', 0)
    expect(await chain.client().getBalance({ address: BOB })).toBe(before + parseEther('0.01'))
    await second.browser.close()

    const { page, base } = await freshProfile()
    expect(await haveWords(page, base, words)).toBe(owner)
    await pairHere(page, 3)
    expect((await deviceRecord(page)).slot).toBe(3)
    await tid(page, 'make-own').click()
    await expect(tid(page, 'safe-address')).toHaveAttribute('data-value', safe)
    await tid(page, 'go-join-safe').click()
    await expect(tid(page, 'join-state')).toHaveAttribute('data-state', 'ready', { timeout: 30_000 })
    await tid(page, 'join-ask').click()
    await expect(tid(page, 'join-state')).toHaveAttribute('data-state', 'joined', { timeout: 120_000 })
    // No test-side wait or retry here. The screen should offer to open the wallet
    // only once the relayer can quote its first payment after recovery.
    const setup = await settingOf(page, `adminSetup:11155111:${safe.toLowerCase()}`)
    expect((await relayer.get(`/setup/${setup.id}`)).status).toBe('included')
    await tid(page, 'open-safe').click()
    await pay(page, '0.002', 1)
    expect(await chain.client().getBalance({ address: BOB })).toBe(before + parseEther('0.012'))
  } finally {
    relayer.stop()
    chain.stop()
    await ctx?.close()
  }
})

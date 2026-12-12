// The web app cannot exercise Chromium's shared unlock, the background alarm or a browser restart.
// Use a disposable profile. No automatic password handler, real wallet, relayer or network.
import { mkdtempSync, rmSync } from 'node:fs'
import { tmpdir } from 'node:os'
import { join } from 'node:path'
import { chromium, expect, test, type Page } from '@playwright/test'
import { PASSWORD } from './admin'

async function unlock(page: Page) {
  await page.getByTestId('password').fill(PASSWORD)
  await page.getByTestId('unlock').click()
  await expect(page.getByTestId('lock-panel')).toBeVisible()
}

test('Chromium locks every open page, locks while closed and requires a password after browser restart', async () => {
  const dir = process.env.EXTENSION_DIR
  test.skip(!dir, 'needs EXTENSION_DIR')
  const profile = mkdtempSync(join(tmpdir(), 'winterlock-lock-'))
  const launch = () => chromium.launchPersistentContext(profile, {
    channel: 'chromium',
    headless: true,
    args: [`--disable-extensions-except=${dir}`, `--load-extension=${dir}`],
  })
  let ctx = await launch()
  try {
    await ctx.route(/^https?:/, r => r.abort())
    const sw = ctx.serviceWorkers()[0] ?? await ctx.waitForEvent('serviceworker')
    const app = `chrome-extension://${new URL(sw.url()).host}/index.html#/`
    // Leave the initial blank tab open so closing all wallet pages keeps Chromium alive.
    const setup = await ctx.newPage()
    await setup.goto(app)
    await setup.getByTestId('go-setup').click()
    await setup.getByTestId('password-new').fill(PASSWORD)
    await setup.getByTestId('password-again').fill(PASSWORD)
    await setup.getByTestId('password-set').click()
    await setup.getByTestId('admin-browser').click()
    await setup.getByTestId('browser-new').click()
    await expect(setup.getByTestId('admin-words')).toBeVisible()

    const settings = await ctx.newPage()
    await settings.goto(app + 'settings')
    await settings.getByTestId('lock-now').click()
    for (const page of [settings, setup]) await expect(page.getByTestId('vault-unlock')).toBeVisible()
    await expect(setup.getByTestId('admin-words')).toHaveCount(0)
    await setup.close()
    await unlock(settings)
    await settings.close()

    // Verify the real alarm was scheduled, then shorten its wait without changing vault state.
    const alarm = 'winterlock-lock:winterlock'
    await expect.poll(() => sw.evaluate(async name => !!await (globalThis as any).chrome.alarms.get(name), alarm)).toBe(true)
    await sw.evaluate(name => (globalThis as any).chrome.alarms.create(name, { when: Date.now() + 300 }), alarm)
    await expect.poll(() => sw.evaluate(async () => {
      const key = 'winterlock-vault-locked:winterlock'
      return (await (globalThis as any).chrome.storage.session.get(key))[key]?.reason
    }), { timeout: 45_000 }).toBe('idle')
    const reopened = await ctx.newPage()
    await reopened.goto(app + 'settings')
    await expect(reopened.getByTestId('lock-reason')).toHaveAttribute('data-reason', 'idle')
    await unlock(reopened)

    // Exit while unlocked. A new process must retain the password requirement and lose the unlock.
    await ctx.close()
    ctx = await launch()
    await ctx.route(/^https?:/, r => r.abort())
    const fresh = await ctx.newPage()
    await fresh.goto(app + 'settings')
    await expect(fresh.getByTestId('lock-reason')).toHaveAttribute('data-reason', 'restart')
    await expect(fresh.getByTestId('lock-panel')).toHaveCount(0)
    await unlock(fresh)
  } finally {
    await ctx.close()
    rmSync(profile, { recursive: true, force: true })
  }
})

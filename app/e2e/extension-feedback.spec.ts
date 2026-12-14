import { chromium, expect, test } from '@playwright/test'

// Intercept GitHub even in the popup. This test never submits a report.
test('feedback warns before leaving the extension and sends no wallet or screen data', async () => {
  const dir = process.env.EXTENSION_DIR
  test.skip(!dir, 'needs the packaged extension')
  const ctx = await chromium.launchPersistentContext('', {
    channel: 'chromium', headless: true, viewport: { width: 320, height: 640 },
    args: [`--disable-extensions-except=${dir}`, `--load-extension=${dir}`],
  })
  const requests: string[] = []
  const form = 'https://github.com/winterlock-eth/winterlock/issues/new?template=tester-feedback.yml'
  try {
    await ctx.route(/^https?:/, async route => {
      const req = route.request()
      if (req.url().startsWith('https://github.com/')) {
        requests.push(req.url())
        expect(req.method()).toBe('GET')
        expect(req.headers().referer).toBeUndefined()
        await route.fulfill({ contentType: 'text/html', body: 'GitHub draft' })
      } else await route.abort()
    })
    const sw = ctx.serviceWorkers()[0] ?? await ctx.waitForEvent('serviceworker')
    const page = await ctx.newPage()
    await page.goto(`chrome-extension://${new URL(sw.url()).host}/index.html?private=never-share#/`)
    const feedback = page.getByRole('button', { name: 'Feedback' })
    await feedback.click()
    const warning = page.getByRole('dialog', { name: 'Give feedback' })
    await expect(warning).toContainText('public')
    await expect(warning).toContainText('recovery words')
    await expect(warning).toContainText('screenshots')
    await warning.getByRole('button', { name: 'Cancel' }).click()
    await expect(warning).not.toBeVisible()
    await expect(feedback).toBeFocused()
    await page.getByTestId('welcome-create').click()
    await page.getByTestId('password-new').fill('disposable test text')
    // on a screen with a bar, Feedback is in the bar's menu, which hands focus back to its button
    const menu = page.getByRole('button', { name: 'Menu' })
    await menu.click()
    await page.getByRole('menuitem', { name: 'Feedback' }).click()
    await expect(warning).toBeVisible()
    await page.keyboard.press('Escape')
    await expect(warning).not.toBeVisible()
    await expect(menu).toBeFocused()
    expect(requests).toEqual([])
    await menu.click()
    await page.getByRole('menuitem', { name: 'Feedback' }).click()
    // the form with its version field filled in from the folded details, and nothing else
    const details = await warning.getByTestId('feedback-details').textContent()
    expect(details).toMatch(/^Winterlock \d+\.\d+\.\d+ \([^)]+\), testnet build \(.+\); .+ on .+$/)
    expect(details).not.toMatch(/never-share|index\.html|#\/|0x/)
    const url = `${form}&version=${encodeURIComponent(details!)}`
    const opened = ctx.waitForEvent('page', { timeout: 15_000 })
    await warning.getByRole('link', { name: 'Open GitHub issue' }).click()
    const draft = await opened
    await expect(draft).toHaveURL(url)
    await expect(draft.locator('body')).toHaveText('GitHub draft')
    expect(requests).toEqual([url])
    expect(await draft.evaluate(() => window.opener)).toBeNull()
    await expect(page.getByTestId('password-new')).toHaveValue('disposable test text')
  } finally {
    await ctx.close()
  }
})

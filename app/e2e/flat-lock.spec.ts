import { expect, test } from '@playwright/test'
import { createServer, type ViteDevServer } from 'vite'
import { startFlatLocal } from '../scripts/flat-local.mjs'

let chain: Awaited<ReturnType<typeof startFlatLocal>>
let server: ViteDevServer
let home: string

test.beforeAll(async () => {
  chain = await startFlatLocal()
  process.env.VITE_FLAT_WALLET = '1'
  process.env.VITE_FLAT_RPC = chain.url
  server = await createServer({ mode: 'development', server: { host: '127.0.0.1', port: 0 } })
  await server.listen()
  home = server.resolvedUrls!.local[0]
})

test.afterAll(async () => {
  delete process.env.VITE_FLAT_WALLET
  delete process.env.VITE_FLAT_RPC
  chain?.proc.kill()
  await server?.close()
})

test('resetting the password and auto-lock preserve the encrypted enrollment, with no deployment', async ({ page }) => {
  const by = (id: string) => page.getByTestId(id)
  const password = 'a disposable test password'
  const replacement = 'another disposable password'
  const height = await chain.client.getBlockNumber({ cacheTime: 0 })
  await page.clock.install()
  await page.goto(home)
  await expect(by('welcome-privacy')).toHaveAttribute('rel', 'noopener noreferrer')
  await page.getByRole('link', { name: 'Settings' }).click()
  await expect(by('extension-version')).toContainText('Local Anvil')
  await expect(by('lock-panel')).toHaveCount(0)
  await page.goto(home)
  await by('welcome-create').click()
  await by('password-new').fill(password)
  await by('password-again').fill(replacement)
  await by('password-set').click()
  await expect(page.getByText('The two passwords differ.')).toBeVisible()
  await by('password-again').fill(password)
  await by('password-set').click()
  // 24 recovery words first; this wallet takes 12
  await expect(by('words-screen')).toHaveAttribute('data-count', '24', { timeout: 90_000 })
  await by('word-swap').click()
  await expect(by('words-screen')).toHaveAttribute('data-count', '12')
  await expect(by('word-hint')).toBeVisible()
  const words = await page.locator('.word-grid__word').allTextContents()
  expect(words).toHaveLength(12)
  await by('words-written').click()
  for (let i = 1; i <= 3; i++) {
    await expect(by('word-check')).toContainText(`${i} of 3`)
    const at = Number(await by('word-check').getAttribute('data-position'))
    await page.locator(`[data-testid="check-choice"][value="${words[at - 1]}"]`).click()
  }
  await expect(by('wallet-confirm')).toBeVisible({ timeout: 90_000 })
  const safe = await by('wallet-safe').getAttribute('data-value')
  expect(safe).toMatch(/^0x[0-9a-f]{40}$/i)
  await page.reload()
  await expect(by('vault-unlock')).toHaveAttribute('data-lock', 'password')
  await by('password').fill('wrong')
  await by('unlock').click()
  await expect(page.getByText('That password is wrong.')).toBeVisible()
  await expect(by('wallet-safe')).toHaveCount(0)
  await by('password').fill(password)
  await by('unlock').click()
  await expect(by('wallet-safe')).toHaveAttribute('data-value', safe!)
  await page.goto(home + '#/settings')
  await by('auto-lock').selectOption('10')
  await expect(by('auto-lock-saved')).toHaveAttribute('data-value', '10')
  await by('password-change').locator('summary').click()
  await by('password-current').fill(password)
  await by('password-next').fill(replacement)
  await by('password-next-again').fill(replacement)
  await by('password-change-submit').click()
  await expect(by('password-changed')).toBeVisible()
  await page.clock.fastForward('11:00')
  await expect(by('vault-unlock')).toHaveAttribute('data-lock', 'password')
  await by('password').fill(password)
  await by('unlock').click()
  await expect(page.getByText('That password is wrong.')).toBeVisible()
  await by('password').fill(replacement)
  await by('unlock').click()
  await expect(by('lock-panel')).toBeVisible()
  await page.goto(home + '#/')
  await expect(by('wallet-safe')).toHaveAttribute('data-value', safe!)
  expect(await chain.client.getBlockNumber({ cacheTime: 0 })).toBe(height)
})

test('an existing signing profile is left untouched, even via a direct setup link', async ({ page }) => {
  await page.goto(home)
  await expect(page.getByTestId('welcome-create')).toBeVisible()
  const record = { id: 'this', seed: [0, 1, 2, 3] }
  const access = (write: typeof record | null) => page.evaluate((write) => new Promise((resolve, reject) => {
    const open = indexedDB.open('winterlock')
    open.onerror = () => reject(open.error)
    open.onsuccess = () => {
      const db = open.result
      const tx = db.transaction('device', write ? 'readwrite' : 'readonly')
      const store = tx.objectStore('device')
      if (write) store.put(write)
      const req = store.get('this')
      tx.oncomplete = () => { db.close(); resolve(req.result) }
      tx.onabort = () => reject(tx.error)
    }
  }), write)
  await access(record)
  await page.goto(home + '#/setup/start/create')
  await page.reload()
  await expect(page.getByRole('alert')).toContainText('different signing setup')
  await expect(page.getByTestId('password-new')).toHaveCount(0)
  expect(await access(null)).toEqual(record)
})

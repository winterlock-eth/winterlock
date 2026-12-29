// New recovery words in the wallet's own screens, on local Anvil: the old ones typed in, the new ones
// written down and checked, a network that fails and is finished after the browser was closed, and the
// new ones asked for once another browser is added.
import { type Browser, type Page, expect, test } from '@playwright/test'
import { type ViteDevServer, createServer } from 'vite'
import { startFlatLocal } from '../scripts/flat-local.mjs'

/** The words of the sixteen zero bytes this browser draws for its wallet: no screen on this branch
 * shows a wallet's first words. */
const FIRST = 'abandon '.repeat(11) + 'about'
const OTHER = 'ozone drill grab fiber curtain grace pudding thank cruise elder eight picnic'
const PASSWORD = 'a disposable test password'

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

async function open(browser: Browser) {
  const page = await (await browser.newContext({ viewport: { width: 380, height: 760 } })).newPage()
  page.setDefaultTimeout(30_000)
  const errors: string[] = []
  page.on('pageerror', e => errors.push(e.message))
  const by = (id: string) => page.getByTestId(id)
  const hold = async (id: string) => {
    await expect(by(id)).toBeEnabled({ timeout: 90_000 })
    await by(id).focus()
    await page.keyboard.down('Enter')
    await page.waitForTimeout(1500)
    await page.keyboard.up('Enter')
  }
  const lock = async () => {
    await by('password-new').fill(PASSWORD)
    await by('password-again').fill(PASSWORD)
    await by('password-set').click()
  }
  return { page, errors, by, hold, lock }
}
const states = (page: Page) => page.getByTestId('words-network').evaluateAll(all => all.map(e => e.getAttribute('data-state')))

const rpc = async <T,>(method: string, params: unknown[]): Promise<T> =>
  (await (await fetch(chain.url, { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }) })).json()).result
/** One more key than the wallet knows, as the contract would count one that another program put
 * somewhere else: `_live`, in the first word of its storage (contracts/src/flat/FlatOwner.sol). */
async function hiddenKey(safe: string) {
  const [, , owner] = (await rpc<string>('eth_call', [{ to: safe, data: '0xa0e67e2b' }, 'latest'])).slice(2).match(/.{64}/g)!
  const at = `0x${owner.slice(24)}`
  const word = BigInt(await rpc<string>('eth_getStorageAt', [at, '0x0', 'latest']))
  await rpc('anvil_setStorageAt', [at, `0x${'0'.repeat(64)}`, `0x${(word + (1n << 136n)).toString(16).padStart(64, '0')}`])
}

test('new words replace the old ones, also after the network failed and the browser was closed', async ({ browser }) => {
  const a = await open(browser)
  const { page, by, hold } = a
  await page.addInitScript(() => {
    const real = crypto.getRandomValues.bind(crypto)
    crypto.getRandomValues = (<T extends ArrayBufferView>(into: T) => into instanceof Uint8Array && into.length === 16 ? into.fill(0) as unknown as T : real(into as never)) as never
  })
  await page.goto(home)
  await by('welcome-create').click()
  await a.lock()
  await hold('wallet-confirm')
  await by('ready-over-done').click({ timeout: 90_000 })
  const safe = await by('wallet-safe').getAttribute('data-value')

  // What has a key in the wallet that it didn't set up is said, before a change of words and after.
  await page.goto(home + '#/security/devices')
  await expect(by('device-list')).toBeVisible({ timeout: 30_000 })
  await expect(by('keys-unknown')).toHaveCount(0)
  await hiddenKey(safe!)
  await page.goto(home + '#/security')
  await page.goto(home + '#/security/devices')
  await expect(by('keys-unknown')).toContainText('has a key that Winterlock didn’t set up', { timeout: 30_000 })

  // Security names the change; the old words first, and only the right ones.
  await page.goto(home + '#/security')
  await page.locator('[data-row="change-words"]').click()
  await expect(by('change-words')).toHaveAttribute('data-half', 'false', { timeout: 30_000 })
  expect(await states(page)).toEqual(['old'])
  await expect(by('keys-unknown')).toBeVisible()
  await by('change-words-go').click()
  await by('old-words').fill('ozone drill')
  await by('old-words-go').click()
  await expect(by('error')).toHaveText('Recovery words are 12 or 24 words. You typed 2.')
  await by('old-words').fill(OTHER)
  await by('old-words-go').click()
  await expect(by('error')).toContainText('These words don’t manage your wallet')
  await by('old-words').fill(FIRST)
  await by('old-words-go').click()

  // The new ones, written down, then checked.
  await expect(by('words-screen')).toHaveAttribute('data-count', '24')
  const words = await by('words').locator('.word-grid__word').allTextContents()
  expect(words).toHaveLength(24)
  await by('words-written').click()
  for (let i = 0; i < 3; i++) {
    const position = Number(await by('word-check').getAttribute('data-position'))
    await by('check-choice').getByText(words[position - 1], { exact: true }).click()
  }
  await by('words-next').click()

  // Nothing goes through: what was signed waits, and every screen says so.
  let down = true
  await page.route(chain.url + '/**', route => down && route.request().postData()?.includes('eth_sendTransaction') ? route.abort() : route.continue())
  await hold('change-words-hold')
  await expect(by('change-words')).toHaveAttribute('data-half', 'true', { timeout: 120_000 })
  expect(await states(page)).toEqual(['old'])
  await expect(by('words-left')).toContainText('Your old words still manage your wallet there')
  await page.goto(home + '#/')
  await expect(by('words-strip-row')).toContainText('Your new words aren’t on every network yet')

  // Closed and opened again, it goes on without a word typed.
  down = false
  await page.reload()
  await by('password').fill(PASSWORD)
  await by('unlock').click()
  await by('words-strip-row').click()
  await expect(by('change-words')).toHaveAttribute('data-half', 'true', { timeout: 30_000 })
  await by('change-words-go').click()
  await expect(by('change-words-done')).toBeVisible({ timeout: 90_000 })
  expect(await states(page)).toEqual(['new'])
  await expect(by('words-keep')).toContainText('Keep your old words too')
  await expect(by('keys-unknown')).toBeVisible()
  await page.screenshot({ path: test.info().outputPath('done.png'), fullPage: true })
  await by('words-check-devices').click()
  await expect(by('device-list')).toBeVisible({ timeout: 30_000 })
  await expect(by('keys-changed')).toHaveCount(0)
  await page.screenshot({ path: test.info().outputPath('devices.png'), fullPage: true })
  await page.goto(home + '#/')
  await expect(by('wallet-safe')).toHaveAttribute('data-value', safe!)
  await expect(by('words-strip')).toHaveCount(0)

  // Another browser is added: this one asks for the words, and takes the new ones only.
  await page.goto(home + '#/security/devices/add')
  const code = await by('join-code').inputValue()
  const b = await open(browser)
  await b.page.goto(home)
  await b.by('welcome-more').locator('summary').click()
  await b.by('welcome-join').click()
  await b.lock()
  await b.by('join-code-entry').fill(code)
  await b.by('join-next').click()
  const answer = await b.by('join-answer-text').inputValue({ timeout: 60_000 })
  await by('join-answer-entry').fill(answer)
  await by('device-add-next').click()
  await hold('device-add-hold')
  await expect(by('words-ask')).toBeVisible({ timeout: 60_000 })
  await by('words-ask-entry').fill(FIRST)
  await by('words-ask-entry-go').click()
  await expect(by('words-ask').getByTestId('error')).toContainText('type the new ones')
  await by('words-ask-entry').fill(words.join(' '))
  await by('words-ask-entry-go').click()
  await expect(by('device-added')).toBeVisible({ timeout: 90_000 })
  expect([a.errors, b.errors]).toEqual([[], []])
})

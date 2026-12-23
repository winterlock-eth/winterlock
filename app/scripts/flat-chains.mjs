// Dev-only, separate origins for the manager and the independent guardian.
import assert from 'node:assert/strict'
import { chromium } from '@playwright/test'
import { createServer } from 'vite'
import { startFlatLocal } from './flat-local.mjs'

const servers = []
const nodes = []
async function server(role, define) {
  const instance = await createServer({
    cacheDir: '.vite-cache/' + role,
    server: { host: '127.0.0.1', port: 0 },
    define: { 'import.meta.env.VITE_FLAT_RELAYER': JSON.stringify(''), ...define },
  })
  servers.push(instance)
  await instance.listen()
  return instance.resolvedUrls.local[0] + '#/flat/' + role
}

let browser
try {
  for (const chain of [31337, 31338]) nodes.push(await startFlatLocal(0, chain))
  const guardian = await server('guardian', { 'import.meta.env.VITE_FLAT_GUARDIAN_MODE': JSON.stringify('1') })
  const wallet = await server('chains', {
    'import.meta.env.VITE_FLAT_RPC': JSON.stringify(nodes[0].url),
    'import.meta.env.VITE_FLAT_SECOND_RPC': JSON.stringify(nodes[1].url),
    'import.meta.env.VITE_FLAT_GUARDIAN': JSON.stringify(guardian),
  })
  assert.notEqual(new URL(guardian).origin, new URL(wallet).origin)
  console.log('Wallet', wallet, '\nGuardian (use a separate browser profile)', guardian)
  if (process.argv.includes('--test')) {
    browser = await chromium.launch()
    try {
      await smoke(wallet, guardian)
    } catch (error) {
      for (const context of browser.contexts()) for (const page of context.pages()) {
        console.error(await page.getByTestId('error').allTextContents())
      }
      throw error
    }
  } else {
    console.log('Use fresh browser profiles. Ctrl+C discards both chains.')
    await new Promise(resolve => {
      process.once('SIGINT', resolve)
      process.once('SIGTERM', resolve)
    })
  }
} finally {
  await browser?.close()
  nodes.forEach(({ proc }) => proc.kill())
  await Promise.all(servers.map(s => s.close()))
}

async function smoke(wallet, guardian) {
  const errors = []
  async function open(url, password) {
    const page = await browser.newPage({ viewport: { width: 420, height: 800 } })
    page.setDefaultTimeout(90_000)
    page.on('pageerror', e => { errors.push(e.message); console.error(e.message) })
    await page.goto(url)
    await page.getByTestId('lock-choice-password').click()
    await page.getByTestId('password-new').fill(password)
    await page.getByTestId('password-again').fill(password)
    await page.getByTestId('password-set').click()
    return page
  }
  let main = await open(wallet, 'local manager profile')
  const other = await open(guardian, 'independent guardian')
  const by = id => main.getByTestId('chains-' + id)
  const guard = id => other.getByTestId('guardian-' + id)
  const value = (id, status) => main.locator(`[data-testid="${id}"][data-value="${status}"]`).waitFor()
  const status = stage => value('chains-status', stage)
  const offline = nodes[1].url + '/**'
  const cut = () => main.route(offline, route => route.abort())
  const reconnect = () => main.unroute(offline)
  const height = () => nodes[0].client.getBlockNumber({ cacheTime: 0 })
  async function exchange(expected) {
    console.log('Requesting guardian approval on', expected)
    const request = await by('request').inputValue({ timeout: 20000 })
    const records = JSON.parse(request)
    assert.deepEqual(records.map(r => r.chain), expected)
    const reset = records[0].kind === 'release'
    if (reset) {
      for (const chain of expected)
        assert.equal(await by('era-' + chain).textContent(), `Chain ${chain} · era 1 → 2`)
      const skip = records.map(r => ({ ...r, nextEra: '7' }))
      await guard('request').fill(JSON.stringify(skip))
      await guard('review').click()
      await other.getByRole('alert').filter({ hasText: 'skips eras' }).waitFor()
      assert.equal(await guard('sign').isDisabled(), true)
      assert.equal(await guard('era-' + expected[0]).textContent(), `Chain ${expected[0]} · era 1 → 7`)
    }
    await guard('request').fill(request)
    await guard('review').click()
    if (reset) {
      for (const chain of expected)
        assert.equal(await guard('era-' + chain).textContent(), `Chain ${chain} · era 1 → 2`)
    }
    await guard('sign').click()
    await by('response').fill(await guard('response').inputValue())
    await by('apply').click()
  }
  async function reopen(password = 'local manager profile') {
    await main.reload()
    await main.getByTestId('password').fill(password)
    await main.getByTestId('unlock').click()
    await by('setup').click()
  }
  await by('setup').click()
  await status('ready')
  const addresses = () => Promise.all(['owner', 'safe'].map(id => by(id).getAttribute('data-value')))
  const initial = await addresses()
  assert.ok(initial.every(v => /^0x[0-9a-f]{40}$/i.test(v)))
  await cut()
  await by('rotate').click()
  await value('chain-31337', 'rotated')
  await value('chain-31338', 'unknown')
  const rotated = await height()
  await reopen()
  await value('chain-31338', 'unknown')
  await reconnect()
  await by('resume').click()
  await status('rotated')
  assert.equal(await height(), rotated)
  await by('simulate').click()
  await main.getByTestId('simulation-31338').waitFor()
  console.log('Rotated and retired on both chains. Safe accepted the new device.')
  await guard('open').click()
  await by('key').fill(await guard('key').getAttribute('data-value'))
  await by('enroll').click()
  await exchange([31337, 31338])
  await status('enrolled')
  console.log('Enrolled an independent guardian. Discarding the original browser context.')
  await main.context().close()
  main = await open(wallet, 'replacement manager profile')
  await cut()
  await by('identity').fill(initial[0])
  await by('discover').click()
  await by('recover').click()
  await exchange([31337])
  await value('chain-31337', 'recovered')
  const recovered = await height()
  await reconnect()
  await reopen('replacement manager profile')
  await exchange([31338])
  await status('recovered')
  await by('simulate').click()
  for (const id of [31337, 31338]) await main.getByTestId('simulation-' + id).waitFor()
  assert.equal(await height(), recovered)
  assert.deepEqual(await addresses(), initial)
  assert.deepEqual(errors, [])
  console.log('Both chains recovered. Same owner and Safe, no duplicate writes on the first chain.')
}

// A wallet whose keys the offline phone holds, in the extension's side panel on local Anvil: the
// phone is the Rust core that ships in the signer app (android/testtool/examples/signer_phone.rs),
// built for the local chain. Codes pass as text; flat-signer.spec.ts films them.
import { execFileSync, spawnSync } from 'node:child_process'
import { mkdirSync, mkdtempSync, readFileSync, rmSync } from 'node:fs'
import { join } from 'node:path'
import { expect, test } from '@playwright/test'
import { type Address, type Hex, encodeFunctionData, getAddress, hashMessage, parseAbi, parseEther } from 'viem'
import { startFlatLocal } from '../scripts/flat-local.mjs'
import { buildLocalExtension, el, openSidePanel } from '../scripts/flat-panel.mjs'

const root = join(import.meta.dirname, '../..')
const PASSWORD = 'disposable local test'
const TOKEN = parseAbi(['function approve(address,uint256) returns (bool)', 'function allowance(address,address) view returns (uint256)'])
const SAFE = parseAbi(['function nonce() view returns (uint256)', 'function isValidSignature(bytes32,bytes) view returns (bytes4)'])
const to = getAddress('0x4444444444444444444444444444444444444444')

test('the phone sets the wallet up, pays, answers a site, cancels, and finishes after a reload', async () => {
  test.setTimeout(900_000) // the first build of the phone's core
  const results = join(import.meta.dirname, '../test-results')
  mkdirSync(results, { recursive: true })
  const dir = mkdtempSync(join(results, 'flat-phone-'))
  const phone = join(dir, 'phone')
  mkdirSync(phone)
  execFileSync('cargo', ['build', '--locked', '--quiet', '--release', '-p', 'winterlock-admin-tool', '--example', 'signer_phone', '--features', 'winterlock-admin/flat-prototype'], { cwd: root, stdio: 'inherit' })
  const run = (mode: string, input = '') => {
    const { status, stdout, stderr } = spawnSync(join(root, 'target/release/examples/signer_phone'), [mode, phone], { input, encoding: 'utf8' })
    expect(stderr).toBe('')
    expect(status).toBe(0)
    return stdout.trim().split('\n')
  }
  const admin = await import('../src/wasm/admin.js')
  admin.initSync({ module: readFileSync(new URL('../src/wasm/admin_bg.wasm', import.meta.url)) })
  const { proc, url, client, account, token } = await startFlatLocal()
  let opened: Awaited<ReturnType<typeof openSidePanel>> | undefined
  try {
    const out = join(dir, 'package')
    buildLocalExtension(out, { wallet: true, rpc: url })
    opened = await openSidePanel(join(dir, 'profile'), out)
    const { page, panel } = opened
    const fill = (selector: string, text: string) => panel.eval(`${selector}.value = ${JSON.stringify(text)}\n${selector}.dispatchEvent(new Event('input', { bubbles: true }))`)
    const paste = async (reader: string, lines: string[]) => {
      const inside = (id: string) => `document.querySelector('[data-testid="${reader}"] [data-testid="${id}"]')`
      await panel.until(`${inside('reader-paste')} !== null`, reader)
      await panel.eval(`${inside('reader-paste')}.closest('details').open = true`)
      await fill(inside('reader-paste'), lines.join('\n'))
      await panel.eval(`${inside('reader-paste-read')}.click()`, true)
    }
    const hold = async (id: string) => {
      await panel.until(`${el(id)} && !${el(id)}.disabled`, id, 60_000)
      await panel.eval(el(id) + ".dispatchEvent(new PointerEvent('pointerdown', { bubbles: true }))", true)
    }
    /** Scan the open request until the phone has all of it. */
    const scan = async () => {
      const seen = new Set<string>()
      const answer = new admin.Answer()
      await panel.until(el('signer-request') + ' !== null', 'the request’s code', 90_000)
      await expect.poll(async () => {
        const text = await panel.eval<string>(el('signer-request') + '.dataset.value')
        seen.add(text)
        return JSON.parse(answer.take(text)).done
      }, { intervals: [100], timeout: 60_000 }).toBe(true)
      return { bytes: Buffer.from(answer.bytes()).toString('hex'), codes: [...seen] }
    }
    const approve = async () => {
      const { bytes, codes } = await scan()
      await paste('signer-reader', run('sign', codes.join('\n')))
      await panel.until(el('signer-request') + ' === null', 'the reply', 60_000)
      return bytes
    }
    const unlock = async () => {
      await panel.until(el('password') + ' !== null', 'locked')
      await fill(el('password'), PASSWORD)
      await panel.click('unlock')
    }
    const nonce = (safe: Address) => client.readContract({ address: safe, abi: SAFE, functionName: 'nonce' })

    // --- setup, with the panel reloaded while the request is open
    await panel.until(el('welcome-create') + ' !== null', 'welcome')
    await panel.eval("location.hash = '#/setup/device/phone'")
    await panel.until(el('password-new') + ' !== null', 'fresh vault')
    for (const id of ['password-new', 'password-again']) await fill(el(id), PASSWORD)
    await panel.click('password-set')
    await paste('signer-setup-reader', run('setup'))
    await panel.until(el('wallet-confirm') + ' !== null', 'review', 60_000)
    const safe = await panel.eval<Address>(el('wallet-safe') + '.dataset.value')
    await hold('wallet-confirm')
    const { bytes: first } = await scan()
    await panel.eval('location.reload()')
    await panel.until(`${el('password')} !== null || ${el('wallet-confirm')} !== null`, 'reopened')
    if (await panel.eval(el('password') + ' !== null')) await unlock()
    await panel.until(el('wallet-confirm') + ' !== null', 'the same review', 60_000)
    expect(await panel.eval(el('wallet-safe') + '.dataset.value')).toBe(safe)
    // Nothing asks by itself.
    expect(await panel.eval(el('signer-request') + ' === null')).toBe(true)
    await hold('wallet-confirm')
    expect(await approve()).toBe(first)
    await panel.until(el('ready-over-done') + ' !== null', 'wallet ready', 90_000)
    await panel.click('ready-over-done')
    await panel.until(`${el('safe')} !== null && ${el('ready-over')} === null`, 'home')
    expect(await nonce(safe)).toBe(0n)

    // --- an ETH payment
    const funded = await client.sendTransaction({ chain: null, account, to: safe, value: parseEther('1') })
    await client.waitForTransactionReceipt({ hash: funded })
    const pay = async (amount: string) => {
      await panel.eval("location.hash = '#/'")
      await panel.until(el('new-transfer') + ' !== null', 'home')
      await panel.click('new-transfer')
      await panel.until(el('amount-input') + ' !== null', 'send')
      await fill(el('to-input'), to)
      await fill(el('amount-input'), amount)
      await panel.click('review')
      await hold('hold-send')
    }
    await pay('0.1')
    await approve()
    await panel.until(el('done') + '?.dataset.status === "paid"', 'receipt', 90_000)
    expect(await client.getBalance({ address: to })).toBe(parseEther('0.1'))

    // --- a site: a transaction and a message
    const site = url + '/test'
    await page.route(site, route => route.fulfill({ contentType: 'text/html', body: '<title>Local dapp</title>' }))
    await page.goto(site)
    await page.evaluate(() => {
      window.addEventListener('eip6963:announceProvider', (e: any) => {
        if (e.detail.info.rdns === 'eth.winterlock') (window as any).wallet = e.detail.provider
      })
      window.dispatchEvent(new Event('eip6963:requestProvider'))
    })
    await page.waitForFunction(() => !!(window as any).wallet)
    const ask = (method: string, params: unknown[] = []) => page.evaluate(async args => {
      try { return await (window as any).wallet.request(args) } catch (e: any) { return e.code }
    }, { method, params })
    const joined = ask('eth_requestAccounts')
    await panel.until(el('dapp-origin') + ' !== null', 'connection request')
    await panel.click('site-bar-next')
    await panel.click('site-bar-grant')
    expect(await joined).toEqual([safe])
    const calling = ask('eth_sendTransaction', [{ from: safe, to: token, data: encodeFunctionData({ abi: TOKEN, functionName: 'approve', args: [to, 7n] }) }])
    await hold('flat-site-approve')
    await approve()
    expect(await calling).toMatch(/^0x[0-9a-f]{64}$/)
    expect(await client.readContract({ address: token, abi: TOKEN, functionName: 'allowance', args: [safe, to] })).toBe(7n)
    const text = 'Sign in with the phone'
    const message = ask('personal_sign', [text, safe])
    await panel.until(el('dapp-sign') + ' !== null', 'message')
    await panel.click('dapp-sign')
    await approve()
    expect(await client.readContract({ address: safe, abi: SAFE, functionName: 'isValidSignature', args: [hashMessage(text), await message as Hex] })).toBe('0x1626ba7e')

    // --- a payment whose delivery is lost, cancelled with the phone
    await panel.until(el('flat-site') + ' === null', 'message signed')
    await panel.eval(`(() => {
      const original = window.fetch
      window.fetch = (url, init) => {
        const rpc = init?.body && JSON.parse(init.body)
        if (rpc?.method !== 'eth_sendTransaction') return original(url, init)
        window.fetch = original
        return Promise.resolve(Response.json({ jsonrpc: '2.0', id: rpc.id, error: { code: -32000, message: 'interrupted delivery' } }))
      }
    })()`)
    await pay('0.2')
    await approve()
    await panel.until(el('review-cancel') + ' !== null', 'pending payment', 60_000)
    await panel.click('review-cancel')
    await hold('hold-cancel')
    await approve()
    await panel.until(el('done') + '?.dataset.status === "cancelled"', 'cancellation', 90_000)
    expect(await client.getBalance({ address: to })).toBe(parseEther('0.1'))
    expect(await nonce(safe)).toBe(3n)
    expect(panel.problems).toEqual([])
  } catch (e) {
    console.error(await opened?.panel.eval('document.body.innerText.slice(0, 1000)').catch(() => 'closed'))
    throw e
  } finally {
    opened?.panel.close()
    await opened?.browser.close()
    proc.kill()
    rmSync(dir, { recursive: true, force: true })
  }
})
